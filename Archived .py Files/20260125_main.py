import sys
import json
import base64
import re
import copy
from pathlib import Path
from io import BytesIO
from PyQt5.QtWidgets import (
    QApplication, QMainWindow, QWidget, QHBoxLayout, QVBoxLayout,
    QListWidget, QTextEdit, QLabel, QPushButton,
    QScrollArea, QFrame, QMessageBox, QComboBox, QLineEdit, QTableWidget,
    QTableWidgetItem, QCheckBox, QHeaderView, QMenu,
    QTextBrowser, QDialog, QSizePolicy
)
from PyQt5.QtGui import QPixmap, QFont, QTextCursor, QTextCharFormat
from PyQt5.QtCore import Qt, QBuffer, QIODevice, QTimer
import webbrowser

class ClickableLineEdit(QLineEdit):
    """Custom QLineEdit that opens URLs when clicked"""
    def mousePressEvent(self, event):
        url = self.text().strip()
        if url:
            if not url.startswith(("http://", "https://")):
                url = "https://" + url
            webbrowser.open(url)
        else:
            super().mousePressEvent(event)


class PlainTextEdit(QTextEdit):
    """Custom QTextEdit that pastes plain text with default formatting and auto-resizes"""
    def __init__(self, parent=None, min_height=40):
        super().__init__(parent)
        # Set default font
        self.default_font = QFont("Times New Roman", 12)
        self.setFont(self.default_font)
        self.min_height = min_height
        # Connect to resize on content change
        self.textChanged.connect(self.adjust_height)
        # Set size policy to allow shrinking
        self.setSizePolicy(self.sizePolicy().horizontalPolicy(),
                          self.sizePolicy().verticalPolicy())
        self.setVerticalScrollBarPolicy(Qt.ScrollBarAlwaysOff)

    def adjust_height(self):
        """Adjust height to fit content"""
        # Get document height
        doc_height = self.document().size().height()
        # Add margins
        margins = self.contentsMargins()
        total_height = int(doc_height + margins.top() + margins.bottom() + 10)
        # Set minimum height
        new_height = max(self.min_height, total_height)
        self.setFixedHeight(new_height)

    def resizeEvent(self, event):
        """Adjust height when widget is resized"""
        super().resizeEvent(event)
        self.adjust_height()

    def insertFromMimeData(self, source):
        """Override paste to strip formatting and use default font"""
        if source.hasText():
            # Get plain text only
            plain_text = source.text()
            # Insert as plain text (inherits current default font)
            self.insertPlainText(plain_text)
        else:
            super().insertFromMimeData(source)

class RecipeApp(QMainWindow):
    # Common units for cooking (empty string and dash first for no quantity)
    COMMON_UNITS = [
        "", "-",
        "tbsp", "tsp", "c", "g",
        "ml", "l", "oz", "lb",
        "cup", "cups", "tablespoon", "tablespoons",
        "teaspoon", "teaspoons", "gram", "grams",
        "kilogram", "kg", "milliliter", "milliliters",
        "liter", "liters", "ounce", "ounces",
        "pound", "pounds", "lbs", "pint", "pints",
        "quart", "quarts", "gallon", "gallons",
        "dash", "pinch", "splash", "handful", "handfuls"
    ]
    
    def __init__(self):
        super().__init__()
        self.setWindowTitle("Recipe Manager")
        self.setGeometry(100, 100, 1400, 800)
        self.data_dir = Path("data")
        self.data_dir.mkdir(exist_ok=True)
        self.recipes_file = self.data_dir / "recipes.json"
        self.recipes = {}
        self.current_recipe = None
        self.recipe_list = None
        self.diet_filter = None
        self.search_box = None
        self.ingredients_table = None
        self.diet_type = None
        self.main_ingredient = None
        self.main_ingredient_filter = None
        self.view_mode = "view"  # Default to "view" mode
        self.right_panel_container = None
        self.edit_panel = None
        self.view_panel = None
        self.edit_recipe_button = None
        self.original_recipe_state = None  # Store original recipe state before editing
        self._loading = False  # Flag to prevent saving during loading
        self._save_timer = None  # Debounce timer for saving
        self.init_ui()
        self._setup_save_timer()
        self.load_recipes()

    def _setup_save_timer(self):
        """Setup debounce timer for saving"""
        self._save_timer = QTimer()
        self._save_timer.setSingleShot(True)
        self._save_timer.timeout.connect(self._do_save)

    def _do_save(self):
        """Actually perform the save operation"""
        if not self.current_recipe or self._loading:
            return
        self._save_to_memory()
        self.save_recipes()

    def _save_to_memory(self):
        """Save current recipe data to memory (not disk)"""
        if not self.current_recipe or self._loading:
            return

        # Extract ingredients from table
        ingredients = []
        for row in range(self.ingredients_table.rowCount()):
            checkbox_widget = self.ingredients_table.cellWidget(row, 0)
            is_title = checkbox_widget is None

            shop_checked = False
            if isinstance(checkbox_widget, QCheckBox):
                shop_checked = checkbox_widget.isChecked()

            is_merged = self.ingredients_table.columnSpan(row, 1) > 1

            if is_title:
                title_item = self.ingredients_table.item(row, 1)
                if title_item and title_item.text().strip():
                    ingredients.append({
                        "is_title": True,
                        "shop": False,
                        "amount": "",
                        "unit": "",
                        "ingredient": title_item.text()
                    })
            elif is_merged:
                ingredient_item = self.ingredients_table.item(row, 1)
                if ingredient_item and ingredient_item.text().strip():
                    ingredients.append({
                        "is_title": False,
                        "shop": shop_checked,
                        "amount": "",
                        "unit": "-",
                        "ingredient": ingredient_item.text()
                    })
            else:
                amount_item = self.ingredients_table.item(row, 1)
                unit_widget = self.ingredients_table.cellWidget(row, 2)
                ingredient_item = self.ingredients_table.item(row, 3)

                unit_text = ""
                if isinstance(unit_widget, QComboBox):
                    unit_text = unit_widget.currentText()

                if ingredient_item and ingredient_item.text().strip():
                    ingredients.append({
                        "is_title": False,
                        "shop": shop_checked,
                        "amount": amount_item.text() if amount_item else "",
                        "unit": unit_text,
                        "ingredient": ingredient_item.text()
                    })

        new_name = self.recipe_name.toPlainText().strip()

        if new_name and new_name != self.current_recipe:
            self.recipes[new_name] = self.recipes.pop(self.current_recipe)
            self.current_recipe = new_name
            current_item = self.recipe_list.currentItem()
            if current_item:
                current_item.setText(new_name)

        self.recipes[self.current_recipe].update({
            "name": self.recipe_name.toPlainText(),
            "ingredients": ingredients,
            "method": self.method.toPlainText(),
            "link": self.link.text(),
            "diet": self.diet_type.currentText(),
            "main_ingredient": self.main_ingredient.currentText()
        })

    def init_ui(self):
        """Initialize the user interface with two-panel layout"""
        main_widget = QWidget()
        main_layout = QHBoxLayout()

        # Left panel - Recipe list (1/5 of width)
        left_panel = self.create_left_panel()
        
        # Right panel container
        right_container = QWidget()
        right_container_layout = QVBoxLayout()
        
        # Create both panels but only show one
        self.edit_panel = self.create_right_panel_edit()
        self.view_panel = self.create_right_panel_view()
        
        # Initially show view panel
        right_container_layout.addWidget(self.view_panel)
        right_container.setLayout(right_container_layout)
        self.right_panel_container = right_container

        # Add panels to main layout with proper proportions
        main_layout.addWidget(left_panel, 1)  # 1/5
        main_layout.addWidget(right_container, 4)  # 4/5

        main_widget.setLayout(main_layout)
        self.setCentralWidget(main_widget)

    def create_left_panel(self):
        """Create the left panel with recipe list, filters, and search"""
        panel = QFrame()
        panel.setFrameShape(QFrame.StyledPanel)
        layout = QVBoxLayout()

        # Title
        title = QLabel("Recipes")
        title.setStyleSheet("font-weight: bold; font-size: 14px;")
        layout.addWidget(title)

        # Diet Filter section
        diet_label = QLabel("Diet Filter")
        diet_label.setStyleSheet("font-weight: bold; font-size: 11px; margin-top: 10px;")
        layout.addWidget(diet_label)
        
        self.diet_filter = QComboBox()
        self.diet_filter.addItems(["All", "Vegan", "Vegetarian", "Meat"])
        self.diet_filter.currentTextChanged.connect(self.filter_recipes)
        layout.addWidget(self.diet_filter)

        # Main Ingredient Filter section
        main_ing_label = QLabel("Main Ingredient Filter")
        main_ing_label.setStyleSheet("font-weight: bold; font-size: 11px; margin-top: 10px;")
        layout.addWidget(main_ing_label)

        self.main_ingredient_filter = QComboBox()
        self.main_ingredient_filter.addItems(["All", "Chicken", "Beef", "Fish", "Prawns", "Eggs", "Vegetable"])
        self.main_ingredient_filter.currentTextChanged.connect(self.filter_recipes)
        layout.addWidget(self.main_ingredient_filter)

        # Search section
        search_label = QLabel("Search")
        search_label.setStyleSheet("font-weight: bold; font-size: 11px; margin-top: 10px;")
        layout.addWidget(search_label)
        
        self.search_box = QLineEdit()
        self.search_box.setPlaceholderText("Search by name or ingredient...")
        self.search_box.textChanged.connect(self.filter_recipes)
        layout.addWidget(self.search_box)

        # Recipe list
        self.recipe_list = QListWidget()
        self.recipe_list.itemClicked.connect(self.on_recipe_selected)
        self.recipe_list.setContextMenuPolicy(Qt.CustomContextMenu)
        self.recipe_list.customContextMenuRequested.connect(self.show_recipe_list_context_menu)
        layout.addWidget(self.recipe_list)

        # Button layout
        buttons_layout = QVBoxLayout()
        
        # Add button
        add_button = QPushButton("+ New Recipe")
        add_button.clicked.connect(self.add_new_recipe)
        buttons_layout.addWidget(add_button)

        # Edit button
        self.edit_recipe_button = QPushButton("Edit Recipe")
        self.edit_recipe_button.clicked.connect(self.switch_to_edit_mode)
        self.edit_recipe_button.setEnabled(False)  # Disabled until a recipe is selected
        buttons_layout.addWidget(self.edit_recipe_button)

        # Delete button
        delete_button = QPushButton("Delete Recipe")
        delete_button.clicked.connect(self.delete_recipe)
        buttons_layout.addWidget(delete_button)
        
        layout.addLayout(buttons_layout)

        panel.setLayout(layout)
        return panel

    def create_right_panel_edit(self):
        """Create the right panel with recipe details"""
        panel = QFrame()
        panel.setFrameShape(QFrame.StyledPanel)
        layout = QVBoxLayout()

        # Create scroll area for all content
        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        scroll_widget = QWidget()
        scroll_layout = QVBoxLayout()

        # Recipe name section
        name_label = QLabel("Name of Recipe")
        name_label.setStyleSheet("font-weight: bold;")
        self.recipe_name = PlainTextEdit(min_height=35)
        self.recipe_name.textChanged.connect(self.save_current_recipe)
        scroll_layout.addWidget(name_label)
        scroll_layout.addWidget(self.recipe_name)

        # Diet dropdown section
        diet_label = QLabel("Type")
        diet_label.setStyleSheet("font-weight: bold;")
        self.diet_type = QComboBox()
        self.diet_type.addItems(["Meat", "Vegetarian", "Vegan"])
        self.diet_type.currentTextChanged.connect(self.save_current_recipe)
        scroll_layout.addWidget(diet_label)
        scroll_layout.addWidget(self.diet_type)

        # Main Ingredient dropdown section
        main_ing_label = QLabel("Main Ingredient")
        main_ing_label.setStyleSheet("font-weight: bold;")
        self.main_ingredient = QComboBox()
        self.main_ingredient.addItems(["", "Chicken", "Beef", "Fish", "Prawns", "Eggs", "Vegetable"])
        self.main_ingredient.currentTextChanged.connect(self.save_current_recipe)
        scroll_layout.addWidget(main_ing_label)
        scroll_layout.addWidget(self.main_ingredient)

        # Save button
        save_button = QPushButton("Save and Return to View Mode")
        save_button.setStyleSheet("background-color: #4CAF50; color: white; font-weight: bold; padding: 8px; margin: 10px 0;")
        save_button.clicked.connect(self.save_and_return_to_view)
        scroll_layout.addWidget(save_button)

        # Image section
        image_label = QLabel("Image")
        image_label.setStyleSheet("font-weight: bold;")
        scroll_layout.addWidget(image_label)

        image_container = QVBoxLayout()
        self.image_display = QLabel()
        self.image_display.setMinimumHeight(150)
        self.image_display.setStyleSheet("border: 1px solid #ccc; background-color: #f9f9f9;")
        self.image_display.setAlignment(Qt.AlignCenter)
        self.image_display.setText("Right-click to paste image")
        self.image_display.setContextMenuPolicy(Qt.CustomContextMenu)
        self.image_display.customContextMenuRequested.connect(self.show_image_context_menu)
        image_container.addWidget(self.image_display)

        scroll_layout.addLayout(image_container)

        # Ingredients section
        ingredients_label = QLabel("Ingredients")
        ingredients_label.setStyleSheet("font-weight: bold;")
        scroll_layout.addWidget(ingredients_label)
        
        self.ingredients_table = QTableWidget()
        self.ingredients_table.setColumnCount(4)
        self.ingredients_table.setHorizontalHeaderLabels(["", "Amount", "Unit", "Ingredient"])
        self.ingredients_table.setSelectionBehavior(QTableWidget.SelectRows)
        self.ingredients_table.setSelectionMode(QTableWidget.ExtendedSelection)
        self.ingredients_table.horizontalHeader().setSectionResizeMode(0, QHeaderView.Fixed)
        self.ingredients_table.horizontalHeader().setSectionResizeMode(1, QHeaderView.Fixed)
        self.ingredients_table.horizontalHeader().setSectionResizeMode(2, QHeaderView.Fixed)
        self.ingredients_table.horizontalHeader().setSectionResizeMode(3, QHeaderView.ResizeToContents)
        self.ingredients_table.setColumnWidth(0, 30)   # Checkbox
        self.ingredients_table.setColumnWidth(1, 100)  # Amount (wider to fit label)
        self.ingredients_table.setColumnWidth(2, 120)  # Unit
        self.ingredients_table.setMinimumWidth(300)    # Minimum width
        self.ingredients_table.setMaximumWidth(800)    # Maximum width (allow expansion)
        self.ingredients_table.verticalHeader().setDefaultSectionSize(25)
        self.ingredients_table.verticalHeader().setVisible(False)  # Hide row numbers
        # Disable scrolling and resize to fit all content
        self.ingredients_table.setVerticalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        self.ingredients_table.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        self.ingredients_table.setSizeAdjustPolicy(QTableWidget.AdjustToContents)
        self.ingredients_table.cellChanged.connect(self.on_ingredient_cell_changed)
        self.ingredients_table.setContextMenuPolicy(Qt.CustomContextMenu)
        self.ingredients_table.customContextMenuRequested.connect(self.show_ingredient_context_menu)
        scroll_layout.addWidget(self.ingredients_table)
        
        # Ingredient buttons row
        ingredients_buttons_layout = QHBoxLayout()

        add_ing_button = QPushButton("Add Ingredient")
        add_ing_button.clicked.connect(self.add_ingredient)
        ingredients_buttons_layout.addWidget(add_ing_button)

        edit_ing_button = QPushButton("Toggle Edit")
        edit_ing_button.clicked.connect(self.toggle_edit_ingredient)
        ingredients_buttons_layout.addWidget(edit_ing_button)

        remove_ing_button = QPushButton("Remove Selected Ingredient(s)")
        remove_ing_button.clicked.connect(self.remove_selected_ingredients)
        ingredients_buttons_layout.addWidget(remove_ing_button)

        move_up_button = QPushButton("Move Selected Up")
        move_up_button.clicked.connect(self.move_ingredient_up)
        ingredients_buttons_layout.addWidget(move_up_button)

        move_down_button = QPushButton("Move Selected Down")
        move_down_button.clicked.connect(self.move_ingredient_down)
        ingredients_buttons_layout.addWidget(move_down_button)

        paste_ing_button = QPushButton("Paste Ingredients")
        paste_ing_button.clicked.connect(self.paste_ingredients)
        ingredients_buttons_layout.addWidget(paste_ing_button)

        copy_ing_button = QPushButton("Copy Ingredients")
        copy_ing_button.clicked.connect(self.copy_ingredients)
        ingredients_buttons_layout.addWidget(copy_ing_button)

        scroll_layout.addLayout(ingredients_buttons_layout)

        # Instructions section
        instructions_label = QLabel("Instructions")
        instructions_label.setStyleSheet("font-weight: bold;")
        scroll_layout.addWidget(instructions_label)
        
        # Formatting toolbar for method
        method_toolbar_layout = QHBoxLayout()
        
        bold_button = QPushButton("B")
        bold_button.setMaximumWidth(35)
        bold_button.setStyleSheet("font-weight: bold; font-size: 12px;")
        bold_button.clicked.connect(self.method_bold)
        method_toolbar_layout.addWidget(bold_button)
        
        italic_button = QPushButton("I")
        italic_button.setMaximumWidth(35)
        italic_button.setStyleSheet("font-style: italic; font-size: 12px;")
        italic_button.clicked.connect(self.method_italic)
        method_toolbar_layout.addWidget(italic_button)
        
        underline_button = QPushButton("U")
        underline_button.setMaximumWidth(35)
        underline_button.setStyleSheet("text-decoration: underline; font-size: 12px;")
        underline_button.clicked.connect(self.method_underline)
        method_toolbar_layout.addWidget(underline_button)
        
        bullet_button = QPushButton("•")
        bullet_button.setMaximumWidth(35)
        bullet_button.setStyleSheet("font-size: 14px;")
        bullet_button.clicked.connect(self.method_bullet)
        method_toolbar_layout.addWidget(bullet_button)

        numbered_button = QPushButton("1.")
        numbered_button.setMaximumWidth(35)
        numbered_button.setStyleSheet("font-size: 12px;")
        numbered_button.clicked.connect(self.method_numbered_bullet)
        method_toolbar_layout.addWidget(numbered_button)

        method_toolbar_layout.addStretch()
        
        scroll_layout.addLayout(method_toolbar_layout)

        self.method = PlainTextEdit(min_height=100)
        self.method.textChanged.connect(self.save_current_recipe)
        self.method.setContextMenuPolicy(Qt.CustomContextMenu)
        self.method.customContextMenuRequested.connect(self.show_method_context_menu)
        scroll_layout.addWidget(self.method)

        # Link section
        link_label = QLabel("Link")
        link_label.setStyleSheet("font-weight: bold;")
        self.link = ClickableLineEdit()
        self.link.setPlaceholderText("Enter URL here...")
        self.link.textChanged.connect(self.on_link_changed)
        self.link.textChanged.connect(self.save_current_recipe)
        self.link.setStyleSheet("color: blue; text-decoration: underline;")
        
        scroll_layout.addWidget(link_label)
        scroll_layout.addWidget(self.link)

        # Stretch to fill remaining space
        scroll_layout.addStretch()

        scroll_widget.setLayout(scroll_layout)
        scroll.setWidget(scroll_widget)
        layout.addWidget(scroll)

        panel.setLayout(layout)
        return panel

    def create_right_panel_view(self):
        """Create the right panel with recipe details in view-only format"""
        panel = QFrame()
        panel.setFrameShape(QFrame.StyledPanel)
        layout = QVBoxLayout()

        # Create scroll area for all content
        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        self.view_content = QTextBrowser()
        self.view_content.setOpenExternalLinks(True)
        self.view_content.setStyleSheet("""
            QTextBrowser {
                font-family: 'Times New Roman', serif;
                font-size: 12pt;
                background-color: white;
                padding: 20px;
                line-height: 1.6;
            }
        """)
        # Connect anchor click to handle image clicks
        self.view_content.anchorClicked.connect(self.on_view_anchor_clicked)
        self.view_content.setOpenLinks(False)  # Handle links manually

        scroll.setWidget(self.view_content)
        layout.addWidget(scroll)

        panel.setLayout(layout)
        return panel

    def on_view_anchor_clicked(self, url):
        """Handle clicks on links in view mode"""
        url_str = url.toString()
        if url_str == "#show_image":
            self.show_full_image()
        elif url_str.startswith("#ingredient:"):
            # Extract ingredient name and show quantity popup
            ingredient_name = url_str.replace("#ingredient:", "")
            self.show_ingredient_popup(ingredient_name)
        elif url_str.startswith("http"):
            webbrowser.open(url_str)

    def show_ingredient_popup(self, ingredient_name):
        """Show a popup with the ingredient quantity that closes on click-outside"""
        if not self.current_recipe or not self.recipes:
            return

        recipe = self.recipes[self.current_recipe]
        ingredients = recipe.get('ingredients', [])

        qty_str = "Quantity not found"
        title = ingredient_name

        # Find the matching ingredient
        for ing in ingredients:
            if isinstance(ing, dict) and not ing.get('is_title', False):
                ing_text = ing.get('ingredient', '').lower()
                if ingredient_name.lower() in ing_text or ing_text in ingredient_name.lower():
                    amount = ing.get('amount', ing.get('qty', ''))
                    unit = ing.get('unit', '')
                    if unit == "-":
                        unit = ""

                    # Build the quantity string
                    if amount and unit:
                        qty_str = f"{amount} {unit}"
                    elif amount:
                        qty_str = amount
                    else:
                        qty_str = "No quantity specified"

                    title = ing.get('ingredient', ingredient_name)
                    break

        # Create a lightweight popup dialog that closes on focus loss
        popup = QDialog(self, Qt.Popup | Qt.FramelessWindowHint)
        popup.setStyleSheet("""
            QDialog {
                background-color: #34495e;
                border: 2px solid #3498db;
                border-radius: 8px;
                padding: 10px;
            }
            QLabel {
                color: white;
                font-size: 12pt;
            }
        """)

        layout = QVBoxLayout()
        layout.setContentsMargins(15, 10, 15, 10)

        title_label = QLabel(f"<b>{title}</b>")
        title_label.setStyleSheet("color: #3498db; font-size: 11pt;")
        title_label.setAlignment(Qt.AlignCenter)
        layout.addWidget(title_label)

        qty_label = QLabel(qty_str)
        qty_label.setStyleSheet("color: white; font-size: 14pt;")
        qty_label.setAlignment(Qt.AlignCenter)
        layout.addWidget(qty_label)

        popup.setLayout(layout)

        # Position popup near the cursor
        cursor_pos = self.cursor().pos()
        popup.move(cursor_pos.x() + 10, cursor_pos.y() + 10)
        popup.show()

    def show_full_image(self):
        """Show the full-size image in a popup dialog"""
        if not self.current_recipe or not self.recipes:
            return

        recipe = self.recipes[self.current_recipe]
        if not recipe.get('image'):
            return

        try:
            pixmap = QPixmap()
            pixmap.loadFromData(bytes.fromhex(recipe['image']))

            # Create popup dialog
            dialog = QDialog(self)
            dialog.setWindowTitle(f"Image - {recipe.get('name', 'Recipe')}")
            dialog.setModal(True)

            layout = QVBoxLayout()

            # Create label to display image
            image_label = QLabel()
            image_label.setPixmap(pixmap)
            image_label.setAlignment(Qt.AlignCenter)
            image_label.setSizePolicy(QSizePolicy.Expanding, QSizePolicy.Expanding)

            # Add scroll area for large images
            scroll = QScrollArea()
            scroll.setWidget(image_label)
            scroll.setWidgetResizable(True)
            layout.addWidget(scroll)

            # Close button
            close_btn = QPushButton("Close")
            close_btn.clicked.connect(dialog.close)
            layout.addWidget(close_btn)

            dialog.setLayout(layout)

            # Set dialog size based on image size, max 80% of screen
            screen = QApplication.primaryScreen().geometry()
            max_width = int(screen.width() * 0.8)
            max_height = int(screen.height() * 0.8)
            dialog_width = min(pixmap.width() + 50, max_width)
            dialog_height = min(pixmap.height() + 100, max_height)
            dialog.resize(dialog_width, dialog_height)

            dialog.exec_()
        except Exception as e:
            print(f"Error showing image: {e}")
    
    def switch_to_edit_mode(self):
        """Switch to edit mode"""
        if self.view_mode == "edit":
            return

        # Save a deep copy of the current recipe state before editing
        if self.current_recipe and self.current_recipe in self.recipes:
            self.original_recipe_state = copy.deepcopy(self.recipes[self.current_recipe])

        self.view_mode = "edit"

        # Get the container layout
        container_layout = self.right_panel_container.layout()

        # Remove view panel
        if self.view_panel and self.view_panel.parent() is self.right_panel_container:
            container_layout.removeWidget(self.view_panel)
            self.view_panel.setParent(None)

        # Add edit panel
        if self.edit_panel:
            container_layout.addWidget(self.edit_panel)
    
    def switch_to_view_mode(self):
        """Switch to view mode"""
        if self.view_mode == "view":
            return

        self.view_mode = "view"

        # Get the container layout
        container_layout = self.right_panel_container.layout()

        # Remove edit panel
        if self.edit_panel and self.edit_panel.parent() is self.right_panel_container:
            container_layout.removeWidget(self.edit_panel)
            self.edit_panel.setParent(None)

        # Add view panel
        if self.view_panel:
            container_layout.addWidget(self.view_panel)

        # Update the view content
        self.refresh_view_panel()

    def save_and_return_to_view(self):
        """Show save confirmation dialog and return to view mode"""
        # Stop any pending save timer
        if self._save_timer and self._save_timer.isActive():
            self._save_timer.stop()

        reply = QMessageBox.question(
            self,
            "Save All Changes",
            "Do you want to save all changes made to this recipe?",
            QMessageBox.Ok | QMessageBox.Cancel,
            QMessageBox.Ok
        )

        if reply == QMessageBox.Cancel:
            # Restore the original recipe state
            if self.original_recipe_state and self.current_recipe:
                self.recipes[self.current_recipe] = self.original_recipe_state
                # Reload the recipe to show the original state
                self.on_recipe_selected(self.recipe_list.currentItem())
        else:
            # Save changes to memory and disk
            self._save_to_memory()
            self.save_recipes()

        # Switch back to view mode
        self.switch_to_view_mode()

        # Clear the stored original state
        self.original_recipe_state = None
    
    def refresh_view_panel(self):
        """Refresh the view panel with current recipe data"""
        if not self.current_recipe or not self.recipes:
            self.view_content.setText("No recipe selected")
            return
        
        recipe = self.recipes[self.current_recipe]
        
        # Build the HTML content for a beautiful recipe view
        html = f"""
        <html>
        <head>
            <style>
                body {{ font-family: 'Georgia', serif; line-height: 1.4; color: #333; margin: 0; padding: 0; }}
                h1 {{ font-size: 2.5em; margin: 0 0 5px 0; color: #2c3e50; border-bottom: 3px solid #3498db; padding-bottom: 5px; }}
                .type {{ font-size: 1.1em; color: #7f8c8d; margin: 0 0 5px 0; font-style: italic; }}
                .image {{ text-align: center; margin: 0; padding: 0; line-height: 1; }}
                .image img {{ max-height: 120px; width: auto; border-radius: 8px; cursor: pointer; display: block; margin: 0 auto; }}
                .image a {{ text-decoration: none; display: block; line-height: 0; }}
                h2 {{ font-size: 1.8em; color: #34495e; margin: 5px 0; border-left: 4px solid #3498db; padding-left: 12px; }}
                .ingredients-grid {{ display: grid; grid-template-columns: 1fr 1fr; gap: 10px; margin: 5px 0; }}
                .ingredient-item {{ background-color: #ecf0f1; padding: 8px 12px; border-radius: 4px; }}
                .method-text {{ white-space: pre-wrap; }}
                .link-section {{ margin-top: 20px; }}
                .link-section a {{ color: #3498db; text-decoration: none; font-weight: bold; }}
                .link-section a:hover {{ text-decoration: underline; }}
            </style>
        </head>
        <body>
        """
        
        # Title
        html += f"<h1>{recipe.get('name', 'Untitled Recipe')}</h1>"
        
        # Type and Main Ingredient
        type_val = recipe.get('diet', 'Meat')
        main_ing_val = recipe.get('main_ingredient', '')
        type_parts = []
        if type_val and type_val != 'All':
            type_parts.append(type_val)
        if main_ing_val:
            type_parts.append(main_ing_val)
        if type_parts:
            html += f"<div class='type'>{' • '.join(type_parts)}</div>"
        
        # Image
        if recipe.get('image'):
            try:
                pixmap = QPixmap()
                pixmap.loadFromData(bytes.fromhex(recipe['image']))
                # Scale image to thumbnail size for display
                scaled_pixmap = pixmap.scaledToHeight(200, Qt.SmoothTransformation)
                # Convert to base64 for embedding
                buffer = QBuffer()
                buffer.open(QIODevice.WriteOnly)
                scaled_pixmap.save(buffer, 'PNG')
                img_data = base64.b64encode(buffer.data()).decode()
                buffer.close()
                html += f"""<div class='image'>
                    <a href='#show_image'><img src='data:image/png;base64,{img_data}'/></a>
                </div>"""
            except:
                pass
        
        # Ingredients
        ingredients = recipe.get('ingredients', [])
        if ingredients and isinstance(ingredients, list):
            html += "<h2>Ingredients</h2>"
            html += "<div class='ingredients-grid'>"
            for ing in ingredients:
                if isinstance(ing, dict) and ing.get('ingredient'):
                    is_title = ing.get('is_title', False)
                    ingredient = ing.get('ingredient', '')

                    if is_title:
                        # Title row - full width, bold
                        html += f"</div><h3 style='margin: 15px 0 10px 0; color: #2c3e50; font-size: 1.2em;'>{ingredient}</h3><div class='ingredients-grid'>"
                    else:
                        # Normal ingredient
                        amount = ing.get('amount', ing.get('qty', ''))
                        unit = ing.get('unit', '')
                        # Don't show dash in view mode
                        if unit == "-":
                            unit = ""
                        if amount and unit:
                            ing_text = f"{amount} {unit} {ingredient}"
                        elif amount:
                            ing_text = f"{amount} {ingredient}"
                        else:
                            ing_text = ingredient
                        html += f"<div class='ingredient-item'>• {ing_text}</div>"
            html += "</div>"
        
        # Instructions - with ingredient hyperlinks
        method = recipe.get('method', '')
        if method:
            html += "<h2>Instructions</h2>"

            # Escape HTML in method text first (but preserve our link markers)
            method_html = method.replace('&', '&amp;').replace('<', '&lt;').replace('>', '&gt;')

            # Parse manual link markers: [[display_text|ingredient_name]]
            # Replace with clickable hyperlinks
            def replace_manual_link(match):
                display_text = match.group(1)
                ingredient_name = match.group(2)
                return f"<a href='#ingredient:{ingredient_name}' style='color: #3498db; text-decoration: underline; cursor: pointer;'>{display_text}</a>"

            method_html = re.sub(
                r'\[\[([^|]+)\|([^\]]+)\]\]',
                replace_manual_link,
                method_html
            )

            html += f"<div class='method-text'>{method_html}</div>"
        
        # Link
        link = recipe.get('link', '')
        if link:
            html += "<div class='link-section'><h2>Recipe Link</h2>"
            display_link = link.replace('https://', '').replace('http://', '')
            html += f"<a href='{link}' target='_blank'>{display_link}</a></div>"
        
        html += """
        </body>
        </html>
        """
        
        self.view_content.setHtml(html)

    def add_new_recipe(self):
        """Add a new recipe"""
        recipe_name = f"New Recipe {len(self.recipes) + 1}"
        self.recipes[recipe_name] = {
            "name": recipe_name,
            "image": None,
            "ingredients": [],
            "method": "",
            "link": "",
            "diet": "Meat",
            "main_ingredient": ""
        }
        self.save_recipes()
        self.refresh_recipe_list()
        # Select the new recipe
        for i in range(self.recipe_list.count()):
            if self.recipe_list.item(i).text() == recipe_name:
                self.recipe_list.setCurrentRow(i)
                self.on_recipe_selected(self.recipe_list.item(i))
                break
        
        # Switch to edit mode for new recipe
        self.switch_to_edit_mode()

    def delete_recipe(self):
        """Delete the currently selected recipe"""
        if not self.current_recipe:
            QMessageBox.warning(self, "No Recipe Selected", "Please select a recipe to delete.")
            return

        # Stop any pending saves for this recipe
        if self._save_timer and self._save_timer.isActive():
            self._save_timer.stop()

        reply = QMessageBox.question(
            self, "Confirm Delete",
            f"Are you sure you want to delete '{self.current_recipe}'?",
            QMessageBox.Yes | QMessageBox.No
        )

        if reply == QMessageBox.Yes:
            del self.recipes[self.current_recipe]
            self.current_recipe = None
            self.save_recipes()
            self.refresh_recipe_list()
            self.clear_recipe_details()

    def on_recipe_selected(self, item):
        """Handle recipe selection from list"""
        # Save any pending changes from previous recipe before switching
        if self._save_timer and self._save_timer.isActive():
            self._save_timer.stop()
            self._do_save()

        self._loading = True  # Prevent saves during loading

        recipe_name = item.text()
        self.current_recipe = recipe_name
        recipe = self.recipes[recipe_name]

        # Update fields
        self.recipe_name.blockSignals(True)
        self.ingredients_table.blockSignals(True)
        self.method.blockSignals(True)
        self.link.blockSignals(True)
        self.diet_type.blockSignals(True)
        self.main_ingredient.blockSignals(True)

        self.recipe_name.setPlainText(recipe.get("name", ""))
        self.method.setPlainText(recipe.get("method", ""))
        self.link.setText(recipe.get("link", ""))

        # Set diet type
        diet = recipe.get("diet", "Meat")
        index = self.diet_type.findText(diet)
        if index >= 0:
            self.diet_type.setCurrentIndex(index)

        # Set main ingredient
        main_ing = recipe.get("main_ingredient", "")
        index = self.main_ingredient.findText(main_ing)
        if index >= 0:
            self.main_ingredient.setCurrentIndex(index)
        else:
            self.main_ingredient.setCurrentIndex(0)

        # Load ingredients into table
        self.load_ingredients_table(recipe.get("ingredients", []))

        self.recipe_name.blockSignals(False)
        self.ingredients_table.blockSignals(False)
        self.method.blockSignals(False)
        self.link.blockSignals(False)
        self.diet_type.blockSignals(False)
        self.main_ingredient.blockSignals(False)

        self._loading = False  # Re-enable saving

        # Display image if it exists
        if recipe.get("image"):
            pixmap = QPixmap()
            pixmap.loadFromData(bytes.fromhex(recipe["image"]))
            scaled_pixmap = pixmap.scaledToWidth(400, Qt.SmoothTransformation)
            self.image_display.setPixmap(scaled_pixmap)
        else:
            self.image_display.setText("No image")
        
        # Enable the Edit Recipe button
        self.edit_recipe_button.setEnabled(True)
        
        # Also refresh the view panel if in view mode
        if self.view_mode == "view":
            self.refresh_view_panel()

    def paste_image(self):
        """Paste image from clipboard"""
        if not self.current_recipe:
            QMessageBox.warning(self, "No Recipe Selected", "Please select a recipe first.")
            return

        try:
            from PIL import ImageGrab, Image

            img = ImageGrab.grabclipboard()
            if img is None:
                QMessageBox.warning(self, "No Image", "No image found in clipboard.")
                return
            
            buffer = BytesIO()
            img.save(buffer, format="PNG")
            img_hex = buffer.getvalue().hex()
            
            self.recipes[self.current_recipe]["image"] = img_hex
            self.save_recipes()
            
            # Display the image
            scaled_img = img.copy()
            scaled_img.thumbnail((400, 300), Image.Resampling.LANCZOS)
            
            buffer_display = BytesIO()
            scaled_img.save(buffer_display, format="PNG")
            pixmap = QPixmap()
            pixmap.loadFromData(buffer_display.getvalue())
            self.image_display.setPixmap(pixmap)
            
        except ImportError:
            QMessageBox.warning(self, "PIL Not Found", "Pillow is required for clipboard image support.")
        except Exception as e:
            QMessageBox.critical(self, "Error", f"Failed to paste image: {str(e)}")

    def save_current_recipe(self):
        """Schedule a debounced save of the current recipe"""
        if not self.current_recipe or self._loading:
            return

        # Restart the debounce timer (500ms delay)
        if self._save_timer:
            self._save_timer.start(500)

    def clear_recipe_details(self):
        """Clear all recipe detail fields"""
        self._loading = True  # Prevent saves during clearing

        self.recipe_name.blockSignals(True)
        self.ingredients_table.blockSignals(True)
        self.method.blockSignals(True)
        self.link.blockSignals(True)
        self.diet_type.blockSignals(True)
        self.main_ingredient.blockSignals(True)

        self.recipe_name.clear()
        self.ingredients_table.setRowCount(0)
        self.method.clear()
        self.link.clear()
        self.diet_type.setCurrentIndex(0)
        self.main_ingredient.setCurrentIndex(0)
        self.image_display.setText("No recipe selected")

        self.recipe_name.blockSignals(False)
        self.ingredients_table.blockSignals(False)
        self.method.blockSignals(False)
        self.link.blockSignals(False)
        self.diet_type.blockSignals(False)
        self.main_ingredient.blockSignals(False)

        self._loading = False

    def refresh_recipe_list(self):
        """Refresh the recipe list widget"""
        self.recipe_list.clear()
        for recipe_name in sorted(self.recipes.keys()):
            self.recipe_list.addItem(recipe_name)

    def load_ingredients_table(self, ingredients):
        """Load ingredients into the table widget"""
        self.ingredients_table.blockSignals(True)
        self.ingredients_table.setRowCount(0)

        # If ingredients is a string (old format), handle it gracefully
        if isinstance(ingredients, str):
            self.ingredients_table.blockSignals(False)
            return

        # Load from new format (list of dicts)
        if ingredients:
            for idx, ingredient in enumerate(ingredients):
                self.ingredients_table.insertRow(idx)

                # Check if this is a title row
                is_title = ingredient.get("is_title", False)
                amount_text = ingredient.get("amount", ingredient.get("qty", ""))
                unit_text = ingredient.get("unit", "")

                if is_title:
                    # Title row - bold text, no checkbox, spans all columns
                    title_item = QTableWidgetItem(ingredient.get("ingredient", ""))
                    title_item.setTextAlignment(Qt.AlignCenter)
                    font = title_item.font()
                    font.setBold(True)
                    title_item.setFont(font)
                    self.ingredients_table.setItem(idx, 1, title_item)
                    self.ingredients_table.setSpan(idx, 1, 1, 3)
                    # No checkbox for title rows

                elif not amount_text and (not unit_text or unit_text == "-"):
                    # Merged row - ingredient spans all columns except checkbox
                    checkbox = QCheckBox()
                    checkbox.setChecked(ingredient.get("shop", False))
                    checkbox.setStyleSheet("margin-left: 10px;")
                    checkbox.stateChanged.connect(self.save_current_recipe)
                    self.ingredients_table.setCellWidget(idx, 0, checkbox)

                    ing_item = QTableWidgetItem(ingredient.get("ingredient", ""))
                    ing_item.setTextAlignment(Qt.AlignCenter)
                    self.ingredients_table.setItem(idx, 1, ing_item)
                    self.ingredients_table.setSpan(idx, 1, 1, 3)

                else:
                    # Normal row with separate columns
                    checkbox = QCheckBox()
                    checkbox.setChecked(ingredient.get("shop", False))
                    checkbox.setStyleSheet("margin-left: 10px;")
                    checkbox.stateChanged.connect(self.save_current_recipe)
                    self.ingredients_table.setCellWidget(idx, 0, checkbox)

                    # Amount column (centered)
                    amount_item = QTableWidgetItem(amount_text)
                    amount_item.setTextAlignment(Qt.AlignCenter)
                    self.ingredients_table.setItem(idx, 1, amount_item)

                    # Unit column with dropdown (centered)
                    unit_combo = self.create_centered_unit_combo()
                    unit_combo.setCurrentText(unit_text)
                    self.ingredients_table.setCellWidget(idx, 2, unit_combo)

                    # Ingredient column (centered)
                    ing_item = QTableWidgetItem(ingredient.get("ingredient", ""))
                    ing_item.setTextAlignment(Qt.AlignCenter)
                    self.ingredients_table.setItem(idx, 3, ing_item)

        # Always add one empty row at the end for new entries
        empty_row_idx = self.ingredients_table.rowCount()
        self.ingredients_table.insertRow(empty_row_idx)

        # Add checkbox to empty row
        empty_checkbox = QCheckBox()
        empty_checkbox.setStyleSheet("margin-left: 10px;")
        empty_checkbox.stateChanged.connect(self.save_current_recipe)
        self.ingredients_table.setCellWidget(empty_row_idx, 0, empty_checkbox)

        # Add empty amount item (centered)
        empty_amount = QTableWidgetItem("")
        empty_amount.setTextAlignment(Qt.AlignCenter)
        self.ingredients_table.setItem(empty_row_idx, 1, empty_amount)

        # Add unit combo to empty row (centered)
        empty_unit_combo = self.create_centered_unit_combo()
        self.ingredients_table.setCellWidget(empty_row_idx, 2, empty_unit_combo)

        # Add empty ingredient item (centered)
        empty_ing = QTableWidgetItem("")
        empty_ing.setTextAlignment(Qt.AlignCenter)
        self.ingredients_table.setItem(empty_row_idx, 3, empty_ing)

        self.ingredients_table.blockSignals(False)
        self.resize_ingredients_table()

    def create_centered_unit_combo(self):
        """Create a centered unit combobox"""
        unit_combo = QComboBox()
        unit_combo.addItems(self.COMMON_UNITS)
        unit_combo.setEditable(True)
        unit_combo.lineEdit().setAlignment(Qt.AlignCenter)
        unit_combo.lineEdit().setReadOnly(True)
        unit_combo.currentTextChanged.connect(self.save_current_recipe)
        return unit_combo

    def resize_ingredients_table(self):
        """Resize the ingredients table to fit all rows without scrolling"""
        # Calculate total height needed
        height = self.ingredients_table.horizontalHeader().height()
        for i in range(self.ingredients_table.rowCount()):
            height += self.ingredients_table.rowHeight(i)
        # Add a small margin
        height += 10
        self.ingredients_table.setFixedHeight(height)

    def on_ingredient_cell_changed(self, row, _col):
        """Handle ingredient cell changes and re-merge if needed"""
        # Skip if this is a programmatic change
        if self.ingredients_table.signalsBlocked():
            return

        # Check if the row should be merged (no amount and no unit)
        # Only check rows that aren't the last empty row
        if row < self.ingredients_table.rowCount() - 1:
            self.check_and_merge_row(row)

        self.save_current_recipe()

    def check_and_merge_row(self, row):
        """Check if a row should be merged and merge/unmerge accordingly"""
        # Get amount from column 1
        amount_item = self.ingredients_table.item(row, 1)
        amount_text = amount_item.text() if amount_item else ""

        # Check if row is currently merged (span > 1)
        is_merged = self.ingredients_table.columnSpan(row, 1) > 1

        if is_merged:
            # Row is merged, check if user started typing (which would mean they want to unmerge)
            # We don't auto-unmerge here, user must use Edit Ingredient button
            pass
        else:
            # Row is not merged, check if it should be (no amount, no unit)
            unit_widget = self.ingredients_table.cellWidget(row, 2)
            unit_text = ""
            if isinstance(unit_widget, QComboBox):
                unit_text = unit_widget.currentText()

            ingredient_item = self.ingredients_table.item(row, 3)
            ingredient_text = ingredient_item.text() if ingredient_item else ""

            # If there's an ingredient but no amount and no unit (or dash), merge the row
            if ingredient_text and not amount_text and (not unit_text or unit_text == "-"):
                # Remove the unit widget first
                self.ingredients_table.removeCellWidget(row, 2)

                # Move ingredient text to column 1 and merge
                new_item = QTableWidgetItem(ingredient_text)
                new_item.setTextAlignment(Qt.AlignCenter)  # Center-align merged cells
                self.ingredients_table.setItem(row, 1, new_item)
                self.ingredients_table.setSpan(row, 1, 1, 3)

                # Clear column 3 (it's now part of the span)
                self.ingredients_table.setItem(row, 3, None)

                # Resize table after merging
                self.resize_ingredients_table()

    def is_title_row(self, row):
        """Check if a row is a title row (no checkbox visible)"""
        checkbox = self.ingredients_table.cellWidget(row, 0)
        if checkbox is None:
            return True
        if isinstance(checkbox, QCheckBox) and not checkbox.isVisible():
            return True
        return False

    def toggle_edit_ingredient(self):
        """Toggle between three states: normal → merged → title → normal"""
        current_row = self.ingredients_table.currentRow()

        if current_row < 0:
            QMessageBox.warning(self, "No Selection", "Please select an ingredient row to toggle.")
            return

        # Don't allow toggling the last empty row
        if current_row == self.ingredients_table.rowCount() - 1:
            QMessageBox.warning(self, "Cannot Toggle", "Cannot toggle the empty row.")
            return

        # Check current state
        is_merged = self.ingredients_table.columnSpan(current_row, 1) > 1
        is_title = self.is_title_row(current_row)

        if is_title:
            # TITLE → NORMAL: Restore to normal three-column layout
            merged_item = self.ingredients_table.item(current_row, 1)
            ingredient_text = merged_item.text() if merged_item else ""

            # Unmerge the row
            self.ingredients_table.setSpan(current_row, 1, 1, 1)

            # Block signals to prevent saving during setup
            self.ingredients_table.blockSignals(True)

            # Add checkbox back
            checkbox = QCheckBox()
            checkbox.setStyleSheet("margin-left: 10px;")
            checkbox.stateChanged.connect(self.save_current_recipe)
            self.ingredients_table.setCellWidget(current_row, 0, checkbox)

            # Set up the three columns (centered)
            amount_item = QTableWidgetItem("")
            amount_item.setTextAlignment(Qt.AlignCenter)
            self.ingredients_table.setItem(current_row, 1, amount_item)

            unit_combo = self.create_centered_unit_combo()
            self.ingredients_table.setCellWidget(current_row, 2, unit_combo)

            ing_item = QTableWidgetItem(ingredient_text)
            ing_item.setTextAlignment(Qt.AlignCenter)
            self.ingredients_table.setItem(current_row, 3, ing_item)

            self.ingredients_table.blockSignals(False)

            self.ingredients_table.setCurrentCell(current_row, 1)
            self.ingredients_table.editItem(self.ingredients_table.item(current_row, 1))

        elif is_merged:
            # MERGED → TITLE: Convert to title row (bold, no checkbox)
            merged_item = self.ingredients_table.item(current_row, 1)
            ingredient_text = merged_item.text() if merged_item else ""

            # Block signals
            self.ingredients_table.blockSignals(True)

            # Hide/remove the checkbox
            self.ingredients_table.removeCellWidget(current_row, 0)

            # Create bold title item
            title_item = QTableWidgetItem(ingredient_text)
            title_item.setTextAlignment(Qt.AlignCenter)
            font = title_item.font()
            font.setBold(True)
            title_item.setFont(font)
            self.ingredients_table.setItem(current_row, 1, title_item)

            self.ingredients_table.blockSignals(False)

            self.resize_ingredients_table()
            self.save_current_recipe()

        else:
            # NORMAL → MERGED: Combine three columns into one merged row
            amount_item = self.ingredients_table.item(current_row, 1)
            ingredient_item = self.ingredients_table.item(current_row, 3)

            ingredient_text = ingredient_item.text() if ingredient_item else ""

            if not ingredient_text.strip():
                QMessageBox.warning(self, "Cannot Merge", "Cannot merge a row with no ingredient name.")
                return

            # Block signals to prevent saving during setup
            self.ingredients_table.blockSignals(True)

            # Remove the unit widget
            self.ingredients_table.removeCellWidget(current_row, 2)

            # Create merged cell in column 1 with ingredient text
            merged_item = QTableWidgetItem(ingredient_text)
            merged_item.setTextAlignment(Qt.AlignCenter)
            self.ingredients_table.setItem(current_row, 1, merged_item)
            self.ingredients_table.setSpan(current_row, 1, 1, 3)

            # Clear column 3 (it's now part of the span)
            self.ingredients_table.setItem(current_row, 3, None)

            self.ingredients_table.blockSignals(False)

            self.resize_ingredients_table()
            self.save_current_recipe()

    def filter_recipes(self):
        """Filter recipes based on search, diet filter, and main ingredient filter"""
        search_text = self.search_box.text().lower() if self.search_box else ""
        diet_filter = self.diet_filter.currentText() if self.diet_filter else "All"
        main_ing_filter = self.main_ingredient_filter.currentText() if self.main_ingredient_filter else "All"

        self.recipe_list.clear()

        for recipe_name in sorted(self.recipes.keys()):
            recipe = self.recipes[recipe_name]

            # Check diet filter
            recipe_diet = recipe.get("diet", "All")
            if diet_filter != "All" and recipe_diet != diet_filter:
                continue

            # Check main ingredient filter
            recipe_main_ing = recipe.get("main_ingredient", "")
            if main_ing_filter != "All" and recipe_main_ing != main_ing_filter:
                continue

            # Check search text
            if search_text:
                name_match = search_text in recipe_name.lower()
                # Check in ingredients
                ingredients = recipe.get("ingredients", [])
                ingredients_match = False

                if isinstance(ingredients, list):
                    ingredients_match = any(search_text in ing.get("ingredient", "").lower() for ing in ingredients)

                if not (name_match or ingredients_match):
                    continue

            self.recipe_list.addItem(recipe_name)

    def load_recipes(self):
        """Load recipes from JSON file"""
        if self.recipes_file.exists():
            try:
                with open(self.recipes_file, "r") as f:
                    self.recipes = json.load(f)
            except Exception as e:
                print(f"Error loading recipes: {e}")
                self.recipes = {}
        self.refresh_recipe_list()

    def save_recipes(self):
        """Save recipes to JSON file"""
        try:
            with open(self.recipes_file, "w") as f:
                json.dump(self.recipes, f, indent=2)
        except Exception as e:
            print(f"Error saving recipes: {e}")

    def show_recipe_list_context_menu(self, position):
        """Show context menu for recipe list with edit and delete options"""
        item = self.recipe_list.itemAt(position)
        if not item:
            return

        context_menu = QMenu(self)

        edit_action = context_menu.addAction("Edit Recipe")
        edit_action.triggered.connect(self.switch_to_edit_mode)

        delete_action = context_menu.addAction("Delete Recipe")
        delete_action.triggered.connect(self.delete_recipe)

        context_menu.exec_(self.recipe_list.mapToGlobal(position))

    def show_image_context_menu(self, position):
        """Show context menu for image pasting"""
        context_menu = QMenu(self)
        paste_action = context_menu.addAction("Paste Image from Clipboard")
        paste_action.triggered.connect(self.paste_image)
        context_menu.exec_(self.image_display.mapToGlobal(position))

    def show_method_context_menu(self, position):
        """Show context menu for method text with ingredient linking"""
        context_menu = QMenu(self)

        # Add standard text editing actions
        context_menu.addAction("Cut", self.method.cut)
        context_menu.addAction("Copy", self.method.copy)
        context_menu.addAction("Paste", self.method.paste)
        context_menu.addSeparator()

        # Check if there's selected text
        cursor = self.method.textCursor()
        selected_text = cursor.selectedText().strip()

        if selected_text:
            # Add "Link to Ingredient" submenu
            link_menu = context_menu.addMenu("Link to Ingredient")

            # Get list of ingredients
            for row in range(self.ingredients_table.rowCount() - 1):  # Skip last empty row
                checkbox_widget = self.ingredients_table.cellWidget(row, 0)
                is_title = checkbox_widget is None

                if is_title:
                    continue  # Skip title rows

                # Get ingredient name
                is_merged = self.ingredients_table.columnSpan(row, 1) > 1
                if is_merged:
                    ingredient_item = self.ingredients_table.item(row, 1)
                else:
                    ingredient_item = self.ingredients_table.item(row, 3)

                if ingredient_item and ingredient_item.text().strip():
                    ing_name = ingredient_item.text().strip()
                    action = link_menu.addAction(ing_name)
                    # Use lambda with default argument to capture current ing_name
                    action.triggered.connect(
                        lambda _, name=ing_name, text=selected_text: self.link_text_to_ingredient(text, name)
                    )

            if link_menu.isEmpty():
                link_menu.addAction("No ingredients available").setEnabled(False)

            # Add option to remove link if selected text contains a link marker
            if "[[" in selected_text or "]]" in selected_text:
                context_menu.addAction("Remove Ingredient Link", self.remove_ingredient_link)

        context_menu.exec_(self.method.mapToGlobal(position))

    def link_text_to_ingredient(self, display_text, ingredient_name):
        """Wrap selected text with ingredient link marker"""
        cursor = self.method.textCursor()
        if cursor.hasSelection():
            # Replace selection with linked format: [[display_text|ingredient_name]]
            linked_text = f"[[{display_text}|{ingredient_name}]]"
            cursor.insertText(linked_text)

    def remove_ingredient_link(self):
        """Remove ingredient link markers from selected text"""
        cursor = self.method.textCursor()
        if cursor.hasSelection():
            selected = cursor.selectedText()
            # Remove link markers but keep display text
            # Pattern: [[display_text|ingredient_name]] -> display_text
            cleaned = re.sub(r'\[\[([^|]+)\|[^\]]+\]\]', r'\1', selected)
            cursor.insertText(cleaned)

    def show_ingredient_context_menu(self, position):
        """Show context menu for ingredient deletion"""
        current_row = self.ingredients_table.rowAt(position.y())
        if current_row < 0:
            return
        
        # Don't delete if it's the last empty row (unless there are no other rows)
        is_last_row = current_row == self.ingredients_table.rowCount() - 1
        is_empty_row = True
        for col in range(self.ingredients_table.columnCount()):
            widget = self.ingredients_table.cellWidget(current_row, col)
            item = self.ingredients_table.item(current_row, col)
            if widget and isinstance(widget, QCheckBox):
                if widget.isChecked():
                    is_empty_row = False
                    break
            if item and item.text().strip():
                is_empty_row = False
                break
        
        # Allow deletion of empty row only if there are other rows
        if is_last_row and is_empty_row and self.ingredients_table.rowCount() == 1:
            return
        
        context_menu = QMenu(self)
        delete_action = context_menu.addAction("Delete Ingredient")
        delete_action.triggered.connect(lambda: self.delete_ingredient(current_row))
        context_menu.exec_(self.ingredients_table.mapToGlobal(position))
    
    def delete_ingredient(self, row):
        """Delete the ingredient at the specified row"""
        self.ingredients_table.removeRow(row)

        # Ensure there's always an empty row at the bottom
        if self.ingredients_table.rowCount() == 0:
            self.ingredients_table.insertRow(0)
            # Add checkbox to the new empty row
            empty_checkbox = QCheckBox()
            empty_checkbox.setStyleSheet("margin-left: 10px;")
            empty_checkbox.stateChanged.connect(self.save_current_recipe)
            self.ingredients_table.setCellWidget(0, 0, empty_checkbox)

            # Add centered empty cells
            empty_amount = QTableWidgetItem("")
            empty_amount.setTextAlignment(Qt.AlignCenter)
            self.ingredients_table.setItem(0, 1, empty_amount)

            empty_unit_combo = self.create_centered_unit_combo()
            self.ingredients_table.setCellWidget(0, 2, empty_unit_combo)

            empty_ing = QTableWidgetItem("")
            empty_ing.setTextAlignment(Qt.AlignCenter)
            self.ingredients_table.setItem(0, 3, empty_ing)

        # Resize table after deleting row
        self.resize_ingredients_table()

        self.save_current_recipe()

    def parse_ingredient_line(self, line):
        """
        Parse an ingredient line and extract amount, unit, and ingredient name.
        
        Handles formats like:
        - "1 tbsp flour"
        - "2 cups sugar"
        - "1/2 tsp salt"
        - "½ cup flour" (unicode fractions)
        - "3 eggs"
        - "1 handful baby arugula"
        - "butter, melted"
        - "salt, to taste"
        
        Returns: (amount, unit, ingredient)
        """
        line = line.strip()
        if not line:
            return "", "", ""
        
        # Convert Unicode fractions to text format
        unicode_fractions = {
            "½": "1/2", "⅓": "1/3", "⅔": "2/3",
            "¼": "1/4", "¾": "3/4", "⅕": "1/5",
            "⅖": "2/5", "⅗": "3/5", "⅘": "4/5",
            "⅙": "1/6", "⅚": "5/6", "⅐": "1/7",
            "⅛": "1/8", "⅜": "3/8", "⅝": "5/8",
            "⅞": "7/8", "⅑": "1/9", "⅒": "1/10"
        }
        
        for unicode_frac, text_frac in unicode_fractions.items():
            line = line.replace(unicode_frac, text_frac)
        
        # Common units to match - order matters! Longer units first to prevent partial matches
        units = [
            "tablespoons", "tablespoon", "tbsp",
            "teaspoons", "teaspoon", "tsp",
            "cups", "cup",
            "grams", "gram", "kg",
            "milliliters", "milliliter", "ml",
            "liters", "liter",
            "ounces", "ounce", "oz",
            "pounds", "pound", "lbs", "lb",
            "pints", "pint",
            "quarts", "quart",
            "gallons", "gallon",
            "handfuls", "handful",
            "dash", "pinch", "splash",
            "c", "g", "l"  # Single letter units last, require word boundary
        ]

        # Create pattern that captures: amount, unit, and remaining ingredient
        # Amount pattern: matches numbers like "1", "1.5", "1/2", "2 1/2", etc.
        amount_pattern = r'^(\d+(?:\s*\/\s*\d+)?(?:\s+\d+\s*\/\s*\d+)?|\d+\.\d+|\d+)?\s*'
        # Unit pattern: matches common units (case-insensitive) with word boundary
        # The \b ensures units like "g" don't match the start of "garlic"
        unit_pattern = r'(' + '|'.join(units) + r')(?:\b|\s|$)\s*'

        # Full pattern to match amount, then unit, then capture remaining as ingredient
        full_pattern = amount_pattern + unit_pattern
        match = re.match(full_pattern, line, re.IGNORECASE)

        amount = ""
        unit = ""
        ingredient = line

        # If no match with unit, try matching just the amount
        if not match:
            amount_only_pattern = r'^(\d+(?:\s*\/\s*\d+)?(?:\s+\d+\s*\/\s*\d+)?|\d+\.\d+|\d+)\s+'
            amount_only_match = re.match(amount_only_pattern, line)
            if amount_only_match:
                amount = amount_only_match.group(1)
                ingredient = line[len(amount_only_match.group(0)):].strip()
                return amount.strip(), "", ingredient

        if match:
            amount = match.group(1) if match.group(1) else ""
            unit = match.group(2) if match.group(2) else ""
            
            # Remove matched portion from line to get ingredient
            matched_text = match.group(0)
            ingredient = line[len(matched_text):].strip()
            
            # Clean up ingredient - remove extra descriptive text after commas
            # Keep only the main ingredient name before the first comma
            if ", " in ingredient:
                # Check if there's a parenthetical descriptor (like "finely diced")
                # If the part before comma is short (like "to taste"), keep everything up to the comma
                comma_idx = ingredient.find(",")
                before_comma = ingredient[:comma_idx].strip()
                after_comma = ingredient[comma_idx+1:].strip()
                
                # If after comma contains descriptors like "to taste", "for garnish", etc., keep only ingredient
                descriptors = ["to taste", "for garnish", "finely diced", "finely chopped", 
                              "diced", "chopped", "minced", "sliced", "cubed", "optional",
                              "or sub", "cooked", "raw", "store bought", "homemade"]
                
                if any(desc in after_comma.lower() for desc in descriptors):
                    ingredient = before_comma
                else:
                    # Keep everything up to comma if it's the main description
                    ingredient = before_comma
            
            # Normalize unit to lowercase and to standard abbreviation
            unit = unit.lower().strip()
            if unit:
                # Convert common variations to standard form
                unit_map = {
                    "tablespoon": "tbsp", "tablespoons": "tbsp",
                    "teaspoon": "tsp", "teaspoons": "tsp",
                    "cup": "c", "cups": "c",
                    "gram": "g", "grams": "g",
                    "milliliter": "ml", "milliliters": "ml",
                    "liter": "l", "liters": "l",
                    "ounce": "oz", "ounces": "oz",
                    "pound": "lb", "pounds": "lb", "lbs": "lb",
                    "handful": "handful", "handfuls": "handful",
                }
                unit = unit_map.get(unit, unit)
            
            # If no ingredient found, use the original line with no amount/unit
            if not ingredient:
                ingredient = line
                amount = ""
                unit = ""
        
        return amount.strip(), unit.strip(), ingredient
    
    def paste_ingredients(self):
        """Paste ingredients from clipboard and parse them into the table"""
        clipboard = QApplication.clipboard()
        clipboard_text = clipboard.text()
        
        if not clipboard_text.strip():
            QMessageBox.warning(self, "Empty Clipboard", "Nothing to paste from clipboard.")
            return
        
        # Split by newlines
        lines = clipboard_text.split('\n')
        
        # Filter out empty lines and remove bullet points/list markers
        cleaned_lines = []
        for line in lines:
            line = line.strip()
            if line:
                # Remove common bullet points and list markers
                # Handles: •, -, *, ◦, ○, ■, □, etc.
                line = re.sub(r'^[\s•\-*◦○■□►▪]+\s*', '', line)
                # Also handle numbered lists like "1. ", "1) ", etc.
                line = re.sub(r'^\d+[\.\)]\s*', '', line)
                if line:  # Only add if something remains after removing bullets
                    cleaned_lines.append(line)
        
        lines = cleaned_lines
        
        if not lines:
            QMessageBox.warning(self, "No Data", "No ingredient data found in clipboard.")
            return
        
        # Parse each line and add to table
        added_count = 0
        for line in lines:
            amount, unit, ingredient = self.parse_ingredient_line(line)

            # If there's an amount but no unit, use dash as unit
            if amount and not unit:
                unit = "-"

            # Only add if we have an ingredient name
            if ingredient:
                # Insert before the last empty row
                row_count = self.ingredients_table.rowCount()
                insert_at = max(0, row_count - 1)
                
                self.ingredients_table.insertRow(insert_at)
                
                # Add checkbox
                checkbox = QCheckBox()
                checkbox.setStyleSheet("margin-left: 10px;")
                checkbox.stateChanged.connect(self.save_current_recipe)
                self.ingredients_table.setCellWidget(insert_at, 0, checkbox)

                # Add amount (centered)
                amount_item = QTableWidgetItem(amount)
                amount_item.setTextAlignment(Qt.AlignCenter)
                self.ingredients_table.setItem(insert_at, 1, amount_item)

                # Add unit dropdown (centered)
                unit_combo = self.create_centered_unit_combo()
                unit_combo.setCurrentText(unit)
                self.ingredients_table.setCellWidget(insert_at, 2, unit_combo)

                # Add ingredient (centered)
                ing_item = QTableWidgetItem(ingredient)
                ing_item.setTextAlignment(Qt.AlignCenter)
                self.ingredients_table.setItem(insert_at, 3, ing_item)
                
                added_count += 1

        # Remove the empty row at the bottom if ingredients were added
        if added_count > 0:
            last_row = self.ingredients_table.rowCount() - 1
            if last_row >= 0:
                # Check if last row is empty
                is_empty = True
                for col in [1, 3]:  # Check amount and ingredient columns
                    item = self.ingredients_table.item(last_row, col)
                    if item and item.text().strip():
                        is_empty = False
                        break
                if is_empty:
                    self.ingredients_table.removeRow(last_row)

        # Resize table after pasting ingredients
        self.resize_ingredients_table()

        self.save_current_recipe()

        QMessageBox.information(
            self,
            "Ingredients Pasted",
            f"Successfully added {added_count} ingredient(s) from clipboard."
        )

    def add_ingredient(self):
        """Add a new ingredient row before the empty row"""
        row_count = self.ingredients_table.rowCount()

        # Insert new row before the last empty row
        if row_count > 0:
            insert_at = row_count - 1
        else:
            insert_at = 0

        self.ingredients_table.insertRow(insert_at)

        # Add checkbox to new row
        checkbox = QCheckBox()
        checkbox.setStyleSheet("margin-left: 10px;")
        checkbox.stateChanged.connect(self.save_current_recipe)
        self.ingredients_table.setCellWidget(insert_at, 0, checkbox)

        # Add amount item (empty, centered)
        amount_item = QTableWidgetItem("")
        amount_item.setTextAlignment(Qt.AlignCenter)
        self.ingredients_table.setItem(insert_at, 1, amount_item)

        # Add unit dropdown (centered)
        unit_combo = self.create_centered_unit_combo()
        self.ingredients_table.setCellWidget(insert_at, 2, unit_combo)

        # Add ingredient item (empty, centered)
        ing_item = QTableWidgetItem("")
        ing_item.setTextAlignment(Qt.AlignCenter)
        self.ingredients_table.setItem(insert_at, 3, ing_item)

        # Resize table after adding row
        self.resize_ingredients_table()

        # Set focus to the ingredient field for quick input
        self.ingredients_table.setCurrentCell(insert_at, 3)
        self.ingredients_table.editItem(self.ingredients_table.item(insert_at, 3))

        self.save_current_recipe()
    
    def remove_selected_ingredients(self):
        """Remove all selected ingredient rows"""
        selected_rows = set()
        for item in self.ingredients_table.selectedItems():
            selected_rows.add(item.row())

        # Also check for selected rows via selection model (for rows with widgets)
        for index in self.ingredients_table.selectionModel().selectedRows():
            selected_rows.add(index.row())

        if not selected_rows:
            QMessageBox.warning(self, "No Selection", "Please select ingredient row(s) to remove.")
            return

        # Sort rows in descending order to remove from bottom to top
        # This prevents row index shifting issues
        sorted_rows = sorted(selected_rows, reverse=True)

        # Don't allow removing all rows
        if len(sorted_rows) >= self.ingredients_table.rowCount():
            QMessageBox.warning(self, "Cannot Remove", "You must have at least one ingredient row.")
            return

        for row in sorted_rows:
            self.ingredients_table.removeRow(row)

        # Resize table after removing rows
        self.resize_ingredients_table()

        self.save_current_recipe()
    
    def move_ingredient_up(self):
        """Move the selected ingredient row up"""
        current_row = self.ingredients_table.currentRow()
        
        if current_row <= 0:
            QMessageBox.warning(self, "Cannot Move", "Please select an ingredient row to move (not the first row).")
            return
        
        # Get data from current row
        current_checkbox = self.ingredients_table.cellWidget(current_row, 0)
        current_amount = self.ingredients_table.item(current_row, 1)
        current_unit = self.ingredients_table.cellWidget(current_row, 2)
        current_ingredient = self.ingredients_table.item(current_row, 3)
        
        current_shop = current_checkbox.isChecked() if isinstance(current_checkbox, QCheckBox) else False
        current_amount_text = current_amount.text() if current_amount else ""
        current_unit_text = current_unit.currentText() if isinstance(current_unit, QComboBox) else ""
        current_ing_text = current_ingredient.text() if current_ingredient else ""
        
        # Get data from row above
        above_checkbox = self.ingredients_table.cellWidget(current_row - 1, 0)
        above_amount = self.ingredients_table.item(current_row - 1, 1)
        above_unit = self.ingredients_table.cellWidget(current_row - 1, 2)
        above_ingredient = self.ingredients_table.item(current_row - 1, 3)
        
        above_shop = above_checkbox.isChecked() if isinstance(above_checkbox, QCheckBox) else False
        above_amount_text = above_amount.text() if above_amount else ""
        above_unit_text = above_unit.currentText() if isinstance(above_unit, QComboBox) else ""
        above_ing_text = above_ingredient.text() if above_ingredient else ""
        
        # Swap the data
        above_checkbox.setChecked(current_shop)
        above_amount.setText(current_amount_text)
        above_unit.setCurrentText(current_unit_text)
        above_ingredient.setText(current_ing_text)
        
        current_checkbox.setChecked(above_shop)
        current_amount.setText(above_amount_text)
        current_unit.setCurrentText(above_unit_text)
        current_ingredient.setText(above_ing_text)
        
        # Move selection up
        self.ingredients_table.setCurrentCell(current_row - 1, 3)
        self.save_current_recipe()
    
    def move_ingredient_down(self):
        """Move the selected ingredient row down"""
        current_row = self.ingredients_table.currentRow()
        
        # Don't allow moving the last empty row
        is_last_row = current_row == self.ingredients_table.rowCount() - 1
        if current_row < 0 or is_last_row:
            QMessageBox.warning(self, "Cannot Move", "Please select an ingredient row to move (not the last row).")
            return
        
        # Get data from current row
        current_checkbox = self.ingredients_table.cellWidget(current_row, 0)
        current_amount = self.ingredients_table.item(current_row, 1)
        current_unit = self.ingredients_table.cellWidget(current_row, 2)
        current_ingredient = self.ingredients_table.item(current_row, 3)
        
        current_shop = current_checkbox.isChecked() if isinstance(current_checkbox, QCheckBox) else False
        current_amount_text = current_amount.text() if current_amount else ""
        current_unit_text = current_unit.currentText() if isinstance(current_unit, QComboBox) else ""
        current_ing_text = current_ingredient.text() if current_ingredient else ""
        
        # Get data from row below
        below_checkbox = self.ingredients_table.cellWidget(current_row + 1, 0)
        below_amount = self.ingredients_table.item(current_row + 1, 1)
        below_unit = self.ingredients_table.cellWidget(current_row + 1, 2)
        below_ingredient = self.ingredients_table.item(current_row + 1, 3)
        
        below_shop = below_checkbox.isChecked() if isinstance(below_checkbox, QCheckBox) else False
        below_amount_text = below_amount.text() if below_amount else ""
        below_unit_text = below_unit.currentText() if isinstance(below_unit, QComboBox) else ""
        below_ing_text = below_ingredient.text() if below_ingredient else ""
        
        # Swap the data
        below_checkbox.setChecked(current_shop)
        below_amount.setText(current_amount_text)
        below_unit.setCurrentText(current_unit_text)
        below_ingredient.setText(current_ing_text)
        
        current_checkbox.setChecked(below_shop)
        current_amount.setText(below_amount_text)
        current_unit.setCurrentText(below_unit_text)
        current_ingredient.setText(below_ing_text)
        
        # Move selection down
        self.ingredients_table.setCurrentCell(current_row + 1, 3)
        self.save_current_recipe()

    def method_bold(self):
        """Apply bold formatting to selected text in method"""
        fmt = QTextCharFormat()
        fmt.setFontWeight(700)
        self.method.mergeCurrentCharFormat(fmt)

    def method_italic(self):
        """Apply italic formatting to selected text in method"""
        fmt = QTextCharFormat()
        fmt.setFontItalic(True)
        self.method.mergeCurrentCharFormat(fmt)

    def method_underline(self):
        """Apply underline formatting to selected text in method"""
        fmt = QTextCharFormat()
        fmt.setFontUnderline(True)
        self.method.mergeCurrentCharFormat(fmt)

    def method_bullet(self):
        """Add a bullet point to the method"""
        cursor = self.method.textCursor()
        cursor.insertText("• ")

    def method_numbered_bullet(self):
        """Add a numbered bullet point to the method"""
        # Get the current text and find the highest number used
        text = self.method.toPlainText()

        # Find all numbered bullets (patterns like "1. ", "2. ", etc.)
        numbers = re.findall(r'^(\d+)\.\s', text, re.MULTILINE)

        # Determine the next number
        if numbers:
            next_num = max(int(n) for n in numbers) + 1
        else:
            next_num = 1

        # Insert the numbered bullet
        cursor = self.method.textCursor()
        cursor.insertText(f"{next_num}. ")

    def on_link_changed(self):
        """Handle link text changes to make it clickable"""
        if self.link.text().strip():
            self.link.setCursor(Qt.PointingHandCursor)
        else:
            self.link.setCursor(Qt.IBeamCursor)

    def copy_ingredients(self):
        """Copy checked ingredients to clipboard"""
        clipboard = QApplication.clipboard()
        ingredients_text = ""
        
        for row in range(self.ingredients_table.rowCount()):
            # Check if the item is marked for shopping
            shop_widget = self.ingredients_table.cellWidget(row, 0)
            if isinstance(shop_widget, QCheckBox) and shop_widget.isChecked():
                amount_item = self.ingredients_table.item(row, 1)
                unit_widget = self.ingredients_table.cellWidget(row, 2)
                ingredient_item = self.ingredients_table.item(row, 3)
                
                unit_text = ""
                if isinstance(unit_widget, QComboBox):
                    unit_text = unit_widget.currentText()
                
                if ingredient_item and ingredient_item.text().strip():
                    amount_text = amount_item.text() if amount_item else ""
                    ing_text = ingredient_item.text()
                    
                    if amount_text and unit_text:
                        ingredients_text += f"{amount_text} {unit_text} {ing_text}\n"
                    elif amount_text:
                        ingredients_text += f"{amount_text} {ing_text}\n"
                    else:
                        ingredients_text += f"{ing_text}\n"
        
        if ingredients_text:
            clipboard.setText(ingredients_text)
            QMessageBox.information(self, "Copied", "Checked ingredients copied to clipboard!")
        else:
            QMessageBox.information(self, "No Items", "Please check some ingredients first.")

    def closeEvent(self, event):
        """Save recipes before closing"""
        # Flush any pending saves
        if self._save_timer and self._save_timer.isActive():
            self._save_timer.stop()
            self._do_save()
        else:
            self.save_recipes()
        event.accept()


def main():
    app = QApplication(sys.argv)
    window = RecipeApp()
    window.show()
    sys.exit(app.exec_())


if __name__ == "__main__":
    main()
