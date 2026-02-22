"""
Dialog classes for Chemistry Experimentals Journal.
"""

import json
import os
import sys
import shutil
import subprocess
from pathlib import Path

from PySide6.QtCore import Qt, QStringListModel, QTimer
from PySide6.QtGui import QColor, QPixmap
from PySide6.QtWidgets import (
    QDialog,
    QVBoxLayout,
    QHBoxLayout,
    QPushButton,
    QLabel,
    QLineEdit,
    QMessageBox,
    QListWidget,
    QListWidgetItem,
    QStyledItemDelegate,
    QCompleter,
    QTextEdit,
    QFileDialog,
    QInputDialog,
    QComboBox,
    QSpinBox,
    QColorDialog,
    QMenu,
    QFormLayout,
    QDialogButtonBox,
    QDoubleSpinBox,
    QCheckBox,
    QGroupBox,
)

from utils import DATA_DIRNAME, VECTOR_MAPS_DIRNAME
from widgets import TLCPlateWidget


class AddTextDialog(QDialog):
    """Generic text input dialog."""

    def __init__(self, title: str, label: str, placeholder: str = "", optional=False):
        super().__init__()
        self.setWindowTitle(title)
        self.value = None
        self.optional = optional

        layout = QVBoxLayout(self)
        layout.addWidget(QLabel(label))
        self.input = QLineEdit()
        self.input.setPlaceholderText(placeholder)
        layout.addWidget(self.input)

        btn_row = QHBoxLayout()
        ok = QPushButton("OK")
        cancel = QPushButton("Cancel")
        ok.clicked.connect(self._ok)
        cancel.clicked.connect(self.reject)
        btn_row.addStretch(1)
        btn_row.addWidget(ok)
        btn_row.addWidget(cancel)
        layout.addLayout(btn_row)

    def _ok(self):
        text = self.input.text().strip()
        if not text and not self.optional:
            QMessageBox.warning(self, "Missing", "Please enter a value.")
            return
        self.value = text
        self.accept()


class CompoundDelegate(QStyledItemDelegate):
    """Custom table delegate for reagent name auto-complete."""

    def __init__(self, main_window):
        super().__init__(main_window)
        self.main_window = main_window

    def paint(self, painter, option, index):
        super().paint(painter, option, index)
        text = index.data(Qt.DisplayRole)
        if not text or not str(text).strip():
            painter.save()
            painter.setPen(QColor(180, 180, 180))
            font = painter.font()
            font.setItalic(True)
            painter.setFont(font)
            rect = option.rect.adjusted(4, 0, -4, 0)
            painter.drawText(
                rect,
                Qt.AlignVCenter | Qt.AlignHCenter,
                "Type ! + Enter for Manual Entry",
            )
            painter.restore()

    def createEditor(self, parent, option, index):
        editor = QLineEdit(parent)
        editor.setPlaceholderText("Type ! + Enter for Manual Entry")
        names = self.main_window.get_reagent_completion_list()
        model = QStringListModel(names)
        comp = QCompleter(model, editor)
        comp.setCaseSensitivity(Qt.CaseInsensitive)
        comp.setFilterMode(Qt.MatchContains)
        comp.setCompletionMode(QCompleter.PopupCompletion)
        comp.setMaxVisibleItems(10)
        editor.setCompleter(comp)

        def show_completer(text):
            comp.setCompletionPrefix(text)
            rect = editor.rect()
            comp.complete(rect)

        editor.textChanged.connect(show_completer)

        # Store reference to prevent garbage collection
        editor._completer = comp
        editor._model = model

        return editor

    def setEditorData(self, editor, index):
        """Load current value into editor and show completer."""
        super().setEditorData(editor, index)
        QTimer.singleShot(50, lambda: self._show_popup(editor))

    def _show_popup(self, editor):
        """Show the completer popup."""
        try:
            comp = editor.completer()
            if comp and comp.model().rowCount() > 0:
                comp.setCompletionPrefix(editor.text())
                rect = editor.rect()
                comp.complete(rect)
        except RuntimeError:
            pass


class VectorMapsDialog(QDialog):
    """Dialog for managing vector maps (plasmid maps)."""

    def __init__(self, db, paths, parent=None, select_mode=False, initial_search=""):
        super().__init__(parent)
        self.db = db
        self.paths = paths
        self.select_mode = select_mode
        self.selected_vector_id = None

        self.setWindowTitle("Vector Maps Manager")
        self.resize(900, 600)

        layout = QVBoxLayout(self)

        # Search bar
        search_row = QHBoxLayout()
        search_row.addWidget(QLabel("Search:"))
        self.search_edit = QLineEdit()
        self.search_edit.setPlaceholderText("Filter by name...")
        self.search_edit.textChanged.connect(self._reload_list)
        search_row.addWidget(self.search_edit, 1)
        layout.addLayout(search_row)

        # Main content: list on left, preview on right
        content = QHBoxLayout()

        # Left: list of vectors
        left_panel = QVBoxLayout()
        self.vector_list = QListWidget()
        self.vector_list.currentItemChanged.connect(self._on_selection_changed)
        self.vector_list.itemDoubleClicked.connect(self._on_double_click)
        left_panel.addWidget(self.vector_list, 1)

        # Buttons
        btn_row = QHBoxLayout()
        self.add_btn = QPushButton("Add Vector Map")
        self.add_btn.clicked.connect(self._add_vector_map)
        self.delete_btn = QPushButton("Delete")
        self.delete_btn.clicked.connect(self._delete_vector_map)
        self.set_image_btn = QPushButton("Set Image")
        self.set_image_btn.clicked.connect(self._set_image)
        btn_row.addWidget(self.add_btn)
        btn_row.addWidget(self.set_image_btn)
        btn_row.addWidget(self.delete_btn)
        btn_row.addStretch(1)
        left_panel.addLayout(btn_row)

        content.addLayout(left_panel, 1)

        # Right: image preview
        right_panel = QVBoxLayout()
        self.preview_label = QLabel("Select a vector map to view its image")
        self.preview_label.setAlignment(Qt.AlignCenter)
        self.preview_label.setMinimumSize(400, 400)
        self.preview_label.setStyleSheet("border: 1px solid #ccc; background-color: #f9f9f9;")
        right_panel.addWidget(self.preview_label, 1)

        # Description
        right_panel.addWidget(QLabel("Description:"))
        self.desc_edit = QTextEdit()
        self.desc_edit.setMaximumHeight(80)
        self.desc_edit.textChanged.connect(self._save_description)
        right_panel.addWidget(self.desc_edit)

        content.addLayout(right_panel, 2)
        layout.addLayout(content, 1)

        # Dialog buttons
        if select_mode:
            btn_box = QHBoxLayout()
            btn_box.addStretch(1)
            self.select_btn = QPushButton("Select")
            self.select_btn.clicked.connect(self._select_and_close)
            self.cancel_btn = QPushButton("Cancel")
            self.cancel_btn.clicked.connect(self.reject)
            btn_box.addWidget(self.select_btn)
            btn_box.addWidget(self.cancel_btn)
            layout.addLayout(btn_box)

        self._reload_list()

        if initial_search:
            self.search_edit.setText(initial_search)

    def _reload_list(self):
        search = self.search_edit.text().strip()
        self.vector_list.clear()
        rows = self.db.list_vector_maps(search)
        for r in rows:
            item = QListWidgetItem(r["name"])
            item.setData(Qt.UserRole, r["id"])
            self.vector_list.addItem(item)

    def _on_selection_changed(self):
        item = self.vector_list.currentItem()
        if not item:
            self.preview_label.setText("Select a vector map to view its image")
            self.preview_label.setPixmap(QPixmap())
            self.desc_edit.blockSignals(True)
            self.desc_edit.clear()
            self.desc_edit.blockSignals(False)
            return

        vec_id = item.data(Qt.UserRole)
        vec = self.db.get_vector_map(vec_id)
        if not vec:
            return

        self.desc_edit.blockSignals(True)
        self.desc_edit.setPlainText(vec["description"] or "")
        self.desc_edit.blockSignals(False)

        img_path = vec["image_path"] or ""
        if img_path:
            abs_path = self.paths.app_dir / img_path
            if abs_path.exists():
                pm = QPixmap(str(abs_path))
                if not pm.isNull():
                    scaled = pm.scaled(
                        self.preview_label.width() - 10,
                        self.preview_label.height() - 10,
                        Qt.KeepAspectRatio,
                        Qt.SmoothTransformation
                    )
                    self.preview_label.setPixmap(scaled)
                    return

        self.preview_label.setText("No image set\n\nClick 'Set Image' to add one")
        self.preview_label.setPixmap(QPixmap())

    def _on_double_click(self, item):
        if self.select_mode:
            self._select_and_close()
        else:
            vec_id = item.data(Qt.UserRole)
            vec = self.db.get_vector_map(vec_id)
            if vec and vec["image_path"]:
                abs_path = self.paths.app_dir / vec["image_path"]
                if abs_path.exists():
                    self._open_full_image(str(abs_path), vec["name"])

    def _open_full_image(self, path, title):
        """Open image in system viewer or a simple dialog."""
        try:
            if sys.platform == "win32":
                os.startfile(path)
            elif sys.platform == "darwin":
                subprocess.run(["open", path])
            else:
                subprocess.run(["xdg-open", path])
        except Exception:
            dlg = QDialog(self)
            dlg.setWindowTitle(title)
            dlg.resize(800, 600)
            layout = QVBoxLayout(dlg)
            label = QLabel()
            pm = QPixmap(path)
            label.setPixmap(pm.scaled(780, 580, Qt.KeepAspectRatio, Qt.SmoothTransformation))
            label.setAlignment(Qt.AlignCenter)
            layout.addWidget(label)
            dlg.exec()

    def _add_vector_map(self):
        name, ok = QInputDialog.getText(self, "Add Vector Map", "Enter vector name:")
        if not ok or not name.strip():
            return
        name = name.strip()

        existing = self.db.get_vector_map_by_name(name)
        if existing:
            QMessageBox.warning(self, "Duplicate", f"A vector map named '{name}' already exists.")
            return

        vec_id = self.db.create_vector_map(name)
        self._reload_list()

        for i in range(self.vector_list.count()):
            item = self.vector_list.item(i)
            if item.data(Qt.UserRole) == vec_id:
                self.vector_list.setCurrentItem(item)
                break

        if QMessageBox.question(
            self, "Set Image", "Would you like to set an image for this vector map now?"
        ) == QMessageBox.Yes:
            self._set_image()

    def _delete_vector_map(self):
        item = self.vector_list.currentItem()
        if not item:
            QMessageBox.information(self, "No selection", "Select a vector map first.")
            return

        vec_id = item.data(Qt.UserRole)
        vec = self.db.get_vector_map(vec_id)
        if not vec:
            return

        if QMessageBox.question(
            self, "Delete Vector Map",
            f"Delete vector map '{vec['name']}'?\n\nThis cannot be undone."
        ) != QMessageBox.Yes:
            return

        if vec["image_path"]:
            try:
                abs_path = self.paths.app_dir / vec["image_path"]
                if abs_path.exists():
                    abs_path.unlink()
            except Exception:
                pass

        self.db.delete_vector_map(vec_id)
        self._reload_list()

    def _set_image(self):
        item = self.vector_list.currentItem()
        if not item:
            QMessageBox.information(self, "No selection", "Select a vector map first.")
            return

        vec_id = item.data(Qt.UserRole)
        vec = self.db.get_vector_map(vec_id)
        if not vec:
            return

        path, _ = QFileDialog.getOpenFileName(
            self, "Select Vector Map Image", "",
            "Images (*.png *.jpg *.jpeg *.gif *.bmp *.tiff);;All Files (*.*)"
        )
        if not path:
            return

        dst_dir = self.paths.app_dir / DATA_DIRNAME / VECTOR_MAPS_DIRNAME
        dst_dir.mkdir(parents=True, exist_ok=True)

        src = Path(path)
        safe_name = f"{vec_id}_{src.name}".replace(" ", "_")
        dst = dst_dir / safe_name

        try:
            shutil.copy2(src, dst)
        except Exception as e:
            QMessageBox.warning(self, "Copy failed", f"Could not copy image: {e}")
            return

        rel_path = dst.relative_to(self.paths.app_dir)
        self.db.update_vector_map(vec_id, image_path=str(rel_path))
        self._on_selection_changed()

        reply = QMessageBox.question(
            self,
            "Delete Original?",
            f"Image copied successfully.\n\nWould you like to delete the original file?\n\n{src}",
            QMessageBox.Yes | QMessageBox.No
        )
        if reply == QMessageBox.Yes:
            try:
                src.unlink()
            except Exception as e:
                QMessageBox.warning(self, "Delete failed", f"Could not delete original file: {e}")

    def _save_description(self):
        item = self.vector_list.currentItem()
        if not item:
            return
        vec_id = item.data(Qt.UserRole)
        desc = self.desc_edit.toPlainText()
        self.db.update_vector_map(vec_id, description=desc)

    def _select_and_close(self):
        item = self.vector_list.currentItem()
        if item:
            self.selected_vector_id = item.data(Qt.UserRole)
            self.accept()
        else:
            QMessageBox.information(self, "No selection", "Select a vector map first.")


class CellLineLibraryDialog(QDialog):
    """Simple dialog for managing a library of cell line names."""

    def __init__(self, db, parent=None):
        super().__init__(parent)
        self.db = db
        self.setWindowTitle("Cell Line Library")
        self.resize(350, 400)

        layout = QVBoxLayout(self)

        # Search bar
        search_row = QHBoxLayout()
        search_row.addWidget(QLabel("Search:"))
        self.search_edit = QLineEdit()
        self.search_edit.setPlaceholderText("Filter by name...")
        self.search_edit.textChanged.connect(self._reload_list)
        search_row.addWidget(self.search_edit, 1)
        layout.addLayout(search_row)

        self.cell_line_list = QListWidget()
        layout.addWidget(self.cell_line_list, 1)

        btn_row = QHBoxLayout()
        add_btn = QPushButton("Add")
        add_btn.clicked.connect(self._add_cell_line)
        delete_btn = QPushButton("Delete")
        delete_btn.clicked.connect(self._delete_cell_line)
        btn_row.addWidget(add_btn)
        btn_row.addWidget(delete_btn)
        btn_row.addStretch(1)
        layout.addLayout(btn_row)

        close_btn = QPushButton("Close")
        close_btn.clicked.connect(self.accept)
        bottom = QHBoxLayout()
        bottom.addStretch(1)
        bottom.addWidget(close_btn)
        layout.addLayout(bottom)

        self._reload_list()

    def _reload_list(self):
        self.cell_line_list.clear()
        rows = self.db.list_cell_lines(self.search_edit.text())
        for r in rows:
            it = QListWidgetItem(r["name"])
            it.setData(Qt.UserRole, int(r["id"]))
            self.cell_line_list.addItem(it)

    def _add_cell_line(self):
        name, ok = QInputDialog.getText(self, "Add Cell Line", "Cell line name:")
        if not ok or not name.strip():
            return
        try:
            self.db.create_cell_line(name.strip())
        except Exception:
            QMessageBox.warning(self, "Duplicate", "A cell line with that name already exists.")
            return
        self._reload_list()

    def _delete_cell_line(self):
        item = self.cell_line_list.currentItem()
        if item is None:
            return
        name = item.text()
        if QMessageBox.question(self, "Delete", f"Delete '{name}'?") != QMessageBox.Yes:
            return
        cell_line_id = int(item.data(Qt.UserRole))
        self.db.delete_cell_line(cell_line_id)
        self._reload_list()


class EnzymeInfoDialog(QDialog):
    """Dialog for viewing/editing enzyme sequence data and notes."""

    def __init__(self, db, profile_id, enzyme_name, notes_text="", parent=None):
        super().__init__(parent)
        self.db = db
        self.profile_id = profile_id
        self.setWindowTitle(f"Enzyme Info — {enzyme_name}")
        self.resize(600, 500)

        layout = QVBoxLayout(self)

        info_label = QLabel("Paste enzyme sequence data, notes, URLs, or other information below:")
        layout.addWidget(info_label)

        self.text_edit = QTextEdit()
        self.text_edit.setAcceptRichText(False)
        self.text_edit.setStyleSheet("QTextEdit { font-family: Consolas, 'Courier New', monospace; }")
        self.text_edit.setPlainText(notes_text)
        layout.addWidget(self.text_edit, 1)

        bottom = QHBoxLayout()
        bottom.addStretch(1)
        save_btn = QPushButton("Save")
        save_btn.clicked.connect(self._save)
        close_btn = QPushButton("Close")
        close_btn.clicked.connect(self.reject)
        bottom.addWidget(save_btn)
        bottom.addWidget(close_btn)
        layout.addLayout(bottom)

    def _save(self):
        self.db.update_enzyme_profile(
            self.profile_id,
            notes=self.text_edit.toPlainText(),
        )
        self.accept()


class EnzymeProfilesDialog(QDialog):
    """Dialog for managing enzyme profiles used for biology experiment autofill."""

    ANTIBIOTIC_PRESETS = ["Ampicillin", "Kanamycin", "Chloramphenicol", "Tetracycline"]
    EXPRESSION_MEDIA_PRESETS = [
        "Lysogeny Broth (LB)",
        "Terrific Broth (TB)",
        "Yeast Extract-Tryptone",
        "Defined/Minimal Media (M9)",
    ]
    INDUCTION_PRESETS = ["IPTG", "Auto-induction"]

    def __init__(self, db, parent=None):
        super().__init__(parent)
        self.db = db
        self.current_profile_id = None
        self._save_guard = False

        self.setWindowTitle("Enzyme Profiles Manager")
        self.resize(750, 500)

        layout = QVBoxLayout(self)

        # Search bar
        search_row = QHBoxLayout()
        search_row.addWidget(QLabel("Search:"))
        self.search_edit = QLineEdit()
        self.search_edit.setPlaceholderText("Filter by name...")
        self.search_edit.textChanged.connect(self._reload_list)
        search_row.addWidget(self.search_edit, 1)
        layout.addLayout(search_row)

        # Two-panel layout
        content = QHBoxLayout()

        # Left panel: list + buttons
        left = QVBoxLayout()
        self.profile_list = QListWidget()
        self.profile_list.currentItemChanged.connect(self._on_selection_changed)
        left.addWidget(self.profile_list, 1)

        btn_row = QHBoxLayout()
        self.add_btn = QPushButton("Add")
        self.add_btn.clicked.connect(self._add_profile)
        self.delete_btn = QPushButton("Delete")
        self.delete_btn.clicked.connect(self._delete_profile)
        btn_row.addWidget(self.add_btn)
        btn_row.addWidget(self.delete_btn)
        btn_row.addStretch(1)
        left.addLayout(btn_row)

        content.addLayout(left, 1)

        # Right panel: form
        right = QVBoxLayout()
        form = QFormLayout()

        self.name_edit = QLineEdit()
        form.addRow("Enzyme Name", self.name_edit)

        self.organism_edit = QLineEdit()
        form.addRow("Organism", self.organism_edit)

        # Vector: editable combo populated from vector_maps library + Manage button
        self.vector_combo = QComboBox()
        self.vector_combo.setEditable(True)
        self.vector_combo.setInsertPolicy(QComboBox.NoInsert)
        vector_row = QHBoxLayout()
        vector_row.addWidget(self.vector_combo, 1)
        self.vector_manage_btn = QPushButton("Manage")
        self.vector_manage_btn.setFixedWidth(60)
        self.vector_manage_btn.clicked.connect(self._manage_vectors)
        vector_row.addWidget(self.vector_manage_btn)
        form.addRow("Vector", vector_row)

        # Cell Line: editable combo populated from cell_lines library + Manage button
        self.cell_line_combo = QComboBox()
        self.cell_line_combo.setEditable(True)
        self.cell_line_combo.setInsertPolicy(QComboBox.NoInsert)
        cell_line_row = QHBoxLayout()
        cell_line_row.addWidget(self.cell_line_combo, 1)
        self.cell_line_manage_btn = QPushButton("Manage")
        self.cell_line_manage_btn.setFixedWidth(60)
        self.cell_line_manage_btn.clicked.connect(self._manage_cell_lines)
        cell_line_row.addWidget(self.cell_line_manage_btn)
        form.addRow("Cell Line", cell_line_row)

        self.antibiotic_combo = QComboBox()
        self.antibiotic_combo.setEditable(True)
        self.antibiotic_combo.addItems(self.ANTIBIOTIC_PRESETS)
        self.antibiotic_combo.setCurrentIndex(-1)
        form.addRow("Antibiotic Resistance", self.antibiotic_combo)

        self.expression_media_combo = QComboBox()
        self.expression_media_combo.setEditable(True)
        self.expression_media_combo.addItems(self.EXPRESSION_MEDIA_PRESETS)
        self.expression_media_combo.setCurrentIndex(-1)
        form.addRow("Expression Media", self.expression_media_combo)

        self.induction_combo = QComboBox()
        self.induction_combo.setEditable(True)
        self.induction_combo.addItems(self.INDUCTION_PRESETS)
        self.induction_combo.setCurrentIndex(-1)
        form.addRow("Induction", self.induction_combo)

        right.addLayout(form)
        right.addStretch(1)
        content.addLayout(right, 2)

        layout.addLayout(content)

        # Save + Close buttons
        bottom = QHBoxLayout()
        bottom.addStretch(1)
        save_btn = QPushButton("Save")
        save_btn.clicked.connect(self._save_fields)
        close_btn = QPushButton("Close")
        close_btn.clicked.connect(self.accept)
        bottom.addWidget(save_btn)
        bottom.addWidget(close_btn)
        layout.addLayout(bottom)

        self._set_editor_enabled(False)
        self._refresh_vector_combo()
        self._refresh_cell_line_combo()
        self._reload_list()

    def _refresh_vector_combo(self):
        current = self.vector_combo.currentText()
        self.vector_combo.blockSignals(True)
        self.vector_combo.clear()
        self.vector_combo.addItem("")
        try:
            for name in self.db.get_vector_map_names():
                self.vector_combo.addItem(name)
        except Exception:
            pass
        self.vector_combo.setCurrentText(current)
        self.vector_combo.blockSignals(False)

    def _refresh_cell_line_combo(self):
        current = self.cell_line_combo.currentText()
        self.cell_line_combo.blockSignals(True)
        self.cell_line_combo.clear()
        self.cell_line_combo.addItem("")
        try:
            for name in self.db.get_cell_line_names():
                self.cell_line_combo.addItem(name)
        except Exception:
            pass
        self.cell_line_combo.setCurrentText(current)
        self.cell_line_combo.blockSignals(False)

    def _manage_vectors(self):
        from dialogs import VectorMapsDialog
        parent_main = self.parent()
        paths = getattr(parent_main, "paths", None)
        if paths is None:
            return
        dlg = VectorMapsDialog(self.db, paths, self, select_mode=False)
        dlg.exec()
        self._refresh_vector_combo()

    def _manage_cell_lines(self):
        dlg = CellLineLibraryDialog(self.db, parent=self)
        dlg.exec()
        self._refresh_cell_line_combo()

    def _reload_list(self):
        self.profile_list.blockSignals(True)
        self.profile_list.clear()
        rows = self.db.list_enzyme_profiles(self.search_edit.text())
        for r in rows:
            it = QListWidgetItem(r["name"])
            it.setData(Qt.UserRole, int(r["id"]))
            self.profile_list.addItem(it)
        self.profile_list.blockSignals(False)
        # Re-select if possible
        if self.current_profile_id is not None:
            for i in range(self.profile_list.count()):
                it = self.profile_list.item(i)
                if int(it.data(Qt.UserRole)) == self.current_profile_id:
                    self.profile_list.setCurrentRow(i)
                    return
        if self.profile_list.count() > 0:
            self.profile_list.setCurrentRow(0)
        else:
            self.current_profile_id = None
            self._clear_editor()
            self._set_editor_enabled(False)

    def _on_selection_changed(self, current, previous):
        if not current:
            self.current_profile_id = None
            self._clear_editor()
            self._set_editor_enabled(False)
            return
        self.current_profile_id = int(current.data(Qt.UserRole))
        r = self.db.get_enzyme_profile(self.current_profile_id)
        if not r:
            return
        self._save_guard = True
        try:
            self.name_edit.setText(r["name"] or "")
            self.organism_edit.setText(r["organism"] or "")
            self._set_combo_text(self.vector_combo, r["vector"] or "")
            self._set_combo_text(self.cell_line_combo, r["cell_line"] or "")
            self._set_combo_text(self.antibiotic_combo, r["antibiotic"] or "")
            self._set_combo_text(self.expression_media_combo, r["expression_media"] or "")
            self._set_combo_text(self.induction_combo, r["induction"] or "")
        finally:
            self._save_guard = False
        self._set_editor_enabled(True)

    def _set_combo_text(self, combo, text):
        """Set combo box to matching item, or set as custom text."""
        idx = combo.findText(text, Qt.MatchFixedString)
        if idx >= 0:
            combo.setCurrentIndex(idx)
        else:
            combo.setCurrentText(text)

    def _add_profile(self):
        name, ok = QInputDialog.getText(self, "Add Enzyme Profile", "Enzyme name:")
        if not ok or not name.strip():
            return
        try:
            new_id = self.db.create_enzyme_profile(name.strip())
        except Exception:
            QMessageBox.warning(self, "Duplicate", "An enzyme profile with that name already exists.")
            return
        self.current_profile_id = new_id
        self._reload_list()

    def _delete_profile(self):
        if self.current_profile_id is None:
            return
        name = self.name_edit.text().strip() or "this profile"
        if QMessageBox.question(self, "Delete", f"Delete '{name}'?") != QMessageBox.Yes:
            return
        self.db.delete_enzyme_profile(self.current_profile_id)
        self.current_profile_id = None
        self._reload_list()

    def _save_fields(self):
        if self._save_guard or self.current_profile_id is None:
            return
        name = self.name_edit.text().strip()
        if not name:
            QMessageBox.warning(self, "Missing name", "Enzyme name cannot be empty.")
            return
        try:
            self.db.update_enzyme_profile(
                self.current_profile_id,
                name=name,
                organism=self.organism_edit.text().strip(),
                vector=self.vector_combo.currentText().strip(),
                cell_line=self.cell_line_combo.currentText().strip(),
                antibiotic=self.antibiotic_combo.currentText().strip(),
                expression_media=self.expression_media_combo.currentText().strip(),
                induction=self.induction_combo.currentText().strip(),
            )
        except Exception:
            QMessageBox.warning(self, "Duplicate", "An enzyme profile with that name already exists.")
            return
        # Update list item text if name changed
        item = self.profile_list.currentItem()
        if item and item.text() != name:
            self._reload_list()
        QMessageBox.information(self, "Saved", f"Profile '{name}' saved successfully.")

    def _clear_editor(self):
        self._save_guard = True
        try:
            self.name_edit.clear()
            self.organism_edit.clear()
            self.vector_combo.setCurrentText("")
            self.cell_line_combo.setCurrentText("")
            self.antibiotic_combo.setCurrentIndex(-1)
            self.expression_media_combo.setCurrentIndex(-1)
            self.induction_combo.setCurrentIndex(-1)
        finally:
            self._save_guard = False

    def _set_editor_enabled(self, enabled):
        for w in [
            self.name_edit,
            self.organism_edit,
            self.vector_combo,
            self.vector_manage_btn,
            self.cell_line_combo,
            self.cell_line_manage_btn,
            self.antibiotic_combo,
            self.expression_media_combo,
            self.induction_combo,
        ]:
            w.setEnabled(enabled)


class TLCDialog(QDialog):
    """Dialog for viewing and editing TLC plates for an experiment."""

    def __init__(self, db, experiment_id: int, parent=None):
        super().__init__(parent)
        self.db = db
        self.experiment_id = experiment_id
        self._spot_color = "#000000"

        self.setWindowTitle("TLC Plates")
        self.resize(400, 550)

        layout = QVBoxLayout(self)

        # Plate selection row
        plate_row = QHBoxLayout()
        plate_row.addWidget(QLabel("Plate:"))
        self.plate_combo = QComboBox()
        self.plate_combo.setMinimumWidth(150)
        self.plate_combo.currentIndexChanged.connect(self._on_plate_selected)
        plate_row.addWidget(self.plate_combo)
        self.add_plate_btn = QPushButton("+ Add")
        self.add_plate_btn.clicked.connect(self._add_plate)
        plate_row.addWidget(self.add_plate_btn)
        self.remove_plate_btn = QPushButton("- Remove")
        self.remove_plate_btn.clicked.connect(self._remove_plate)
        plate_row.addWidget(self.remove_plate_btn)
        self.rename_plate_btn = QPushButton("Rename")
        self.rename_plate_btn.clicked.connect(self._rename_plate)
        plate_row.addWidget(self.rename_plate_btn)
        plate_row.addStretch(1)
        layout.addLayout(plate_row)

        # Lane count and color selection
        controls_row = QHBoxLayout()
        controls_row.addWidget(QLabel("Lanes:"))
        self.lane_spin = QSpinBox()
        self.lane_spin.setRange(1, 20)
        self.lane_spin.setValue(3)
        self.lane_spin.valueChanged.connect(self._on_lane_count_changed)
        controls_row.addWidget(self.lane_spin)
        self.name_lanes_btn = QPushButton("Name Lanes")
        self.name_lanes_btn.clicked.connect(self._name_lanes)
        controls_row.addWidget(self.name_lanes_btn)
        controls_row.addSpacing(20)
        controls_row.addWidget(QLabel("Spot color:"))
        self.color_btn = QPushButton()
        self.color_btn.setFixedSize(30, 30)
        self.color_btn.setStyleSheet("background-color: #000000; border: 1px solid #666;")
        self.color_btn.clicked.connect(self._pick_color)
        controls_row.addWidget(self.color_btn)
        controls_row.addStretch(1)
        layout.addLayout(controls_row)

        # TLC plate widget
        self.tlc_widget = TLCPlateWidget()
        self.tlc_widget.setMinimumHeight(350)
        self.tlc_widget.spot_added.connect(self._on_spot_added)
        self.tlc_widget.spot_right_clicked.connect(self._on_spot_right_clicked)
        layout.addWidget(self.tlc_widget, 1)

        # Instructions
        hint = QLabel("Click and drag on the plate to add spots. Right-click spots to edit or delete.")
        hint.setStyleSheet("color: #666; font-style: italic;")
        layout.addWidget(hint)

        # Close button
        btn_row = QHBoxLayout()
        btn_row.addStretch(1)
        close_btn = QPushButton("Close")
        close_btn.clicked.connect(self.accept)
        btn_row.addWidget(close_btn)
        layout.addLayout(btn_row)

        self._load_plates()

    def _current_plate_id(self) -> int | None:
        idx = self.plate_combo.currentIndex()
        if idx < 0:
            return None
        return self.plate_combo.itemData(idx)

    def _load_plates(self):
        self.plate_combo.blockSignals(True)
        self.plate_combo.clear()
        plates = self.db.list_tlc_plates(self.experiment_id)
        for p in plates:
            self.plate_combo.addItem(p["name"], p["id"])
        self.plate_combo.blockSignals(False)

        if self.plate_combo.count() > 0:
            self.plate_combo.setCurrentIndex(0)
            self._on_plate_selected(0)
        else:
            self.tlc_widget.clear_spots()
            self.tlc_widget.set_lane_count(3)
            self.lane_spin.setValue(3)

    def _on_plate_selected(self, index: int):
        if index < 0:
            self.tlc_widget.clear_spots()
            self.tlc_widget.set_lane_names({})
            return

        plate_id = self.plate_combo.itemData(index)
        if plate_id is None:
            return

        plate = self.db.get_tlc_plate(plate_id)
        if plate is None:
            return

        lane_count = plate["lane_count"] or 3
        self.lane_spin.blockSignals(True)
        self.lane_spin.setValue(lane_count)
        self.lane_spin.blockSignals(False)
        self.tlc_widget.set_lane_count(lane_count)

        # Load lane names from JSON
        lane_names_json = plate["lane_names"] or "{}"
        try:
            lane_names_dict = json.loads(lane_names_json)
            # Convert string keys to int
            lane_names = {int(k): v for k, v in lane_names_dict.items()}
        except (json.JSONDecodeError, ValueError):
            lane_names = {}
        self.tlc_widget.set_lane_names(lane_names)

        self._refresh_spots(plate_id)

    def _refresh_spots(self, plate_id: int):
        spots = self.db.list_tlc_spots(plate_id)
        spot_list = []
        for s in spots:
            spot_list.append({
                "id": s["id"],
                "lane_number": s["lane_number"],
                "rf_value": s["rf_value"],
                "color": s["color"] or "#000000",
                "label": s["label"] or "",
            })
        self.tlc_widget.set_spots(spot_list)

    def _add_plate(self):
        count = self.plate_combo.count()
        name = f"Plate {count + 1}"
        plate_id = self.db.add_tlc_plate(self.experiment_id, name, lane_count=3)
        self._load_plates()
        # Select the new plate
        for i in range(self.plate_combo.count()):
            if self.plate_combo.itemData(i) == plate_id:
                self.plate_combo.setCurrentIndex(i)
                break

    def _remove_plate(self):
        plate_id = self._current_plate_id()
        if plate_id is None:
            QMessageBox.information(self, "No plate", "No TLC plate selected.")
            return

        name = self.plate_combo.currentText()
        if QMessageBox.question(
            self, "Delete TLC Plate",
            f"Delete plate '{name}' and all its spots?"
        ) != QMessageBox.Yes:
            return

        self.db.delete_tlc_plate(plate_id)
        self._load_plates()

    def _rename_plate(self):
        plate_id = self._current_plate_id()
        if plate_id is None:
            QMessageBox.information(self, "No plate", "No TLC plate selected.")
            return

        current_name = self.plate_combo.currentText()
        new_name, ok = QInputDialog.getText(
            self, "Rename TLC Plate", "New name:", text=current_name
        )
        if ok and new_name.strip():
            self.db.update_tlc_plate(plate_id, name=new_name.strip())
            self._load_plates()
            for i in range(self.plate_combo.count()):
                if self.plate_combo.itemData(i) == plate_id:
                    self.plate_combo.setCurrentIndex(i)
                    break

    def _on_lane_count_changed(self, count: int):
        plate_id = self._current_plate_id()
        if plate_id is None:
            return
        self.db.update_tlc_plate(plate_id, lane_count=count)
        self.tlc_widget.set_lane_count(count)

    def _pick_color(self):
        color = QColorDialog.getColor(QColor(self._spot_color), self, "Select Spot Color")
        if color.isValid():
            self._spot_color = color.name()
            self.color_btn.setStyleSheet(f"background-color: {color.name()}; border: 1px solid #666;")
            self.tlc_widget.set_preview_color(color.name())

    def _on_spot_added(self, lane: int, rf: float):
        plate_id = self._current_plate_id()
        if plate_id is None:
            # Auto-create a plate if none exists
            plate_id = self.db.add_tlc_plate(self.experiment_id, "Plate 1", lane_count=3)
            self._load_plates()

        self.db.add_tlc_spot(plate_id, lane, rf, self._spot_color, "")
        self._refresh_spots(plate_id)

    def _on_spot_right_clicked(self, spot_id: int, global_pos):
        menu = QMenu(self)
        edit_action = menu.addAction("Edit Spot...")
        delete_action = menu.addAction("Delete Spot")

        action = menu.exec(global_pos.toPoint())
        if action == edit_action:
            self._edit_spot(spot_id)
        elif action == delete_action:
            self._delete_spot(spot_id)

    def _edit_spot(self, spot_id: int):
        spot = self.db.get_tlc_spot(spot_id)
        if spot is None:
            return

        dialog = QDialog(self)
        dialog.setWindowTitle("Edit TLC Spot")
        layout = QFormLayout(dialog)

        lane_spin = QSpinBox()
        lane_spin.setRange(1, self.tlc_widget.get_lane_count())
        lane_spin.setValue(spot["lane_number"])
        layout.addRow("Lane:", lane_spin)

        rf_spin = QDoubleSpinBox()
        rf_spin.setRange(0.0, 1.0)
        rf_spin.setDecimals(2)
        rf_spin.setSingleStep(0.05)
        rf_spin.setValue(spot["rf_value"])
        layout.addRow("Rf:", rf_spin)

        color_btn = QPushButton()
        color_btn.setFixedSize(30, 30)
        current_color = spot["color"] or "#000000"
        color_btn.setStyleSheet(f"background-color: {current_color}; border: 1px solid #666;")
        edit_color = [current_color]

        def pick_color():
            c = QColorDialog.getColor(QColor(edit_color[0]), dialog, "Select Spot Color")
            if c.isValid():
                edit_color[0] = c.name()
                color_btn.setStyleSheet(f"background-color: {c.name()}; border: 1px solid #666;")

        color_btn.clicked.connect(pick_color)
        layout.addRow("Color:", color_btn)

        label_edit = QLineEdit(spot["label"] or "")
        layout.addRow("Label:", label_edit)

        buttons = QDialogButtonBox(QDialogButtonBox.Ok | QDialogButtonBox.Cancel)
        buttons.accepted.connect(dialog.accept)
        buttons.rejected.connect(dialog.reject)
        layout.addRow(buttons)

        if dialog.exec() == QDialog.Accepted:
            self.db.update_tlc_spot(
                spot_id,
                lane_number=lane_spin.value(),
                rf_value=rf_spin.value(),
                color=edit_color[0],
                label=label_edit.text().strip()
            )
            plate_id = self._current_plate_id()
            if plate_id:
                self._refresh_spots(plate_id)

    def _delete_spot(self, spot_id: int):
        self.db.delete_tlc_spot(spot_id)
        plate_id = self._current_plate_id()
        if plate_id:
            self._refresh_spots(plate_id)

    def _name_lanes(self):
        """Open a dialog to name the lanes on the current plate."""
        plate_id = self._current_plate_id()
        if plate_id is None:
            QMessageBox.information(self, "No plate", "No TLC plate selected.")
            return

        lane_count = self.tlc_widget.get_lane_count()
        current_names = self.tlc_widget.get_lane_names()

        dialog = QDialog(self)
        dialog.setWindowTitle("Name Lanes")
        layout = QVBoxLayout(dialog)

        layout.addWidget(QLabel("Enter names for each lane (leave blank for number):"))

        # Create input fields for each lane
        lane_edits = []
        form = QFormLayout()
        for i in range(1, lane_count + 1):
            edit = QLineEdit(current_names.get(i, ""))
            edit.setPlaceholderText(str(i))
            form.addRow(f"Lane {i}:", edit)
            lane_edits.append(edit)
        layout.addLayout(form)

        buttons = QDialogButtonBox(QDialogButtonBox.Ok | QDialogButtonBox.Cancel)
        buttons.accepted.connect(dialog.accept)
        buttons.rejected.connect(dialog.reject)
        layout.addWidget(buttons)

        if dialog.exec() == QDialog.Accepted:
            # Collect lane names
            new_names = {}
            for i, edit in enumerate(lane_edits, start=1):
                name = edit.text().strip()
                if name:
                    new_names[i] = name

            # Save to database as JSON (with string keys for JSON compatibility)
            lane_names_json = json.dumps({str(k): v for k, v in new_names.items()})
            self.db.update_tlc_plate(plate_id, lane_names=lane_names_json)

            # Update widget
            self.tlc_widget.set_lane_names(new_names)


class AutoBackupSettingsDialog(QDialog):
    """Dialog for configuring automatic journal backups."""

    def __init__(self, settings, parent=None):
        super().__init__(parent)
        self._settings = settings
        self.setWindowTitle("Auto-Backup Settings")
        self.setModal(True)
        self.setMinimumWidth(450)

        layout = QVBoxLayout(self)
        layout.setSpacing(12)

        # Enable checkbox
        self.enable_cb = QCheckBox("Enable automatic backups")
        self.enable_cb.setChecked(
            settings.value("backup/enabled", False, type=bool)
        )
        self.enable_cb.toggled.connect(self._update_enabled_state)
        layout.addWidget(self.enable_cb)

        # Settings group
        self.settings_group = QGroupBox("Backup Settings")
        form = QFormLayout(self.settings_group)

        # Frequency
        self.freq_combo = QComboBox()
        self.freq_combo.addItems(["Daily", "Weekly", "Monthly"])
        saved_freq = settings.value("backup/frequency", "daily")
        idx = {"daily": 0, "weekly": 1, "monthly": 2}.get(saved_freq, 0)
        self.freq_combo.setCurrentIndex(idx)
        form.addRow("Frequency:", self.freq_combo)

        # Destination
        dest_row = QHBoxLayout()
        self.dest_edit = QLineEdit()
        self.dest_edit.setPlaceholderText("Select backup folder...")
        self.dest_edit.setText(settings.value("backup/destination", ""))
        self.dest_edit.setReadOnly(True)
        dest_row.addWidget(self.dest_edit, 1)
        browse_btn = QPushButton("Browse...")
        browse_btn.clicked.connect(self._browse_destination)
        dest_row.addWidget(browse_btn)
        form.addRow("Destination:", dest_row)

        # Max copies
        self.max_spin = QSpinBox()
        self.max_spin.setRange(1, 50)
        self.max_spin.setValue(settings.value("backup/max_copies", 5, type=int))
        form.addRow("Keep last:", self.max_spin)

        # Last backup info
        last_time = settings.value("backup/last_time", "")
        self.last_label = QLabel(last_time if last_time else "Never")
        self.last_label.setStyleSheet("color: #888;")
        form.addRow("Last backup:", self.last_label)

        layout.addWidget(self.settings_group)

        # Buttons
        btn_box = QDialogButtonBox(
            QDialogButtonBox.Ok | QDialogButtonBox.Cancel
        )
        btn_box.accepted.connect(self._save_and_accept)
        btn_box.rejected.connect(self.reject)
        layout.addWidget(btn_box)

        self._update_enabled_state(self.enable_cb.isChecked())

    def _update_enabled_state(self, enabled):
        self.settings_group.setEnabled(enabled)

    def _browse_destination(self):
        folder = QFileDialog.getExistingDirectory(
            self, "Select Backup Folder", self.dest_edit.text()
        )
        if folder:
            self.dest_edit.setText(folder)

    def _save_and_accept(self):
        if self.enable_cb.isChecked() and not self.dest_edit.text().strip():
            QMessageBox.warning(
                self, "Missing Destination",
                "Please select a backup destination folder."
            )
            return
        s = self._settings
        s.setValue("backup/enabled", self.enable_cb.isChecked())
        freq_map = {0: "daily", 1: "weekly", 2: "monthly"}
        s.setValue("backup/frequency", freq_map[self.freq_combo.currentIndex()])
        s.setValue("backup/destination", self.dest_edit.text().strip())
        s.setValue("backup/max_copies", self.max_spin.value())
        self.accept()
