"""
Custom Qt widgets for Chemistry Experimentals Journal.
"""

from PySide6.QtCore import Qt, Signal, QPointF, QRectF, QPoint
from PySide6.QtGui import QPixmap, QPainter, QPen, QBrush, QColor, QFont, QPainterPath
from PySide6.QtWidgets import QLabel, QTableWidget, QLineEdit, QWidget, QListWidget, QListWidgetItem, QToolTip


class ClickableLabel(QLabel):
    """A QLabel that scales an underlying pixmap with aspect ratio and emits a click signal."""
    clicked = Signal()

    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self._base_pixmap = None

    def setBasePixmap(self, pm: QPixmap | None):
        self._base_pixmap = pm
        if pm is not None:
            self._update_scaled_pixmap()
        else:
            # Explicitly clear the pixmap when setBasePixmap(None) is called
            self.setPixmap(QPixmap())

    def _update_scaled_pixmap(self):
        if self._base_pixmap is not None and not self._base_pixmap.isNull():
            scaled = self._base_pixmap.scaled(
                self.size(), Qt.KeepAspectRatio, Qt.SmoothTransformation
            )
            self.setPixmap(scaled)

    def resizeEvent(self, event):
        super().resizeEvent(event)
        # Only update pixmap if one was explicitly set (don't clear text labels)
        if self._base_pixmap is not None:
            self._update_scaled_pixmap()

    def mousePressEvent(self, event):
        if event.button() == Qt.LeftButton:
            self.clicked.emit()
        super().mousePressEvent(event)


class FileDropArea(QLabel):
    """Simple label that accepts file drops and emits a list of local file paths.

    Used to provide drag-and-drop file import for attachments and raw data sections.
    """

    files_dropped = Signal(list)

    def __init__(self, text: str = "Drop files here", parent: QWidget | None = None):
        super().__init__(text, parent)
        self.setAlignment(Qt.AlignCenter)
        self.setAcceptDrops(True)
        self.setStyleSheet(
            "border: 1px dashed gray; font-style: italic; padding: 6px;"
        )

    def dragEnterEvent(self, event):
        if event.mimeData().hasUrls():
            event.acceptProposedAction()
        else:
            event.ignore()

    def dragMoveEvent(self, event):
        if event.mimeData().hasUrls():
            event.acceptProposedAction()
        else:
            event.ignore()

    def dropEvent(self, event):
        urls = event.mimeData().urls()
        paths: list[str] = []
        for url in urls:
            if url.isLocalFile():
                local_path = url.toLocalFile()
                if local_path:
                    paths.append(local_path)
        if paths:
            self.files_dropped.emit(paths)
        event.acceptProposedAction()


class FileDropTableWidget(QTableWidget):
    """QTableWidget that accepts file drops and emits a list of local file paths.

    This is used so the user can drag-and-drop directly onto the table area where
    files are listed, instead of a separate drop box.
    """

    files_dropped = Signal(list)

    def __init__(self, rows: int = 0, columns: int = 0, parent: QWidget | None = None):
        super().__init__(rows, columns, parent)
        self.setAcceptDrops(True)

    def dragEnterEvent(self, event):
        if event.mimeData().hasUrls():
            event.acceptProposedAction()
        else:
            try:
                super().dragEnterEvent(event)
            except Exception:
                event.ignore()

    def dragMoveEvent(self, event):
        if event.mimeData().hasUrls():
            event.acceptProposedAction()
        else:
            try:
                super().dragMoveEvent(event)
            except Exception:
                event.ignore()

    def dropEvent(self, event):
        urls = event.mimeData().urls()
        paths: list[str] = []
        for url in urls:
            if url.isLocalFile():
                local_path = url.toLocalFile()
                if local_path:
                    paths.append(local_path)
        if paths:
            self.files_dropped.emit(paths)
        event.acceptProposedAction()


class FileDropListWidget(QListWidget):
    """QListWidget that accepts file drops and emits a list of local file paths.

    This is used so the user can drag-and-drop directly onto the list area where
    files are listed, instead of a separate drop box.
    """

    files_dropped = Signal(list)

    def __init__(self, parent: QWidget | None = None):
        super().__init__(parent)
        self.setAcceptDrops(True)

    def dragEnterEvent(self, event):
        if event.mimeData().hasUrls():
            event.acceptProposedAction()
        else:
            try:
                super().dragEnterEvent(event)
            except Exception:
                event.ignore()

    def dragMoveEvent(self, event):
        if event.mimeData().hasUrls():
            event.acceptProposedAction()
        else:
            try:
                super().dragMoveEvent(event)
            except Exception:
                event.ignore()

    def dropEvent(self, event):
        urls = event.mimeData().urls()
        paths: list[str] = []
        for url in urls:
            if url.isLocalFile():
                local_path = url.toLocalFile()
                if local_path:
                    paths.append(local_path)
        if paths:
            self.files_dropped.emit(paths)
        event.acceptProposedAction()


class LinkLineEdit(QLineEdit):
    """A QLineEdit where pressing Enter opens a link instead of triggering editingFinished.

    QLineEdit emits `editingFinished` when Return/Enter is pressed, which in this app is
    connected to save the Link/DOI value. The user wants Enter to *open* the link without
    creating/updating a row immediately (saving still happens on focus-out).
    """

    def __init__(self, on_enter=None, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self._on_enter = on_enter

    def keyPressEvent(self, event):
        if event.key() in (Qt.Key_Return, Qt.Key_Enter):
            if callable(self._on_enter):
                self._on_enter()
            event.accept()
            return
        super().keyPressEvent(event)


class TLCPlateWidget(QWidget):
    """Interactive TLC plate drawing widget.

    Displays a TLC plate with lanes and spots. Supports:
    - Click-hold-drag-release to place spots at calculated Rf values
    - Right-click on spots for context menu
    - Hover tooltips showing spot details
    """

    # Signals
    spot_added = Signal(int, float)  # lane_number, rf_value
    spot_right_clicked = Signal(int, QPointF)  # spot_id, global_pos
    plate_changed = Signal()

    # Drawing constants
    MARGIN_LEFT = 50  # Space for Rf scale
    MARGIN_RIGHT = 20
    MARGIN_TOP = 30
    MARGIN_BOTTOM = 40  # Space for lane numbers
    SPOT_RADIUS = 8
    ORIGIN_OFFSET = 0.08  # Origin line at 8% from bottom
    SOLVENT_OFFSET = 0.92  # Solvent front at 92% from bottom

    def __init__(self, parent: QWidget | None = None):
        super().__init__(parent)
        self._lane_count = 3
        self._lane_names = {}  # Dict mapping lane_number (1-indexed) to name string
        self._spots = []  # List of dicts: {id, lane_number, rf_value, color, label}
        self._hovered_spot_id = None
        self._dragging = False  # True when placing a new spot via drag
        self._drag_lane = None
        self._drag_rf = None
        self._preview_color = "#000000"  # Color for preview spot
        self.setMinimumSize(150, 250)
        self.setMaximumWidth(350)
        self.setMouseTracking(True)

    def set_preview_color(self, color: str):
        """Set the color used for the preview spot during drag."""
        self._preview_color = color

    def set_lane_count(self, count: int):
        """Set the number of lanes on the plate."""
        self._lane_count = max(1, min(count, 20))
        self.update()

    def get_lane_count(self) -> int:
        return self._lane_count

    def set_lane_names(self, names: dict):
        """Set lane names. Dict maps lane_number (1-indexed) to name string."""
        self._lane_names = dict(names) if names else {}
        self.update()

    def get_lane_names(self) -> dict:
        return dict(self._lane_names)

    def set_lane_name(self, lane: int, name: str):
        """Set the name for a specific lane."""
        self._lane_names[lane] = name
        self.update()

    def get_lane_name(self, lane: int) -> str:
        """Get the name for a specific lane, or empty string if not set."""
        return self._lane_names.get(lane, "")

    def set_spots(self, spots: list):
        """Set the spots to display. Each spot is a dict with id, lane_number, rf_value, color, label."""
        self._spots = list(spots)
        self.update()

    def clear_spots(self):
        """Remove all spots."""
        self._spots = []
        self.update()

    def _plate_rect(self) -> QRectF:
        """Return the rectangle where the TLC plate is drawn."""
        return QRectF(
            self.MARGIN_LEFT,
            self.MARGIN_TOP,
            self.width() - self.MARGIN_LEFT - self.MARGIN_RIGHT,
            self.height() - self.MARGIN_TOP - self.MARGIN_BOTTOM
        )

    def _rf_to_y(self, rf: float) -> float:
        """Convert Rf value (0-1) to y coordinate within plate."""
        plate = self._plate_rect()
        # Rf 0 is at origin line, Rf 1 is at solvent front
        # Map Rf to the region between origin and solvent front
        usable_height = plate.height() * (self.SOLVENT_OFFSET - self.ORIGIN_OFFSET)
        origin_y = plate.bottom() - plate.height() * self.ORIGIN_OFFSET
        return origin_y - rf * usable_height

    def _y_to_rf(self, y: float) -> float:
        """Convert y coordinate to Rf value."""
        plate = self._plate_rect()
        usable_height = plate.height() * (self.SOLVENT_OFFSET - self.ORIGIN_OFFSET)
        origin_y = plate.bottom() - plate.height() * self.ORIGIN_OFFSET
        rf = (origin_y - y) / usable_height
        return max(0.0, min(1.0, rf))

    def _lane_center_x(self, lane: int) -> float:
        """Get the x coordinate for the center of a lane (1-indexed)."""
        plate = self._plate_rect()
        lane_width = plate.width() / self._lane_count
        return plate.left() + (lane - 0.5) * lane_width

    def _x_to_lane(self, x: float) -> int:
        """Convert x coordinate to lane number (1-indexed)."""
        plate = self._plate_rect()
        if x < plate.left() or x > plate.right():
            return -1
        lane_width = plate.width() / self._lane_count
        lane = int((x - plate.left()) / lane_width) + 1
        return max(1, min(lane, self._lane_count))

    def _spot_at_pos(self, pos: QPointF) -> int | None:
        """Return spot_id if pos is over a spot, else None."""
        for spot in self._spots:
            cx = self._lane_center_x(spot["lane_number"])
            cy = self._rf_to_y(spot["rf_value"])
            dx = pos.x() - cx
            dy = pos.y() - cy
            if dx * dx + dy * dy <= (self.SPOT_RADIUS + 3) ** 2:
                return spot["id"]
        return None

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.Antialiasing)

        plate = self._plate_rect()

        # Draw plate background (silica gel - light gray)
        painter.setBrush(QBrush(QColor("#f5f5f0")))
        painter.setPen(QPen(QColor("#333333"), 2))
        painter.drawRoundedRect(plate, 4, 4)

        # Draw origin line (solid, at bottom)
        origin_y = plate.bottom() - plate.height() * self.ORIGIN_OFFSET
        painter.setPen(QPen(QColor("#666666"), 2))
        painter.drawLine(QPointF(plate.left() + 5, origin_y), QPointF(plate.right() - 5, origin_y))

        # Draw solvent front line (dashed, at top)
        solvent_y = plate.bottom() - plate.height() * self.SOLVENT_OFFSET
        pen = QPen(QColor("#666666"), 2, Qt.DashLine)
        painter.setPen(pen)
        painter.drawLine(QPointF(plate.left() + 5, solvent_y), QPointF(plate.right() - 5, solvent_y))

        # Draw lane dividers (dashed vertical lines)
        if self._lane_count > 1:
            pen = QPen(QColor("#cccccc"), 1, Qt.DotLine)
            painter.setPen(pen)
            lane_width = plate.width() / self._lane_count
            for i in range(1, self._lane_count):
                x = plate.left() + i * lane_width
                painter.drawLine(QPointF(x, origin_y - 10), QPointF(x, solvent_y + 10))

        # Draw lane labels at bottom (name if set, otherwise number)
        painter.setPen(QPen(QColor("#333333")))
        font = QFont()
        font.setPointSize(9)
        painter.setFont(font)
        lane_width = plate.width() / self._lane_count
        for lane in range(1, self._lane_count + 1):
            cx = self._lane_center_x(lane)
            lane_name = self._lane_names.get(lane, "")
            if lane_name:
                # Truncate long names to fit lane width
                display_text = lane_name[:8] if len(lane_name) > 8 else lane_name
            else:
                display_text = str(lane)
            painter.drawText(
                QRectF(cx - lane_width / 2, plate.bottom() + 5, lane_width, 20),
                Qt.AlignCenter,
                display_text
            )

        # Draw Rf scale on the left
        painter.setPen(QPen(QColor("#333333")))
        font.setPointSize(9)
        painter.setFont(font)
        for rf in [0.0, 0.25, 0.5, 0.75, 1.0]:
            y = self._rf_to_y(rf)
            # Tick mark
            painter.drawLine(QPointF(plate.left() - 5, y), QPointF(plate.left() - 2, y))
            # Label
            painter.drawText(
                QRectF(5, y - 8, 35, 16),
                Qt.AlignRight | Qt.AlignVCenter,
                f"{rf:.2f}"
            )

        # Draw "Rf" label
        font.setBold(True)
        painter.setFont(font)
        painter.drawText(QRectF(5, self.MARGIN_TOP - 25, 40, 20), Qt.AlignCenter, "Rf")
        font.setBold(False)
        painter.setFont(font)

        # Draw spots
        for spot in self._spots:
            cx = self._lane_center_x(spot["lane_number"])
            cy = self._rf_to_y(spot["rf_value"])
            color = QColor(spot.get("color", "#000000"))

            # Highlight hovered spot
            if spot["id"] == self._hovered_spot_id:
                painter.setBrush(QBrush(color.lighter(120)))
                painter.setPen(QPen(QColor("#ff6600"), 2))
            else:
                painter.setBrush(QBrush(color))
                painter.setPen(QPen(color.darker(150), 1))

            painter.drawEllipse(QPointF(cx, cy), self.SPOT_RADIUS, self.SPOT_RADIUS)

            # Draw label if present
            label = spot.get("label", "").strip()
            if label:
                painter.setPen(QPen(QColor("#333333")))
                font.setPointSize(8)
                painter.setFont(font)
                painter.drawText(
                    QRectF(cx - 30, cy - self.SPOT_RADIUS - 15, 60, 14),
                    Qt.AlignCenter,
                    label[:10]  # Truncate long labels
                )

        # Draw preview spot while dragging
        if self._dragging and self._drag_lane is not None and self._drag_rf is not None:
            cx = self._lane_center_x(self._drag_lane)
            cy = self._rf_to_y(self._drag_rf)
            preview_color = QColor(self._preview_color)
            preview_color.setAlpha(180)  # Semi-transparent

            # Draw preview spot with dashed outline
            painter.setBrush(QBrush(preview_color))
            painter.setPen(QPen(QColor("#ff6600"), 2, Qt.DashLine))
            painter.drawEllipse(QPointF(cx, cy), self.SPOT_RADIUS, self.SPOT_RADIUS)

            # Draw Rf value label near the spot
            painter.setPen(QPen(QColor("#ff6600")))
            font.setPointSize(11)
            font.setBold(True)
            font.setItalic(False)
            painter.setFont(font)
            rf_text = f"Rf = {self._drag_rf:.2f}"
            painter.drawText(
                QRectF(cx + self.SPOT_RADIUS + 5, cy - 10, 80, 20),
                Qt.AlignLeft | Qt.AlignVCenter,
                rf_text
            )
            # Also show lane number
            lane_text = f"Lane {self._drag_lane}"
            font.setPointSize(9)
            painter.setFont(font)
            painter.drawText(
                QRectF(cx + self.SPOT_RADIUS + 5, cy + 8, 80, 16),
                Qt.AlignLeft | Qt.AlignVCenter,
                lane_text
            )

        # Draw instructions at bottom if no spots and not dragging
        if not self._spots and not self._dragging:
            painter.setPen(QPen(QColor("#999999")))
            font.setPointSize(9)
            font.setItalic(True)
            font.setBold(False)
            painter.setFont(font)
            painter.drawText(
                QRectF(plate.left(), plate.bottom() + 22, plate.width(), 20),
                Qt.AlignCenter,
                "Click and drag on the plate to add spots"
            )

        painter.end()

    def mousePressEvent(self, event):
        if event.button() == Qt.LeftButton:
            pos = event.position()
            plate = self._plate_rect()

            # Check if clicking on existing spot
            spot_id = self._spot_at_pos(pos)
            if spot_id is not None:
                # Left click on spot - could select it in future
                return

            # Check if click is within the usable plate area - start dragging
            origin_y = plate.bottom() - plate.height() * self.ORIGIN_OFFSET
            solvent_y = plate.bottom() - plate.height() * self.SOLVENT_OFFSET
            if (plate.left() <= pos.x() <= plate.right() and
                    solvent_y <= pos.y() <= origin_y):
                lane = self._x_to_lane(pos.x())
                rf = self._y_to_rf(pos.y())
                if lane >= 1:
                    # Start drag mode
                    self._dragging = True
                    self._drag_lane = lane
                    self._drag_rf = round(rf, 2)
                    self.update()

        elif event.button() == Qt.RightButton:
            pos = event.position()
            spot_id = self._spot_at_pos(pos)
            if spot_id is not None:
                global_pos = self.mapToGlobal(pos.toPoint())
                self.spot_right_clicked.emit(spot_id, QPointF(global_pos))

        super().mousePressEvent(event)

    def mouseReleaseEvent(self, event):
        if event.button() == Qt.LeftButton and self._dragging:
            # Finalize spot placement
            if self._drag_lane is not None and self._drag_rf is not None:
                self.spot_added.emit(self._drag_lane, self._drag_rf)
            self._dragging = False
            self._drag_lane = None
            self._drag_rf = None
            self.update()
        super().mouseReleaseEvent(event)

    def mouseMoveEvent(self, event):
        pos = event.position()
        plate = self._plate_rect()

        # Handle dragging for spot placement
        if self._dragging:
            origin_y = plate.bottom() - plate.height() * self.ORIGIN_OFFSET
            solvent_y = plate.bottom() - plate.height() * self.SOLVENT_OFFSET

            # Update drag position (constrained to plate area)
            if plate.left() <= pos.x() <= plate.right():
                self._drag_lane = self._x_to_lane(pos.x())
            # Constrain y to valid Rf range
            constrained_y = max(solvent_y, min(origin_y, pos.y()))
            self._drag_rf = round(self._y_to_rf(constrained_y), 2)
            self.update()
            return

        # Normal hover behavior
        spot_id = self._spot_at_pos(pos)

        if spot_id != self._hovered_spot_id:
            self._hovered_spot_id = spot_id
            self.update()

        # Show tooltip for hovered spot
        if spot_id is not None:
            for spot in self._spots:
                if spot["id"] == spot_id:
                    label = spot.get("label", "")
                    tip = f"Lane {spot['lane_number']}, Rf = {spot['rf_value']:.2f}"
                    if label:
                        tip += f"\n{label}"
                    QToolTip.showText(self.mapToGlobal(pos.toPoint()), tip, self)
                    break
        else:
            QToolTip.hideText()

        super().mouseMoveEvent(event)

    def leaveEvent(self, event):
        self._hovered_spot_id = None
        # Cancel drag if mouse leaves widget
        if self._dragging:
            self._dragging = False
            self._drag_lane = None
            self._drag_rf = None
        self.update()
        super().leaveEvent(event)


class ReagentAutoCompletePopup(QListWidget):
    """Floating popup for reagent autocomplete in QTextEdit.

    Displays compound names from the experimental table. Does not steal
    focus — the QTextEdit retains focus and all keystrokes flow through
    the main window's eventFilter.
    """

    row_clicked = Signal(int)  # emits the table row index on click

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setWindowFlags(Qt.ToolTip | Qt.FramelessWindowHint)
        self.setFocusPolicy(Qt.NoFocus)
        self.setMaximumHeight(200)
        self.setMaximumWidth(350)
        self.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        self.setStyleSheet(
            "QListWidget { background: white; border: 1px solid #999; "
            "font-size: 11pt; }"
            "QListWidget::item { padding: 3px 6px; }"
            "QListWidget::item:selected { background: #3399ff; color: white; }"
        )
        self._all_items = []   # list of (display_name, table_row_index)
        self._filter_text = ""

    def populate(self, reagent_list):
        """Load reagent names. Each entry is (compound_name, row_index)."""
        self._all_items = list(reagent_list)
        self._filter_text = ""
        self._apply_filter()

    def update_filter(self, text):
        """Filter the list by substring match (case-insensitive)."""
        self._filter_text = text.lower()
        self._apply_filter()

    def _apply_filter(self):
        """Rebuild visible items sorted by match quality.

        Priority: 1) starts with filter, 2) word starts with filter,
        3) contains filter, 4) fuzzy match (all filter chars appear in order).
        """
        self.clear()
        if not self._filter_text:
            for name, row_idx in self._all_items:
                item = QListWidgetItem(name)
                item.setData(Qt.UserRole, row_idx)
                self.addItem(item)
            if self.count() > 0:
                self.setCurrentRow(0)
            return

        ft = self._filter_text
        starts, word_starts, contains, fuzzy = [], [], [], []
        for name, row_idx in self._all_items:
            lower = name.lower()
            if lower.startswith(ft):
                starts.append((name, row_idx))
            elif any(w.startswith(ft) for w in lower.split()):
                word_starts.append((name, row_idx))
            elif ft in lower:
                contains.append((name, row_idx))
            else:
                # Fuzzy: check if all filter chars appear in order
                it = iter(lower)
                if all(c in it for c in ft):
                    fuzzy.append((name, row_idx))

        for name, row_idx in starts + word_starts + contains + fuzzy:
            item = QListWidgetItem(name)
            item.setData(Qt.UserRole, row_idx)
            self.addItem(item)
        if self.count() > 0:
            self.setCurrentRow(0)

    def select_next(self):
        row = self.currentRow()
        if row < self.count() - 1:
            self.setCurrentRow(row + 1)

    def select_previous(self):
        row = self.currentRow()
        if row > 0:
            self.setCurrentRow(row - 1)

    def get_selected_row(self):
        """Return the table row index of the selected item, or None."""
        item = self.currentItem()
        return item.data(Qt.UserRole) if item else None

    def mousePressEvent(self, event):
        """Handle click on an item — emit row_clicked signal."""
        super().mousePressEvent(event)
        item = self.itemAt(event.pos().toPoint() if hasattr(event.pos(), 'toPoint') else event.pos())
        if item:
            row_idx = item.data(Qt.UserRole)
            if row_idx is not None:
                self.row_clicked.emit(row_idx)

    def show_at(self, global_pos):
        """Show popup at the given global position."""
        self.move(global_pos)
        self.show()
