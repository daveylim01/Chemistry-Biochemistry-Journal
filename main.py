"""
Chemistry Experimentals Journal - Main Application
A desktop application for managing chemistry experiments and journals.
"""

import os
import sys
import shutil
import sqlite3
import uuid
import re
import difflib
import webbrowser
import random
import math
import ctypes
import ctypes.wintypes
from pathlib import Path

# Optional dependencies (app runs without them; MSDS features show a friendly error)
try:
    from pypdf import PdfReader  # type: ignore
except Exception:
    PdfReader = None

try:
    from send2trash import send2trash  # type: ignore
except Exception:
    send2trash = None

try:
    from PySide6.QtPdf import QPdfDocument  # type: ignore
    from PySide6.QtPdfWidgets import QPdfView  # type: ignore
except Exception:
    QPdfDocument = None
    QPdfView = None

try:
    from docx import Document as DocxDocument  # type: ignore
    from docx.shared import Inches, Pt
    from docx.enum.text import WD_ALIGN_PARAGRAPH
    _HAS_DOCX = True
except Exception:
    DocxDocument = None
    _HAS_DOCX = False

try:
    import cv2  # type: ignore
    import numpy as _np
except Exception:
    cv2 = None
    _np = None

from PySide6.QtCore import QSettings, Qt, QStringListModel, QDate, QPoint, QPointF, Signal, QTimer, QUrl, QRect, QSize, QRectF, QPropertyAnimation, QEasingCurve, Property, QAbstractNativeEventFilter, QFileSystemWatcher, QProcess
from PySide6.QtGui import QPixmap, QTextCharFormat, QFont, QTextCursor, QTextListFormat, QKeySequence, QAction, QIcon, QShortcut, QDesktopServices, QColor, QPainter, QPen, QBrush, QPainterPath, QFontMetricsF, QLinearGradient, QImage
from PySide6.QtWidgets import (
    QApplication,
    QCheckBox,
    QColorDialog,
    QComboBox,
    QCompleter,
    QDialog,
    QDialogButtonBox,
    QDoubleSpinBox,
    QFileDialog,
    QFormLayout,
    QFrame,
    QGraphicsOpacityEffect,
    QGroupBox,
    QHBoxLayout,
    QHeaderView,
    QLabel,
    QLayout,
    QLineEdit,
    QInputDialog,
    QListWidget,
    QListWidgetItem,
    QMainWindow,
    QMenu,
    QMessageBox,
    QPushButton,
    QProgressBar,
    QProgressDialog,
    QScrollArea,
    QSizePolicy,
    QSplitter,
    QStackedWidget,
    QStyle,
    QTabWidget,
    QTableWidget,
    QTableWidgetItem,
    QTextEdit,
    QToolBar,
    QVBoxLayout,
    QWidget,
    QSpinBox,
    QCalendarWidget,
    QDateEdit,
)

# Import from refactored modules
from utils import (
    APP_NAME,
    APP_ICON_FILENAME,
    DATA_DIRNAME,
    SCHEMES_DIRNAME,
    REFS_FILES_DIRNAME,
    RAW_FILES_DIRNAME,
    REAGENTS_FILES_DIRNAME,
    BIO_IMAGES_DIRNAME,
    VECTOR_MAPS_DIRNAME,
    COMPOUNDS_DIRNAME,
    COMPOUND_ATTACHMENTS_DIRNAME,
    RAW_CATEGORIES,
    COMPOUND_ATTACHMENT_CATEGORIES,
    COMPOUND_RAW_CATEGORIES,
    COMPOUND_REF_CATEGORY,
    UNITS,
    COL_ID,
    COL_COMPOUND,
    COL_MR,
    COL_DENSITY,
    COL_VOLUME,
    COL_MASS,
    COL_MMOL,
    COL_CONC,
    COL_EQUIV,
    COL_SAFETY,
    now_iso_date,
    now_stamp,
    now_stamp_ms,
    safe_filename,
    desktop_dir,
    norm_name,
    normalize_decimal_text,
    normalize_cas,
    extract_first_number,
    format_float,
    shorten_label,
    ensure_unit_suffix,
    is_formula_like,
)
from database import Database, DbPaths, get_paths
from widgets import ClickableLabel, FileDropArea, FileDropTableWidget, FileDropListWidget, LinkLineEdit
from dialogs import AddTextDialog, CompoundDelegate, VectorMapsDialog, TLCDialog


class _GUID(ctypes.Structure):
    """Windows GUID structure for power setting notifications."""
    _fields_ = [
        ("Data1", ctypes.c_ulong),
        ("Data2", ctypes.c_ushort),
        ("Data3", ctypes.c_ushort),
        ("Data4", ctypes.c_ubyte * 8),
    ]


class _POWERBROADCAST_SETTING(ctypes.Structure):
    """Windows POWERBROADCAST_SETTING structure."""
    _fields_ = [
        ("PowerSetting", _GUID),
        ("DataLength", ctypes.c_ulong),
        ("Data", ctypes.c_ubyte * 4),
    ]


class PowerEventFilter(QAbstractNativeEventFilter):
    """
    Native event filter to detect Windows power and session events.
    Forces the app to lock when:
    - The computer goes to sleep/standby
    - The Windows session is locked (Win+L)
    - The computer resumes from sleep
    - The laptop lid is closed
    - The display turns off
    """

    # Windows message constants
    WM_POWERBROADCAST = 0x0218
    PBT_APMRESUMEAUTOMATIC = 0x0012  # Resume from suspend (automatic)
    PBT_APMRESUMESUSPEND = 0x0007   # Resume from suspend (user triggered)
    PBT_APMSUSPEND = 0x0004         # System is suspending
    PBT_POWERSETTINGCHANGE = 0x8013  # Power setting changed

    # Windows session change constants
    WM_WTSSESSION_CHANGE = 0x02B1
    WTS_SESSION_LOCK = 0x7          # Session has been locked
    WTS_SESSION_UNLOCK = 0x8        # Session has been unlocked

    # GUID Data1 fields for quick comparison
    GUID_LIDSWITCH_DATA1 = 0xBA3E0F4D   # GUID_LIDSWITCH_STATE_CHANGE
    GUID_DISPLAY_DATA1 = 0x6FE69556     # GUID_CONSOLE_DISPLAY_STATE

    def __init__(self, main_window=None):
        super().__init__()
        self._main_window = main_window
        self._registered_for_session_notifications = False
        # Register for session notifications if main window is provided
        if main_window is not None:
            # Delay registration slightly to ensure window is fully created
            QTimer.singleShot(500, self._register_session_notifications)

    def set_main_window(self, main_window):
        """Set the main window reference after construction."""
        self._main_window = main_window
        # Register for session notifications once we have a main window
        if main_window is not None and not self._registered_for_session_notifications:
            self._register_session_notifications()

    def _register_session_notifications(self):
        """Register to receive Windows session change and power setting notifications."""
        try:
            if self._main_window is None:
                return
            # Get the window handle
            hwnd = int(self._main_window.winId())
            if hwnd:
                # Register for session notifications (Win+L lock/unlock)
                wtsapi32 = ctypes.windll.wtsapi32
                NOTIFY_FOR_THIS_SESSION = 0
                wtsapi32.WTSRegisterSessionNotification(hwnd, NOTIFY_FOR_THIS_SESSION)
                self._registered_for_session_notifications = True

                # Register for power setting change notifications (lid switch, display state)
                user32 = ctypes.windll.user32
                DEVICE_NOTIFY_WINDOW_HANDLE = 0

                # GUID_LIDSWITCH_STATE_CHANGE {BA3E0F4D-B817-4094-A2D1-D56379E6A0F3}
                lid_guid = _GUID()
                lid_guid.Data1 = 0xBA3E0F4D
                lid_guid.Data2 = 0xB817
                lid_guid.Data3 = 0x4094
                lid_guid.Data4 = (ctypes.c_ubyte * 8)(0xA2, 0xD1, 0xD5, 0x63, 0x79, 0xE6, 0xA0, 0xF3)
                user32.RegisterPowerSettingNotification(hwnd, ctypes.byref(lid_guid), DEVICE_NOTIFY_WINDOW_HANDLE)

                # GUID_CONSOLE_DISPLAY_STATE {6FE69556-704A-47A0-8F24-C28D936FDA47}
                display_guid = _GUID()
                display_guid.Data1 = 0x6FE69556
                display_guid.Data2 = 0x704A
                display_guid.Data3 = 0x47A0
                display_guid.Data4 = (ctypes.c_ubyte * 8)(0x8F, 0x24, 0xC2, 0x8D, 0x93, 0x6F, 0xDA, 0x47)
                user32.RegisterPowerSettingNotification(hwnd, ctypes.byref(display_guid), DEVICE_NOTIFY_WINDOW_HANDLE)
        except Exception:
            pass  # Silently ignore if registration fails

    def nativeEventFilter(self, eventType, message):
        """
        Filter native Windows messages to detect power and session events.
        Returns (handled, result) tuple.
        """
        try:
            # Only process Windows messages
            if eventType == b"windows_generic_MSG":
                # Cast message to MSG structure pointer
                msg = ctypes.wintypes.MSG.from_address(int(message))

                # Handle power broadcast events (sleep/resume/lid/display)
                if msg.message == self.WM_POWERBROADCAST:
                    wparam = msg.wParam
                    # Check for suspend event - lock immediately
                    if wparam == self.PBT_APMSUSPEND:
                        if self._main_window is not None:
                            QTimer.singleShot(0, self._main_window._force_lock_on_system_event)
                    # Check for resume events
                    elif wparam in (self.PBT_APMRESUMEAUTOMATIC, self.PBT_APMRESUMESUSPEND):
                        if self._main_window is not None:
                            QTimer.singleShot(100, self._main_window._force_lock_on_system_event)
                    # Check for power setting changes (lid switch, display state)
                    elif wparam == self.PBT_POWERSETTINGCHANGE and msg.lParam:
                        try:
                            pbs = _POWERBROADCAST_SETTING.from_address(msg.lParam)
                            data_value = int.from_bytes(bytes(pbs.Data[:min(pbs.DataLength, 4)]), 'little')
                            guid_data1 = pbs.PowerSetting.Data1

                            # Lid closed (data_value == 0 means lid closed)
                            if guid_data1 == self.GUID_LIDSWITCH_DATA1 and data_value == 0:
                                if self._main_window is not None:
                                    QTimer.singleShot(0, self._main_window._force_lock_on_system_event)
                            # Display turned off (data_value == 0 means display off)
                            elif guid_data1 == self.GUID_DISPLAY_DATA1 and data_value == 0:
                                if self._main_window is not None:
                                    QTimer.singleShot(0, self._main_window._force_lock_on_system_event)
                        except Exception:
                            pass

                # Handle session change events (Windows lock/unlock)
                elif msg.message == self.WM_WTSSESSION_CHANGE:
                    wparam = msg.wParam
                    # Session locked (Win+L or Start menu lock)
                    if wparam == self.WTS_SESSION_LOCK:
                        if self._main_window is not None:
                            QTimer.singleShot(0, self._main_window._force_lock_on_system_event)
        except Exception:
            pass  # Silently ignore errors in native event processing

        return False, 0  # Don't consume the event


class FlowLayout(QLayout):
    """A layout that arranges widgets in a flowing manner, wrapping to new lines as needed."""

    def __init__(self, parent=None):
        super().__init__(parent)
        self._items = []
        self._spacing = 8

    def addItem(self, item):
        self._items.append(item)

    def count(self):
        return len(self._items)

    def itemAt(self, index):
        if 0 <= index < len(self._items):
            return self._items[index]
        return None

    def takeAt(self, index):
        if 0 <= index < len(self._items):
            return self._items.pop(index)
        return None

    def setSpacing(self, spacing):
        self._spacing = spacing

    def spacing(self):
        return self._spacing

    def expandingDirections(self):
        return Qt.Orientations()

    def hasHeightForWidth(self):
        return True

    def heightForWidth(self, width):
        return self._do_layout(QRect(0, 0, width, 0), test_only=True)

    def setGeometry(self, rect):
        super().setGeometry(rect)
        self._do_layout(rect, test_only=False)

    def sizeHint(self):
        return self.minimumSize()

    def minimumSize(self):
        size = QSize()
        for item in self._items:
            size = size.expandedTo(item.minimumSize())
        margins = self.contentsMargins()
        size += QSize(margins.left() + margins.right(), margins.top() + margins.bottom())
        return size

    def _do_layout(self, rect, test_only):
        x = rect.x()
        y = rect.y()
        line_height = 0
        spacing = self._spacing

        for item in self._items:
            item_size = item.sizeHint()
            next_x = x + item_size.width() + spacing

            if next_x - spacing > rect.right() and line_height > 0:
                x = rect.x()
                y = y + line_height + spacing
                next_x = x + item_size.width() + spacing
                line_height = 0

            if not test_only:
                item.setGeometry(QRect(QPoint(x, y), item_size))

            x = next_x
            line_height = max(line_height, item_size.height())

        return y + line_height - rect.y()


class DecorativeBackgroundWidget(QWidget):
    """A widget that draws decorative scattered elements based on experiment type.

    Chemistry mode: Blue-toned assortment of lab equipment, molecules, atoms, formulae
    Biology mode: Green-toned assortment of cells, DNA, leaves, microscopes, bacteria
    """

    # Chemical formulae to display
    CHEMISTRY_FORMULAE = [
        "H₂O", "CH₄", "CO₂", "NH₃", "NaCl", "H₂SO₄",
        "C₆H₁₂O₆", "C₂H₅OH", "KMnO₄", "CaCO₃",
    ]

    # Element types for chemistry
    CHEMISTRY_TYPES = ['formula', 'benzene', 'flask', 'test_tube', 'beaker', 'atom']

    # Element types for biology
    BIOLOGY_TYPES = ['dna', 'cell', 'leaf', 'microscope', 'bacteria', 'petri']

    # Background colors for each mode
    CHEMISTRY_BG_COLOR = QColor(200, 220, 255)  # Light blue
    BIOLOGY_BG_COLOR = QColor(169, 209, 127)    # Light green

    def __init__(self, parent=None, mode="chemistry"):
        super().__init__(parent)
        self._mode = mode
        self._elements = []  # Cached element positions/properties
        self._last_size = None
        self._opacity = 1.0  # For fade animation
        self.setAttribute(Qt.WA_TransparentForMouseEvents)  # Let clicks pass through
        self.setAutoFillBackground(False)

    def get_opacity(self):
        return self._opacity

    def set_opacity(self, value):
        self._opacity = value
        self.update()

    # Property for QPropertyAnimation
    opacity = Property(float, get_opacity, set_opacity)

    def set_mode(self, mode: str):
        """Set the background mode ('chemistry' or 'biology')."""
        if mode != self._mode:
            self._mode = mode
            self._elements = []  # Clear cache to regenerate
            self.update()

    def _generate_elements(self):
        """Generate random positions and properties for decorative elements."""
        if self.width() <= 0 or self.height() <= 0:
            return

        self._elements = []
        rng = random.Random(42)  # Fixed seed for reproducible layout

        # Number of elements based on widget size
        area = self.width() * self.height()
        num_elements = max(12, min(35, area // 20000))

        if self._mode == "chemistry":
            for i in range(num_elements):
                x = rng.randint(30, max(31, self.width() - 100))
                y = rng.randint(30, max(31, self.height() - 80))
                elem_type = rng.choice(self.CHEMISTRY_TYPES)
                size = rng.randint(35, 70)
                opacity = rng.uniform(0.25, 0.50)
                rotation = rng.uniform(-20, 20)

                elem = {
                    'type': elem_type,
                    'x': x, 'y': y,
                    'size': size,
                    'opacity': opacity,
                    'rotation': rotation,
                }

                if elem_type == 'formula':
                    elem['text'] = rng.choice(self.CHEMISTRY_FORMULAE)
                    elem['size'] = rng.randint(16, 28)

                self._elements.append(elem)

        else:  # biology
            for i in range(num_elements):
                x = rng.randint(40, max(41, self.width() - 100))
                y = rng.randint(40, max(41, self.height() - 100))
                elem_type = rng.choice(self.BIOLOGY_TYPES)
                size = rng.randint(40, 80)
                opacity = rng.uniform(0.30, 0.55)
                rotation = rng.uniform(-15, 15)

                elem = {
                    'type': elem_type,
                    'x': x, 'y': y,
                    'size': size,
                    'opacity': opacity,
                    'rotation': rotation,
                }

                if elem_type == 'petri':
                    # Generate colony positions
                    num_colonies = rng.randint(3, 8)
                    colonies = []
                    for _ in range(num_colonies):
                        angle = rng.uniform(0, 2 * math.pi)
                        dist = rng.uniform(0.1, 0.6) * (size / 2)
                        cx = dist * math.cos(angle)
                        cy = dist * math.sin(angle)
                        colony_size = rng.uniform(0.05, 0.12) * size
                        colonies.append((cx, cy, colony_size))
                    elem['colonies'] = colonies

                self._elements.append(elem)

        self._last_size = (self.width(), self.height())

    def resizeEvent(self, event):
        """Regenerate elements when widget is resized."""
        super().resizeEvent(event)
        if self._last_size is None or \
           abs(self._last_size[0] - self.width()) > 50 or \
           abs(self._last_size[1] - self.height()) > 50:
            self._elements = []

    def paintEvent(self, event):
        """Paint the decorative background elements."""
        if not self._elements:
            self._generate_elements()

        painter = QPainter(self)
        painter.setRenderHint(QPainter.Antialiasing)
        painter.setOpacity(self._opacity)

        # Fill with solid background color first
        if self._mode == "chemistry":
            painter.fillRect(self.rect(), self.CHEMISTRY_BG_COLOR)
        else:
            painter.fillRect(self.rect(), self.BIOLOGY_BG_COLOR)

        if not self._elements:
            return

        if self._mode == "chemistry":
            self._paint_chemistry(painter)
        else:
            self._paint_biology(painter)

    def _paint_chemistry(self, painter: QPainter):
        """Paint chemistry icons: formulae, benzene, flasks, test tubes, beakers, atoms."""
        for elem in self._elements:
            painter.save()
            painter.translate(elem['x'], elem['y'])
            painter.rotate(elem.get('rotation', 0))

            base_color = QColor(20, 80, 160)  # Deep chemistry blue
            base_color.setAlphaF(elem['opacity'])
            size = elem['size']

            pen = QPen(base_color)
            pen.setWidthF(max(1.5, size / 25))
            painter.setPen(pen)
            painter.setBrush(Qt.NoBrush)

            if elem['type'] == 'formula':
                font = QFont("Arial", elem['size'])
                font.setBold(True)
                painter.setFont(font)
                painter.setPen(base_color)
                painter.drawText(0, 0, elem.get('text', 'H₂O'))

            elif elem['type'] == 'benzene':
                # Hexagon with inner circle
                path = QPainterPath()
                for i in range(6):
                    angle = math.pi / 6 + i * math.pi / 3
                    px = size / 2 * math.cos(angle)
                    py = size / 2 * math.sin(angle)
                    if i == 0:
                        path.moveTo(px, py)
                    else:
                        path.lineTo(px, py)
                path.closeSubpath()
                painter.drawPath(path)
                inner = size * 0.55
                painter.drawEllipse(QRectF(-inner/2, -inner/2, inner, inner))

            elif elem['type'] == 'flask':
                # Erlenmeyer flask
                w, h = size * 0.6, size
                # Neck
                painter.drawLine(QPointF(-w*0.15, -h*0.5), QPointF(-w*0.15, -h*0.1))
                painter.drawLine(QPointF(w*0.15, -h*0.5), QPointF(w*0.15, -h*0.1))
                # Body (triangle)
                path = QPainterPath()
                path.moveTo(-w*0.15, -h*0.1)
                path.lineTo(-w*0.5, h*0.5)
                path.lineTo(w*0.5, h*0.5)
                path.lineTo(w*0.15, -h*0.1)
                painter.drawPath(path)
                # Bottom line
                painter.drawLine(QPointF(-w*0.5, h*0.5), QPointF(w*0.5, h*0.5))
                # Liquid
                liquid_color = QColor(100, 180, 255)
                liquid_color.setAlphaF(elem['opacity'] * 0.6)
                painter.setBrush(liquid_color)
                liquid_path = QPainterPath()
                liquid_path.moveTo(-w*0.35, h*0.2)
                liquid_path.lineTo(-w*0.48, h*0.48)
                liquid_path.lineTo(w*0.48, h*0.48)
                liquid_path.lineTo(w*0.35, h*0.2)
                liquid_path.closeSubpath()
                painter.drawPath(liquid_path)

            elif elem['type'] == 'test_tube':
                # Test tube
                w, h = size * 0.25, size
                # Sides
                painter.drawLine(QPointF(-w, -h*0.45), QPointF(-w, h*0.35))
                painter.drawLine(QPointF(w, -h*0.45), QPointF(w, h*0.35))
                # Bottom arc
                painter.drawArc(QRectF(-w, h*0.35 - w, w*2, w*2), 180*16, 180*16)
                # Rim at top
                painter.drawLine(QPointF(-w*1.2, -h*0.45), QPointF(w*1.2, -h*0.45))
                # Liquid
                liquid_color = QColor(150, 220, 150)
                liquid_color.setAlphaF(elem['opacity'] * 0.5)
                painter.setBrush(liquid_color)
                painter.setPen(Qt.NoPen)
                painter.drawRect(QRectF(-w+1, h*0.0, w*2-2, h*0.35))
                painter.drawEllipse(QRectF(-w+1, h*0.35 - w + 1, w*2-2, w*2-2))

            elif elem['type'] == 'beaker':
                # Beaker
                w, h = size * 0.5, size * 0.8
                # Sides
                painter.drawLine(QPointF(-w, -h*0.5), QPointF(-w, h*0.5))
                painter.drawLine(QPointF(w, -h*0.5), QPointF(w, h*0.5))
                # Bottom
                painter.drawLine(QPointF(-w, h*0.5), QPointF(w, h*0.5))
                # Spout
                painter.drawLine(QPointF(-w, -h*0.5), QPointF(-w*1.2, -h*0.55))
                # Graduation marks
                for i in range(3):
                    y = h * (0.1 + i * 0.25)
                    painter.drawLine(QPointF(-w + 2, y), QPointF(-w + 8, y))
                # Liquid
                liquid_color = QColor(255, 200, 100)
                liquid_color.setAlphaF(elem['opacity'] * 0.5)
                painter.setBrush(liquid_color)
                painter.setPen(Qt.NoPen)
                painter.drawRect(QRectF(-w+2, h*0.1, w*2-4, h*0.38))

            elif elem['type'] == 'atom':
                # Atom with orbits
                painter.setBrush(Qt.NoBrush)
                # Nucleus
                nucleus_color = QColor(base_color)
                nucleus_color.setAlphaF(elem['opacity'] * 0.8)
                painter.setBrush(nucleus_color)
                painter.drawEllipse(QRectF(-size*0.1, -size*0.1, size*0.2, size*0.2))
                painter.setBrush(Qt.NoBrush)
                # Orbits
                for angle in [0, 60, 120]:
                    painter.save()
                    painter.rotate(angle)
                    painter.drawEllipse(QRectF(-size*0.45, -size*0.15, size*0.9, size*0.3))
                    # Electron
                    electron_color = QColor(base_color)
                    electron_color.setAlphaF(elem['opacity'])
                    painter.setBrush(electron_color)
                    painter.drawEllipse(QRectF(size*0.35, -size*0.04, size*0.08, size*0.08))
                    painter.restore()

            painter.restore()

    def _paint_biology(self, painter: QPainter):
        """Paint biology icons: DNA, cells, leaves, microscopes, bacteria, petri dishes."""
        for elem in self._elements:
            painter.save()
            painter.translate(elem['x'], elem['y'])
            painter.rotate(elem.get('rotation', 0))

            base_color = QColor(40, 120, 50)  # Deep green for biology
            base_color.setAlphaF(elem['opacity'])
            size = elem['size']

            pen = QPen(base_color)
            pen.setWidthF(max(1.5, size / 25))
            painter.setPen(pen)
            painter.setBrush(Qt.NoBrush)

            if elem['type'] == 'dna':
                # DNA double helix
                h = size
                w = size * 0.4
                steps = 12
                for i in range(steps):
                    y1 = -h/2 + i * (h / steps)
                    y2 = -h/2 + (i + 1) * (h / steps)
                    phase = i * math.pi / 3
                    x1a = w * 0.5 * math.sin(phase)
                    x1b = -w * 0.5 * math.sin(phase)
                    x2a = w * 0.5 * math.sin(phase + math.pi / 3)
                    x2b = -w * 0.5 * math.sin(phase + math.pi / 3)
                    # Draw strands
                    painter.drawLine(QPointF(x1a, y1), QPointF(x2a, y2))
                    painter.drawLine(QPointF(x1b, y1), QPointF(x2b, y2))
                    # Draw rungs
                    if i % 2 == 0:
                        painter.drawLine(QPointF(x1a, y1), QPointF(x1b, y1))

            elif elem['type'] == 'cell':
                # Cell with nucleus and organelles
                # Cell membrane (irregular oval)
                cell_color = QColor(100, 180, 100)
                cell_color.setAlphaF(elem['opacity'] * 0.4)
                painter.setBrush(cell_color)
                painter.drawEllipse(QRectF(-size*0.5, -size*0.35, size, size*0.7))
                # Nucleus
                nucleus_color = QColor(60, 100, 60)
                nucleus_color.setAlphaF(elem['opacity'] * 0.6)
                painter.setBrush(nucleus_color)
                painter.drawEllipse(QRectF(-size*0.15, -size*0.12, size*0.3, size*0.24))
                # Small organelles
                organelle_color = QColor(80, 150, 80)
                organelle_color.setAlphaF(elem['opacity'] * 0.5)
                painter.setBrush(organelle_color)
                for ox, oy in [(0.25, 0.1), (-0.3, -0.15), (0.2, -0.2), (-0.25, 0.12)]:
                    painter.drawEllipse(QRectF(size*ox, size*oy, size*0.08, size*0.06))

            elif elem['type'] == 'leaf':
                # Leaf shape
                leaf_color = QColor(80, 160, 80)
                leaf_color.setAlphaF(elem['opacity'] * 0.5)
                painter.setBrush(leaf_color)
                path = QPainterPath()
                path.moveTo(0, -size*0.5)
                path.cubicTo(size*0.4, -size*0.2, size*0.35, size*0.3, 0, size*0.5)
                path.cubicTo(-size*0.35, size*0.3, -size*0.4, -size*0.2, 0, -size*0.5)
                painter.drawPath(path)
                # Stem
                painter.setBrush(Qt.NoBrush)
                painter.drawLine(QPointF(0, size*0.5), QPointF(0, size*0.65))
                # Veins
                vein_pen = QPen(base_color)
                vein_pen.setWidthF(1)
                painter.setPen(vein_pen)
                painter.drawLine(QPointF(0, -size*0.4), QPointF(0, size*0.45))
                for vy in [-0.2, 0, 0.2]:
                    painter.drawLine(QPointF(0, size*vy), QPointF(size*0.2, size*(vy-0.1)))
                    painter.drawLine(QPointF(0, size*vy), QPointF(-size*0.2, size*(vy-0.1)))

            elif elem['type'] == 'microscope':
                # Simple microscope shape
                # Base
                painter.drawLine(QPointF(-size*0.3, size*0.4), QPointF(size*0.3, size*0.4))
                painter.drawRect(QRectF(-size*0.25, size*0.35, size*0.5, size*0.08))
                # Stage
                painter.drawRect(QRectF(-size*0.2, size*0.1, size*0.4, size*0.05))
                # Arm
                painter.drawLine(QPointF(size*0.15, size*0.35), QPointF(size*0.15, -size*0.1))
                painter.drawLine(QPointF(size*0.15, -size*0.1), QPointF(-size*0.1, -size*0.25))
                # Eyepiece
                painter.drawRect(QRectF(-size*0.15, -size*0.45, size*0.1, size*0.2))
                # Objective
                painter.drawRect(QRectF(-size*0.05, size*0.0, size*0.1, size*0.12))

            elif elem['type'] == 'bacteria':
                # Rod-shaped bacterium with flagella
                bact_color = QColor(120, 180, 120)
                bact_color.setAlphaF(elem['opacity'] * 0.6)
                painter.setBrush(bact_color)
                # Body (rounded rectangle)
                path = QPainterPath()
                path.addRoundedRect(QRectF(-size*0.35, -size*0.12, size*0.7, size*0.24), size*0.12, size*0.12)
                painter.drawPath(path)
                # Flagella
                painter.setBrush(Qt.NoBrush)
                flag_pen = QPen(base_color)
                flag_pen.setWidthF(1.5)
                painter.setPen(flag_pen)
                # Wavy flagella
                flag_path = QPainterPath()
                flag_path.moveTo(size*0.35, 0)
                for i in range(4):
                    flag_path.cubicTo(
                        size*(0.4 + i*0.08), size*0.08 * (1 if i % 2 == 0 else -1),
                        size*(0.45 + i*0.08), size*0.08 * (1 if i % 2 == 0 else -1),
                        size*(0.5 + i*0.08), 0
                    )
                painter.drawPath(flag_path)

            elif elem['type'] == 'petri':
                # Petri dish with colonies
                rim_color = QColor(60, 130, 60)
                rim_color.setAlphaF(elem['opacity'])

                # Dish background
                gradient = QLinearGradient(0, -size/2, 0, size/2)
                top_color = QColor(200, 230, 200)
                top_color.setAlphaF(elem['opacity'] * 0.7)
                bottom_color = QColor(150, 200, 150)
                bottom_color.setAlphaF(elem['opacity'] * 0.85)
                gradient.setColorAt(0, top_color)
                gradient.setColorAt(1, bottom_color)

                painter.setBrush(QBrush(gradient))
                petri_pen = QPen(rim_color)
                petri_pen.setWidthF(max(2, size / 25))
                painter.setPen(petri_pen)
                painter.drawEllipse(QRectF(-size/2, -size/2, size, size))

                # Colonies
                colony_color = QColor(220, 240, 200)
                painter.setPen(Qt.NoPen)
                for cx, cy, colony_size in elem.get('colonies', []):
                    c = QColor(colony_color)
                    c.setAlphaF(min(1.0, elem['opacity'] * 1.2))
                    painter.setBrush(c)
                    painter.drawEllipse(QRectF(cx - colony_size/2, cy - colony_size/2,
                                              colony_size, colony_size))

            painter.restore()


class EyeIconButton(QPushButton):
    """A button that draws an eye icon for password visibility toggle."""

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setFixedSize(30, 24)
        self.setCursor(Qt.PointingHandCursor)
        self.setStyleSheet("""
            QPushButton {
                background-color: transparent;
                border: none;
                padding: 0px;
                margin: 0px;
            }
        """)
        self._is_pressed = False
        self._is_hovered = False

    def enterEvent(self, event):
        """Track hover state."""
        self._is_hovered = True
        self.update()
        super().enterEvent(event)

    def leaveEvent(self, event):
        """Track hover state."""
        self._is_hovered = False
        self.update()
        super().leaveEvent(event)

    def mousePressEvent(self, event):
        """Track pressed state."""
        self._is_pressed = True
        self.update()
        super().mousePressEvent(event)

    def mouseReleaseEvent(self, event):
        """Track pressed state."""
        self._is_pressed = False
        self.update()
        super().mouseReleaseEvent(event)

    def paintEvent(self, event):
        """Draw the eye icon matching the provided design."""
        painter = QPainter(self)
        painter.setRenderHint(QPainter.Antialiasing)

        # Determine color based on state
        if self._is_pressed:
            color = QColor("#333")
        elif self._is_hovered:
            color = QColor("#555")
        else:
            color = QColor("#666")

        # Set up pen
        pen = QPen(color)
        pen.setWidthF(1.8)
        pen.setCapStyle(Qt.RoundCap)
        painter.setPen(pen)
        painter.setBrush(Qt.NoBrush)

        center_x = self.width() / 2
        center_y = self.height() / 2

        # Draw the circle (iris) - centered slightly below middle
        iris_radius = 5
        iris_center_y = center_y + 2
        painter.drawEllipse(QRectF(center_x - iris_radius, iris_center_y - iris_radius,
                                   iris_radius * 2, iris_radius * 2))

        # Draw the curved upper eyelid arc above the circle
        arc_rect = QRectF(center_x - 10, center_y - 8, 20, 16)
        # drawArc uses 1/16th of a degree, so 180 degrees = 180 * 16 = 2880
        # Start at 0 degrees (3 o'clock) and sweep 180 degrees counter-clockwise
        painter.drawArc(arc_rect, 0, 180 * 16)


class PasswordLineEdit(QLineEdit):
    """A password input field with an integrated eye icon to show the password."""

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setEchoMode(QLineEdit.Password)

        # Create eye button as a child of the line edit
        self.show_btn = EyeIconButton(self)
        self.show_btn.setToolTip("Hold to view password")

        # Connect mouse press/release events
        self.show_btn.pressed.connect(self._show_password)
        self.show_btn.released.connect(self._hide_password)

        # Add padding to the right of the line edit to make room for the button
        self.setStyleSheet("QLineEdit { padding-right: 35px; }")

    def resizeEvent(self, event):
        """Position the button on the right side when the widget is resized."""
        super().resizeEvent(event)
        button_height = self.show_btn.height()
        frame_width = self.style().pixelMetric(QStyle.PM_DefaultFrameWidth)
        self.show_btn.move(
            self.width() - self.show_btn.width() - frame_width - 5,
            (self.height() - button_height) // 2
        )

    def _show_password(self):
        """Show password when button is pressed."""
        self.setEchoMode(QLineEdit.Normal)

    def _hide_password(self):
        """Hide password when button is released."""
        self.setEchoMode(QLineEdit.Password)


class ToggleSwitch(QWidget):
    """An iOS-style sliding toggle switch widget."""

    toggled = Signal(bool)  # Emitted when the switch state changes

    def __init__(self, parent=None, checked=True):
        super().__init__(parent)
        self._checked = checked
        self._track_color_on = QColor(52, 152, 219)   # Blue when ON
        self._track_color_off = QColor(180, 180, 180)  # Gray when OFF
        self._handle_color = QColor(255, 255, 255)     # White handle
        self._handle_position = 1.0 if checked else 0.0
        self._animation = None

        # Set fixed size for the toggle
        self.setFixedSize(50, 26)
        self.setCursor(Qt.PointingHandCursor)

    def isChecked(self):
        return self._checked

    def setChecked(self, checked, animate=True):
        if self._checked == checked:
            return
        self._checked = checked

        if animate:
            # Animate the handle position
            self._animation = QPropertyAnimation(self, b"handlePosition")
            self._animation.setDuration(150)
            self._animation.setStartValue(self._handle_position)
            self._animation.setEndValue(1.0 if checked else 0.0)
            self._animation.setEasingCurve(QEasingCurve.InOutQuad)
            self._animation.start()
        else:
            self._handle_position = 1.0 if checked else 0.0
            self.update()

    def get_handle_position(self):
        return self._handle_position

    def set_handle_position(self, pos):
        self._handle_position = pos
        self.update()

    handlePosition = Property(float, get_handle_position, set_handle_position)

    def mousePressEvent(self, event):
        if event.button() == Qt.LeftButton:
            self._checked = not self._checked

            # Animate the toggle
            self._animation = QPropertyAnimation(self, b"handlePosition")
            self._animation.setDuration(150)
            self._animation.setStartValue(self._handle_position)
            self._animation.setEndValue(1.0 if self._checked else 0.0)
            self._animation.setEasingCurve(QEasingCurve.InOutQuad)
            self._animation.start()

            self.toggled.emit(self._checked)
        super().mousePressEvent(event)

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.Antialiasing)

        w = self.width()
        h = self.height()

        # Calculate track dimensions
        track_height = h - 2
        track_radius = track_height / 2

        # Interpolate track color based on handle position
        t = self._handle_position
        r = int(self._track_color_off.red() + t * (self._track_color_on.red() - self._track_color_off.red()))
        g = int(self._track_color_off.green() + t * (self._track_color_on.green() - self._track_color_off.green()))
        b = int(self._track_color_off.blue() + t * (self._track_color_on.blue() - self._track_color_off.blue()))
        track_color = QColor(r, g, b)

        # Draw track (rounded rectangle)
        painter.setPen(Qt.NoPen)
        painter.setBrush(track_color)
        painter.drawRoundedRect(1, 1, w - 2, track_height, track_radius, track_radius)

        # Calculate handle position
        handle_diameter = h - 6
        handle_x_min = 3
        handle_x_max = w - handle_diameter - 3
        handle_x = handle_x_min + self._handle_position * (handle_x_max - handle_x_min)
        handle_y = (h - handle_diameter) / 2

        # Draw handle shadow
        shadow_color = QColor(0, 0, 0, 30)
        painter.setBrush(shadow_color)
        painter.drawEllipse(QRectF(handle_x + 1, handle_y + 1, handle_diameter, handle_diameter))

        # Draw handle
        painter.setBrush(self._handle_color)
        painter.drawEllipse(QRectF(handle_x, handle_y, handle_diameter, handle_diameter))

        painter.end()


class PasswordSetupDialog(QDialog):
    """Dialog for setting up a new password (first-time users)."""

    # Predefined security questions
    SECURITY_QUESTIONS = [
        "What is your mother's maiden name?",
        "What was the name of your first pet?",
        "What city were you born in?",
        "What is your favorite book?",
        "What was your childhood nickname?",
        "What is the name of your favorite teacher?",
        "What was the make of your first car?",
        "What is your favorite food?",
        "Custom question...",
    ]

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setWindowTitle("Set Up Journal Password")
        self.setModal(True)
        self.setFixedWidth(520)

        layout = QVBoxLayout(self)

        # Header
        header = QLabel("Welcome to your Chemistry Journal")
        header_font = QFont()
        header_font.setPointSize(12)
        header_font.setBold(True)
        header.setFont(header_font)
        header.setAlignment(Qt.AlignCenter)
        layout.addWidget(header)

        layout.addSpacing(10)

        # Instructions
        instructions = QLabel(
            "Please set a password to protect your journal contents.\n"
            "This password will be required every time you open the journal."
        )
        instructions.setWordWrap(True)
        layout.addWidget(instructions)

        layout.addSpacing(10)

        # Password fields
        form = QFormLayout()

        self.password_input = PasswordLineEdit()
        self.password_input.setPlaceholderText("Enter password")
        form.addRow("Password:", self.password_input)

        self.confirm_input = PasswordLineEdit()
        self.confirm_input.setPlaceholderText("Confirm password")
        form.addRow("Confirm:", self.confirm_input)

        layout.addLayout(form)

        layout.addSpacing(10)

        # Security questions section
        security_label = QLabel("Security Questions (for password recovery):")
        security_label_font = QFont()
        security_label_font.setBold(True)
        security_label.setFont(security_label_font)
        layout.addWidget(security_label)

        layout.addSpacing(5)

        # Question 1
        q1_label = QLabel("Question 1:")
        layout.addWidget(q1_label)
        self.question1_combo = QComboBox()
        self.question1_combo.addItems(self.SECURITY_QUESTIONS)
        self.question1_combo.currentIndexChanged.connect(self._on_question1_changed)
        layout.addWidget(self.question1_combo)

        # Custom question 1 input (hidden by default)
        self.custom_question1_input = QLineEdit()
        self.custom_question1_input.setPlaceholderText("Type your custom question here")
        self.custom_question1_input.hide()
        layout.addWidget(self.custom_question1_input)

        self.answer1_input = QLineEdit()
        self.answer1_input.setPlaceholderText("Your answer")
        layout.addWidget(self.answer1_input)

        layout.addSpacing(5)

        # Question 2
        q2_label = QLabel("Question 2:")
        layout.addWidget(q2_label)
        self.question2_combo = QComboBox()
        self.question2_combo.addItems(self.SECURITY_QUESTIONS)
        self.question2_combo.setCurrentIndex(1)  # Default to different question
        self.question2_combo.currentIndexChanged.connect(self._on_question2_changed)
        layout.addWidget(self.question2_combo)

        # Custom question 2 input (hidden by default)
        self.custom_question2_input = QLineEdit()
        self.custom_question2_input.setPlaceholderText("Type your custom question here")
        self.custom_question2_input.hide()
        layout.addWidget(self.custom_question2_input)

        self.answer2_input = QLineEdit()
        self.answer2_input.setPlaceholderText("Your answer")
        layout.addWidget(self.answer2_input)

        # Error label
        self.error_label = QLabel("")
        self.error_label.setStyleSheet("color: red;")
        self.error_label.setWordWrap(True)
        layout.addWidget(self.error_label)

        # Buttons
        button_box = QDialogButtonBox(QDialogButtonBox.Ok | QDialogButtonBox.Cancel)
        button_box.accepted.connect(self._on_ok)
        button_box.rejected.connect(self.reject)
        layout.addWidget(button_box)

        self.password_input.setFocus()

    def _on_question1_changed(self, index):
        """Show/hide custom question input for question 1."""
        if self.question1_combo.currentText() == "Custom question...":
            self.custom_question1_input.show()
        else:
            self.custom_question1_input.hide()

    def _on_question2_changed(self, index):
        """Show/hide custom question input for question 2."""
        if self.question2_combo.currentText() == "Custom question...":
            self.custom_question2_input.show()
        else:
            self.custom_question2_input.hide()

    def _on_ok(self):
        password = self.password_input.text()
        confirm = self.confirm_input.text()
        answer1 = self.answer1_input.text().strip()
        answer2 = self.answer2_input.text().strip()

        if not password:
            self.error_label.setText("Please enter a password.")
            return

        if len(password) < 4:
            self.error_label.setText("Password must be at least 4 characters long.")
            return

        if password != confirm:
            self.error_label.setText("Passwords do not match.")
            return

        # Check custom question 1
        if self.question1_combo.currentText() == "Custom question...":
            custom_q1 = self.custom_question1_input.text().strip()
            if not custom_q1:
                self.error_label.setText("Please enter your custom question for Question 1.")
                return

        # Check custom question 2
        if self.question2_combo.currentText() == "Custom question...":
            custom_q2 = self.custom_question2_input.text().strip()
            if not custom_q2:
                self.error_label.setText("Please enter your custom question for Question 2.")
                return

        if not answer1 or not answer2:
            self.error_label.setText("Please answer both security questions.")
            return

        # Get actual question texts
        q1_text = self._get_question_text(1)
        q2_text = self._get_question_text(2)

        if q1_text == q2_text:
            self.error_label.setText("Please use two different security questions.")
            return

        self.accept()

    def _get_question_text(self, question_num):
        """Get the actual question text (handling custom questions)."""
        if question_num == 1:
            if self.question1_combo.currentText() == "Custom question...":
                return self.custom_question1_input.text().strip()
            else:
                return self.question1_combo.currentText()
        else:  # question_num == 2
            if self.question2_combo.currentText() == "Custom question...":
                return self.custom_question2_input.text().strip()
            else:
                return self.question2_combo.currentText()

    def get_password(self):
        """Return the entered password."""
        return self.password_input.text()

    def get_security_questions(self):
        """Return the security questions and answers as a list of tuples."""
        return [
            (self._get_question_text(1), self.answer1_input.text().strip()),
            (self._get_question_text(2), self.answer2_input.text().strip())
        ]


class PasswordEntryDialog(QDialog):
    """Dialog for entering password to access the journal."""

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setWindowTitle("Enter Journal Password")
        self.setModal(True)
        self.setFixedSize(450, 320)
        self._reset_requested = False
        self._forgot_password_requested = False

        # Load background image
        self._bg_pixmap = None
        bg_path = os.path.join(os.path.dirname(__file__), "login_bg.png")
        if os.path.exists(bg_path):
            self._bg_pixmap = QPixmap(bg_path)

        layout = QVBoxLayout(self)
        layout.setContentsMargins(30, 30, 30, 30)

        # Header
        header = QLabel("Chem. Biochem. J")
        header_font = QFont()
        header_font.setPointSize(18)
        header_font.setBold(True)
        header.setFont(header_font)
        header.setAlignment(Qt.AlignCenter)
        header.setStyleSheet("color: white; background: transparent;")
        layout.addWidget(header)

        layout.addSpacing(15)

        # Instructions
        instructions = QLabel("Please enter your password to access the journal.")
        instructions.setAlignment(Qt.AlignCenter)
        instructions.setStyleSheet("color: white; background: transparent;")
        layout.addWidget(instructions)

        layout.addSpacing(15)

        # Password field with eye icon
        password_form = QFormLayout()
        password_label = QLabel("Password:")
        password_label.setStyleSheet("color: white; background: transparent;")
        self.password_input = PasswordLineEdit()
        self.password_input.setPlaceholderText("Enter password")
        self.password_input.setStyleSheet("background-color: white; color: black; border-radius: 4px; padding: 6px;")
        self.password_input.returnPressed.connect(self._on_ok)
        password_form.addRow(password_label, self.password_input)
        layout.addLayout(password_form)

        # Error label
        self.error_label = QLabel("")
        self.error_label.setStyleSheet("color: #ff6666; background: transparent;")
        self.error_label.setWordWrap(True)
        layout.addWidget(self.error_label)

        layout.addSpacing(10)

        # Buttons
        button_box = QDialogButtonBox(QDialogButtonBox.Ok | QDialogButtonBox.Cancel)
        button_box.accepted.connect(self._on_ok)
        button_box.rejected.connect(self.reject)
        button_box.setStyleSheet("""
            QPushButton {
                background-color: rgba(255, 255, 255, 200);
                color: black;
                border: none;
                border-radius: 4px;
                padding: 8px 20px;
                font-weight: bold;
            }
            QPushButton:hover {
                background-color: rgba(255, 255, 255, 255);
            }
        """)
        layout.addWidget(button_box)

        layout.addSpacing(15)

        # Links (light colored for visibility on background)
        # "First Time User?" link
        reset_label = QLabel('<a href="#reset" style="color: #aaddff;">First Time User?</a>')
        reset_label.setAlignment(Qt.AlignCenter)
        reset_label.setToolTip("Click here to reset the journal (deletes all content)")
        reset_label.linkActivated.connect(self._on_reset_clicked)
        reset_label.setStyleSheet("background: transparent;")
        layout.addWidget(reset_label)

        # "Forgot Your Password?" link
        forgot_label = QLabel('<a href="#forgot" style="color: #aaddff;">Forgot Your Password?</a>')
        forgot_label.setAlignment(Qt.AlignCenter)
        forgot_label.setToolTip("Click here to reset your password using security questions")
        forgot_label.linkActivated.connect(self._on_forgot_password_clicked)
        forgot_label.setStyleSheet("background: transparent;")
        layout.addWidget(forgot_label)

        self.password_input.setFocus()

    def paintEvent(self, event):
        """Paint the background image with semi-transparent overlay for readability."""
        painter = QPainter(self)
        if self._bg_pixmap and not self._bg_pixmap.isNull():
            # Scale to fill the dialog
            scaled = self._bg_pixmap.scaled(
                self.size(),
                Qt.KeepAspectRatioByExpanding,
                Qt.SmoothTransformation
            )
            # Center the image
            x = (self.width() - scaled.width()) // 2
            y = (self.height() - scaled.height()) // 2
            painter.drawPixmap(x, y, scaled)
            # Add semi-transparent dark overlay for better text readability
            painter.fillRect(self.rect(), QColor(0, 0, 0, 120))
        else:
            # Fallback gradient if no image
            gradient = QLinearGradient(0, 0, self.width(), self.height())
            gradient.setColorAt(0, QColor(30, 60, 114))
            gradient.setColorAt(1, QColor(42, 82, 152))
            painter.fillRect(self.rect(), gradient)
        painter.end()

    def _on_ok(self):
        # Just accept - verification happens in main()
        self.accept()

    def _on_reset_clicked(self):
        """Handle the 'First Time User?' link click."""
        self._reset_requested = True
        self.accept()

    def _on_forgot_password_clicked(self):
        """Handle the 'Forgot Your Password?' link click."""
        self._forgot_password_requested = True
        self.accept()

    def get_password(self):
        """Return the entered password."""
        return self.password_input.text()

    def is_reset_requested(self):
        """Check if user requested a journal reset."""
        return self._reset_requested

    def is_forgot_password_requested(self):
        """Check if user requested password recovery."""
        return self._forgot_password_requested


class ForgotPasswordDialog(QDialog):
    """Dialog for password recovery using security questions."""

    def __init__(self, db, parent=None):
        super().__init__(parent)
        self.db = db
        self.setWindowTitle("Forgot Your Password")
        self.setModal(True)
        self.setFixedWidth(500)

        layout = QVBoxLayout(self)

        # Header
        header = QLabel("Password Recovery")
        header_font = QFont()
        header_font.setPointSize(12)
        header_font.setBold(True)
        header.setFont(header_font)
        header.setAlignment(Qt.AlignCenter)
        layout.addWidget(header)

        layout.addSpacing(10)

        # Instructions
        instructions = QLabel(
            "Please answer the security questions to reset your password.\n"
            "Answers are not case-sensitive."
        )
        instructions.setWordWrap(True)
        instructions.setAlignment(Qt.AlignCenter)
        layout.addWidget(instructions)

        layout.addSpacing(10)

        # Get security questions from database
        questions = self.db.get_security_questions()

        if len(questions) < 2:
            error_label = QLabel("No security questions found. Cannot recover password.")
            error_label.setStyleSheet("color: red;")
            error_label.setAlignment(Qt.AlignCenter)
            layout.addWidget(error_label)

            close_btn = QPushButton("Close")
            close_btn.clicked.connect(self.reject)
            layout.addWidget(close_btn)
            return

        # Store question IDs for verification
        self.question_ids = [q["id"] for q in questions]

        # Question 1
        q1_label = QLabel(f"Question 1: {questions[0]['question_text']}")
        q1_label.setWordWrap(True)
        layout.addWidget(q1_label)
        self.answer1_input = QLineEdit()
        self.answer1_input.setPlaceholderText("Your answer")
        layout.addWidget(self.answer1_input)

        layout.addSpacing(5)

        # Question 2
        q2_label = QLabel(f"Question 2: {questions[1]['question_text']}")
        q2_label.setWordWrap(True)
        layout.addWidget(q2_label)
        self.answer2_input = QLineEdit()
        self.answer2_input.setPlaceholderText("Your answer")
        layout.addWidget(self.answer2_input)

        layout.addSpacing(10)

        # Error label
        self.error_label = QLabel("")
        self.error_label.setStyleSheet("color: red;")
        self.error_label.setWordWrap(True)
        layout.addWidget(self.error_label)

        # Buttons
        button_box = QDialogButtonBox(QDialogButtonBox.Ok | QDialogButtonBox.Cancel)
        button_box.accepted.connect(self._on_verify)
        button_box.rejected.connect(self.reject)
        layout.addWidget(button_box)

        self.answer1_input.setFocus()

    def _on_verify(self):
        """Verify the answers and allow password reset if correct."""
        answer1 = self.answer1_input.text().strip()
        answer2 = self.answer2_input.text().strip()

        if not answer1 or not answer2:
            self.error_label.setText("Please answer both questions.")
            return

        # Verify answers
        answers = [
            (self.question_ids[0], answer1),
            (self.question_ids[1], answer2)
        ]

        if self.db.verify_security_answers(answers):
            self.accept()
        else:
            self.error_label.setText("Incorrect answers. Please try again.")


class MainWindow(QMainWindow):
    BIN_MARKER = "__BIN__"

    def __init__(self, db: Database, paths: DbPaths):
        super().__init__()
        self.db = db
        self.paths = paths

        self.setWindowTitle(APP_NAME)
        self.resize(1450, 920)

        self.current_project_id = None
        self.current_experiment_id = None
        self.current_experiment_kind = "chemistry"
        self.show_bin = False
        self.exp_sort_ascending = True
        self.comp_sort_ascending = True

        self._exp_save_guard = False
        self._components_loading = False
        self._unit_append_guard = False

        self._reagent_save_guard = False
        self.current_reagent_id = None
        self._reagent_names_cache = []

        self.current_report_id = None

        # MSDS viewer state
        self.msds_current_page = 0
        self.msds_page_count = 0

        self.current_compound_id = None
        self._compound_save_guard = False

        # Initialize settings early (needed for tab order restore)
        self._settings = QSettings("ChemJournal", "ChemistryExperimentalsJournal")

        # Create main container with decorative backgrounds
        main_container = QWidget()
        main_container.setObjectName("main_container")

        # Create two background widgets for crossfade effect
        self.bg_chemistry = DecorativeBackgroundWidget(main_container, mode="chemistry")
        self.bg_biology = DecorativeBackgroundWidget(main_container, mode="biology")
        self.bg_biology.set_opacity(0.0)  # Start with biology hidden

        # Current background mode tracking
        self._current_bg_mode = "chemistry"

        # Week Plan full-width state
        self._weekplan_is_fullwidth = False
        self._normal_splitter_sizes = None

        splitter = QSplitter(Qt.Horizontal)
        splitter.setChildrenCollapsible(False)
        self.left_tabs = self._build_left_vertical_tabs()
        splitter.addWidget(self.left_tabs)
        splitter.addWidget(self._build_right_side())
        splitter.setStretchFactor(0, 1)
        splitter.setStretchFactor(1, 3)
        # Make the splitter handle transparent with subtle border
        splitter.setHandleWidth(6)
        splitter.setStyleSheet("""
            QSplitter {
                background-color: transparent;
            }
            QSplitter::handle:horizontal {
                background-color: rgba(150, 150, 150, 100);
                border: 1px solid rgba(100, 100, 100, 80);
            }
            QSplitter::handle:horizontal:hover {
                background-color: rgba(120, 120, 120, 150);
            }
        """)
        self.main_splitter = splitter  # Store reference for initial sizing

        # Layout for main container - background behind splitter
        container_layout = QVBoxLayout(main_container)
        container_layout.setContentsMargins(0, 0, 0, 0)
        container_layout.setSpacing(0)
        container_layout.addWidget(splitter)

        # Position backgrounds to fill container
        def resize_backgrounds(event=None):
            self.bg_chemistry.setGeometry(0, 0, main_container.width(), main_container.height())
            self.bg_biology.setGeometry(0, 0, main_container.width(), main_container.height())
            self.bg_chemistry.lower()
            self.bg_biology.lower()

        main_container.resizeEvent = lambda e: resize_backgrounds(e)
        self._main_container = main_container

        self.setCentralWidget(main_container)

        # Initialize autolock timer BEFORE creating menu bar
        self.autolock_timer = QTimer(self)
        self.autolock_timer.timeout.connect(self._trigger_autolock)
        self.autolock_minutes = 0  # 0 = disabled

        # Install event filter to track user activity
        QApplication.instance().installEventFilter(self)

        # Install native event filter to detect sleep/resume for autolock
        self._power_event_filter = PowerEventFilter(self)
        QApplication.instance().installNativeEventFilter(self._power_event_filter)

        # Create menu bar (needs autolock_timer to be initialized first)
        self._create_menu_bar()

        self._load_projects()
        # Restore window and last-opened project
        try:
            geom = self._settings.value("main/geometry")
            if geom is not None:
                self.restoreGeometry(geom)
            winstate = self._settings.value("main/windowState")
            if winstate is not None:
                self.restoreState(winstate)
            # Restore splitter sizes
            splitter_sizes = self._settings.value("main/splitter_sizes")
            if splitter_sizes is not None:
                # Convert to list of ints if needed
                sizes = [int(s) for s in splitter_sizes]
                self.main_splitter.setSizes(sizes)
        except Exception:
            pass

        try:
            last_pid = self._settings.value("projects/last_project_id", None)
            if last_pid is not None and self.project_dropdown.count():
                for i in range(self.project_dropdown.count()):
                    if int(self.project_dropdown.itemData(i)) == int(last_pid):
                        self.project_dropdown.setCurrentIndex(i)
                        break
        except Exception:
            pass

        # Restore last experiment
        try:
            last_exp_id = self._settings.value("experiments/last_experiment_id", None)
            if last_exp_id is not None:
                self._pending_experiment_restore = int(last_exp_id)
            else:
                self._pending_experiment_restore = None
        except Exception:
            self._pending_experiment_restore = None

        # Restore last reagent
        try:
            last_reagent_id = self._settings.value("reagents/last_reagent_id", None)
            if last_reagent_id is not None:
                self._pending_reagent_restore = int(last_reagent_id)
            else:
                self._pending_reagent_restore = None
        except Exception:
            self._pending_reagent_restore = None

        # Restore last compound
        try:
            last_compound_id = self._settings.value("compounds/last_compound_id", None)
            if last_compound_id is not None:
                self._pending_compound_restore = int(last_compound_id)
            else:
                self._pending_compound_restore = None
        except Exception:
            self._pending_compound_restore = None

        # Restore left tabs index (Projects/Reagents/Compounds) - DISABLED due to sync issues
        # The right_stack and left_tabs were getting out of sync on startup
        # self._pending_left_tab_restore = None
        # try:
        #     left_tab_idx = self._settings.value("tabs/left_tab_index", 0)
        #     if left_tab_idx is not None:
        #         self._pending_left_tab_restore = int(left_tab_idx)
        # except Exception:
        #     pass

        # Restore right tabs index (Experimental/Raw Data/References/etc) - DEFERRED
        self._pending_right_tab_restore = None
        try:
            right_tab_idx = self._settings.value("tabs/right_tab_index", 0)
            if right_tab_idx is not None:
                self._pending_right_tab_restore = int(right_tab_idx)
        except Exception:
            pass

        # Global undo: Ctrl+Z applies undo() to the focused widget, if available.
        undo_act = QAction("Undo", self)
        undo_act.setShortcut(QKeySequence.Undo)
        undo_act.triggered.connect(self._global_undo)
        self.addAction(undo_act)

        self._refresh_experiment_list()
        self._load_reagents()
        self._load_compounds()

        # Now restore tab positions after everything is loaded
        # Left tab restoration disabled - always start on Projects
        # try:
        #     if self._pending_left_tab_restore is not None:
        #         self.left_tabs.setCurrentIndex(self._pending_left_tab_restore)
        # except Exception:
        #     pass
        try:
            if self._pending_right_tab_restore is not None:
                self.tabs.setCurrentIndex(self._pending_right_tab_restore)
        except Exception:
            pass

        # IMPORTANT: Ensure we're on Projects view and right_stack shows experiments panel
        # This must happen AFTER _load_compounds() which triggers compound selection
        # and sets right_stack to index 3 (Compounds)
        self._select_left_tab(self.left_projects_tab)
        self.right_stack.setCurrentIndex(1)  # Projects/Experiments right panel

    def _create_menu_bar(self):
        """Create the application menu bar."""
        menu_bar = self.menuBar()

        # File menu
        file_menu = menu_bar.addMenu("&File")

        # Backup action
        backup_action = QAction("&Backup Journal...", self)
        backup_action.setStatusTip("Create a backup of all journal data")
        backup_action.triggered.connect(self._backup_journal)
        file_menu.addAction(backup_action)

        # Restore action
        restore_action = QAction("&Restore from Backup...", self)
        restore_action.setStatusTip("Restore journal data from a backup file")
        restore_action.triggered.connect(self._restore_journal)
        file_menu.addAction(restore_action)

        # Auto-backup settings
        auto_backup_action = QAction("Auto-Backup &Settings...", self)
        auto_backup_action.setStatusTip("Configure automatic journal backups")
        auto_backup_action.triggered.connect(self._show_auto_backup_settings)
        file_menu.addAction(auto_backup_action)

        file_menu.addSeparator()

        # Change password action
        change_password_action = QAction("Change &Password...", self)
        change_password_action.setStatusTip("Change the journal password")
        change_password_action.triggered.connect(self._change_password)
        file_menu.addAction(change_password_action)

        # Edit menu
        edit_menu = menu_bar.addMenu("&Edit")

        # Autolock submenu
        autolock_menu = edit_menu.addMenu("&Autolock")

        # Autolock options
        self.autolock_disabled_action = QAction("Disabled", self, checkable=True)
        self.autolock_disabled_action.triggered.connect(lambda: self._set_autolock_time(0))
        autolock_menu.addAction(self.autolock_disabled_action)

        autolock_menu.addSeparator()

        self.autolock_5min_action = QAction("5 minutes", self, checkable=True)
        self.autolock_5min_action.triggered.connect(lambda: self._set_autolock_time(5))
        autolock_menu.addAction(self.autolock_5min_action)

        self.autolock_10min_action = QAction("10 minutes", self, checkable=True)
        self.autolock_10min_action.triggered.connect(lambda: self._set_autolock_time(10))
        autolock_menu.addAction(self.autolock_10min_action)

        self.autolock_15min_action = QAction("15 minutes", self, checkable=True)
        self.autolock_15min_action.triggered.connect(lambda: self._set_autolock_time(15))
        autolock_menu.addAction(self.autolock_15min_action)

        self.autolock_30min_action = QAction("30 minutes", self, checkable=True)
        self.autolock_30min_action.triggered.connect(lambda: self._set_autolock_time(30))
        autolock_menu.addAction(self.autolock_30min_action)

        self.autolock_60min_action = QAction("60 minutes", self, checkable=True)
        self.autolock_60min_action.triggered.connect(lambda: self._set_autolock_time(60))
        autolock_menu.addAction(self.autolock_60min_action)

        # Load saved autolock setting
        self._load_autolock_setting()

        # View menu
        view_menu = menu_bar.addMenu("&View")

        # Toggle decorative background
        self.toggle_background_action = QAction("Show Decorative Background", self, checkable=True)
        self.toggle_background_action.setChecked(True)  # Default is on
        self.toggle_background_action.setStatusTip("Toggle the colorful decorative background")
        self.toggle_background_action.triggered.connect(self._toggle_decorative_background)
        view_menu.addAction(self.toggle_background_action)

        # Create a toolbar for the toggle switch (more reliable than menu bar corner widget)
        toggle_toolbar = QToolBar("Background Toggle", self)
        toggle_toolbar.setMovable(False)
        toggle_toolbar.setFloatable(False)
        toggle_toolbar.setContextMenuPolicy(Qt.PreventContextMenu)
        toggle_toolbar.setStyleSheet("""
            QToolBar {
                border: none;
                background: transparent;
                spacing: 0px;
            }
        """)

        # Add spacer to push toggle to the right
        spacer = QWidget()
        spacer.setSizePolicy(QSizePolicy.Expanding, QSizePolicy.Preferred)
        toggle_toolbar.addWidget(spacer)

        # Load saved background preference for initial state
        initial_bg_state = self._settings.value("view/show_decorative_background", True, type=bool)
        self.bg_toggle_switch = ToggleSwitch(checked=initial_bg_state)
        self.bg_toggle_switch.setToolTip("Toggle colorful background on/off")
        self.bg_toggle_switch.toggled.connect(self._on_bg_toggle_changed)
        toggle_toolbar.addWidget(self.bg_toggle_switch)

        # Add toolbar to the top of the window
        self.addToolBar(Qt.TopToolBarArea, toggle_toolbar)

        # Load saved background setting
        self._load_background_setting()

    def eventFilter(self, obj, event):
        """Handle drag-and-drop events for reports list and track user activity for autolock."""
        from PySide6.QtCore import QEvent
        from PySide6.QtGui import QDragEnterEvent, QDropEvent

        # Track user activity for autolock (mouse movement, clicks, key presses)
        if event.type() in (QEvent.MouseMove, QEvent.MouseButtonPress, QEvent.KeyPress):
            self._reset_autolock_timer()

        # Handle reagent autocomplete and font consistency in results_edit
        if obj == getattr(self, "results_edit", None) and event.type() == QEvent.KeyPress:
            key = event.key()

            # --- Reagent autocomplete popup is active ---
            if getattr(self, '_reagent_popup_active', False):
                if key in (Qt.Key_Return, Qt.Key_Enter):
                    row_idx = self._reagent_popup.get_selected_row()
                    if row_idx is not None:
                        self._on_reagent_autocomplete_selected(row_idx)
                    else:
                        self._dismiss_reagent_popup()
                    return True
                elif key == Qt.Key_Escape:
                    self._dismiss_reagent_popup()
                    return True
                elif key == Qt.Key_Up:
                    self._reagent_popup.select_previous()
                    return True
                elif key == Qt.Key_Down:
                    self._reagent_popup.select_next()
                    return True
                elif key == Qt.Key_Backspace:
                    if self._reagent_filter_text:
                        self._reagent_filter_text = self._reagent_filter_text[:-1]
                        self._reagent_popup.update_filter(self._reagent_filter_text)
                        # Manually delete the last char from the editor
                        cursor = self.results_edit.textCursor()
                        cursor.deletePreviousChar()
                        self.results_edit.setTextCursor(cursor)
                    else:
                        self._dismiss_reagent_popup()
                    return True
                elif event.text() and event.text().isprintable():
                    self._reagent_filter_text += event.text()
                    self._reagent_popup.update_filter(self._reagent_filter_text)
                    if self._reagent_popup.count() == 0:
                        self._reagent_filter_text = self._reagent_filter_text[:-1]
                        self._dismiss_reagent_popup()
                        return True
                    # Manually insert the char so the popup isn't auto-hidden
                    cursor = self.results_edit.textCursor()
                    cursor.insertText(event.text())
                    self.results_edit.setTextCursor(cursor)
                    return True

            # --- Trigger: '?' typed while popup is not active ---
            elif event.text() == "?":
                if self._try_show_reagent_popup():
                    return True  # consume the '?', don't insert it

            # Font size consistency on Enter
            if key in (Qt.Key_Return, Qt.Key_Enter):
                # Get the current font size from the combo box
                try:
                    current_size = int(self.results_font_size_combo.currentText())
                except ValueError:
                    current_size = 12  # Default
                # Schedule the font size to be applied after the new line is created
                from PySide6.QtCore import QTimer
                QTimer.singleShot(0, lambda: self._apply_font_size_to_current_line(current_size))

        if obj == getattr(self, "report_list", None):
            if event.type() == QEvent.DragEnter:
                if event.mimeData().hasUrls():
                    # Check if any URL is a PowerPoint file
                    for url in event.mimeData().urls():
                        if url.isLocalFile():
                            path = url.toLocalFile().lower()
                            if path.endswith(".pptx") or path.endswith(".ppt"):
                                event.acceptProposedAction()
                                return True
                return False
            elif event.type() == QEvent.Drop:
                for url in event.mimeData().urls():
                    if url.isLocalFile():
                        path = url.toLocalFile()
                        if path.lower().endswith(".pptx") or path.lower().endswith(".ppt"):
                            self._add_report_with_file(path)
                            return True
                return False
        return super().eventFilter(obj, event)

    # ---------- Left: vertical tabs ----------
    def _build_left_vertical_tabs(self) -> QWidget:
        tabs = QTabWidget()
        tabs.setTabPosition(QTabWidget.West)
        tabs.setMovable(True)  # Allow user to reorder tabs
        # Set minimum width to prevent button text from being cut off
        tabs.setMinimumWidth(430)
        # Disable hover highlight on vertical tab bar
        tabs.setStyleSheet("""
            QTabBar::tab:hover:!selected {
                background-color: none;
            }
        """)

        # Create tab widgets
        self.left_reports_tab = QWidget()
        self.left_projects_tab = QWidget()
        self.left_reagents_tab = QWidget()
        self.left_compounds_tab = QWidget()
        self.left_weekplan_tab = QWidget()

        # Define default tab order - can be customized by user
        self._left_tab_widgets = {
            "Progress Reports": self.left_reports_tab,
            "Projects": self.left_projects_tab,
            "Reagents": self.left_reagents_tab,
            "Compounds": self.left_compounds_tab,
            "Week Plan": self.left_weekplan_tab,
        }
        self._default_left_tab_order = ["Progress Reports", "Projects", "Reagents", "Compounds", "Week Plan"]

        # Restore saved tab order or use default
        saved_order = self._settings.value("tabs/left_tab_order", None)
        if saved_order and isinstance(saved_order, list):
            # Add any new tabs not in saved order (e.g. after update)
            for name in self._default_left_tab_order:
                if name not in saved_order:
                    saved_order.append(name)
            # Remove any stale tab names no longer in the app
            tab_order = [n for n in saved_order if n in self._left_tab_widgets]
        else:
            tab_order = self._default_left_tab_order

        # Add tabs in the saved/default order
        for tab_name in tab_order:
            if tab_name in self._left_tab_widgets:
                tabs.addTab(self._left_tab_widgets[tab_name], tab_name)

        # Build the content for each tab
        self._build_reports_left_panel(self.left_reports_tab)
        self._build_projects_left_panel(self.left_projects_tab)
        self._build_reagents_left_panel(self.left_reagents_tab)
        self._build_compounds_left_panel(self.left_compounds_tab)
        self._build_weekplan_left_panel(self.left_weekplan_tab)

        tabs.currentChanged.connect(self._on_left_tab_changed)
        tabs.tabBar().tabMoved.connect(self._on_left_tab_moved)

        return tabs

    def _on_left_tab_moved(self, _from_index: int, _to_index: int):
        """Save the new tab order when user moves a tab."""
        tab_order = []
        for i in range(self.left_tabs.count()):
            tab_order.append(self.left_tabs.tabText(i))
        self._settings.setValue("tabs/left_tab_order", tab_order)

    def _select_left_tab(self, tab_widget: QWidget):
        """Select a left tab by its widget (handles movable tabs)."""
        for i in range(self.left_tabs.count()):
            if self.left_tabs.widget(i) == tab_widget:
                self.left_tabs.setCurrentIndex(i)
                return

    def _on_left_tab_changed(self, index: int):
        if not hasattr(self, "right_stack"):
            return
        # Map current tab widget to the correct right_stack index
        # right_stack order is fixed: [Reports=0, Projects=1, Reagents=2, Compounds=3, WeekPlan=4]
        current_widget = self.left_tabs.widget(index)
        right_index_map = {
            self.left_reports_tab: 0,
            self.left_projects_tab: 1,
            self.left_reagents_tab: 2,
            self.left_compounds_tab: 3,
            self.left_weekplan_tab: 4,
        }
        right_index = right_index_map.get(current_widget, index)
        is_weekplan = (current_widget == self.left_weekplan_tab)

        # Detect Week Plan transitions (entering or leaving full-width view)
        _weekplan_transition = False
        _entering_weekplan = False
        if is_weekplan and not self._weekplan_is_fullwidth:
            _weekplan_transition = True
            _entering_weekplan = True
        elif not is_weekplan and self._weekplan_is_fullwidth:
            _weekplan_transition = True

        # For non-weekplan transitions, adjust margins now;
        # for weekplan transitions, margins are adjusted inside the overlay
        if not _weekplan_transition:
            if is_weekplan:
                self._right_layout.setContentsMargins(0, 0, 0, 0)
            else:
                self._right_layout.setContentsMargins(10, 10, 10, 10)

        # All post-switch work (background changes, tab resets) is bundled here
        # and executed while the old snapshot covers the panel, so nothing flashes.
        def _do_switch_setup():
            self.right_stack.setCurrentIndex(right_index)

            if current_widget == self.left_reagents_tab:
                self._reagents_return_to_background(animate=False)
                self._update_reagents_background()

            if current_widget == self.left_compounds_tab:
                self._compounds_return_to_background(animate=False)
                self._update_compounds_background()

            is_reports_tab = (current_widget == self.left_reports_tab)
            is_reagents_tab = (current_widget == self.left_reagents_tab)
            is_compounds_tab = (current_widget == self.left_compounds_tab)
            show_decorative = self._settings.value("view/show_decorative_background", True, type=bool)

            if is_reports_tab or is_reagents_tab or is_compounds_tab:
                # Cancel any running internal crossfade animations and
                # remove lingering QGraphicsOpacityEffects that could
                # leave the background widget semi-transparent.
                for attr in ('_reports_crossfade', '_reports_fade_out', '_reports_fade_in',
                             '_reagents_crossfade', '_compounds_crossfade'):
                    a = getattr(self, attr, None)
                    if a is not None:
                        a.stop()
                for attr in ('_reports_overlay', '_reagents_overlay', '_compounds_overlay'):
                    ov = getattr(self, attr, None)
                    if ov is not None:
                        ov.setParent(None)
                        ov.deleteLater()
                        setattr(self, attr, None)
                if hasattr(self, 'reports_bg_widget'):
                    self.reports_bg_widget.setGraphicsEffect(None)
                if hasattr(self, 'reports_content_widget'):
                    self.reports_content_widget.setGraphicsEffect(None)

                if show_decorative:
                    if hasattr(self, 'bg_chemistry'):
                        self.bg_chemistry.setVisible(True)
                        self.bg_chemistry.set_opacity(0.35)
                    if hasattr(self, 'bg_biology'):
                        self.bg_biology.setVisible(True)
                        self.bg_biology.set_opacity(0.35)
                # Block signals to prevent selection handlers from
                # starting competing fade animations during the
                # tab crossfade transition.
                if hasattr(self, 'report_list'):
                    self.report_list.blockSignals(True)
                    self.report_list.clearSelection()
                    self.report_list.setCurrentItem(None)
                    self.report_list.blockSignals(False)
                self.current_report_id = None
                if hasattr(self, 'reports_stack'):
                    self.reports_stack.setCurrentIndex(0)
                self._clear_report_editor()
                self._set_report_editor_enabled(False)
                self._update_reports_background()
            else:
                if show_decorative:
                    bg_mode = getattr(self, '_current_bg_mode', 'chemistry')
                    if hasattr(self, 'bg_chemistry'):
                        self.bg_chemistry.setVisible(True)
                        self.bg_chemistry.set_opacity(1.0 if bg_mode == 'chemistry' else 0.0)
                    if hasattr(self, 'bg_biology'):
                        self.bg_biology.setVisible(True)
                        self.bg_biology.set_opacity(1.0 if bg_mode == 'biology' else 0.0)

        old_index = self.right_stack.currentIndex()
        if right_index != old_index:
            if _weekplan_transition:
                # Full-container overlay hides the splitter resize
                self._weekplan_crossfade(
                    _entering_weekplan, is_weekplan, _do_switch_setup
                )
            else:
                self._fade_tab_transition(right_index, _do_switch_setup)
        else:
            _do_switch_setup()

    def _fade_tab_transition(self, target_index: int, setup_fn=None):
        """Crossfade between tabs using a snapshot overlay.

        Captures the current panel as a pixmap, places it on top, switches
        content and runs setup underneath, then fades out the snapshot to
        reveal the new content.  No intermediate grey flash is possible.
        """
        # Stop any running transition
        anim = getattr(self, '_tab_crossfade', None)
        if anim is not None:
            anim.stop()
        # Remove any leftover overlay
        old_overlay = getattr(self, '_tab_overlay', None)
        if old_overlay is not None:
            old_overlay.setParent(None)
            old_overlay.deleteLater()
            self._tab_overlay = None

        # 1. Snapshot the current visual state including decorative backgrounds.
        #    Grab from main_container so the decorative chemistry/biology
        #    backgrounds are included; grabbing right_stack alone would show
        #    default grey where those backgrounds shine through.
        pos = self.right_stack.mapTo(self._main_container, QPoint(0, 0))
        snapshot = self._main_container.grab(QRect(pos, self.right_stack.size()))

        # 2. Place the snapshot as an overlay label on top of right_stack
        overlay = QLabel(self.right_stack)
        overlay.setPixmap(snapshot)
        overlay.setGeometry(self.right_stack.rect())
        overlay.setAttribute(Qt.WA_TransparentForMouseEvents)
        overlay.show()
        overlay.raise_()
        self._tab_overlay = overlay

        # 3. Switch content and run all setup underneath the overlay
        if setup_fn:
            setup_fn()
        else:
            self.right_stack.setCurrentIndex(target_index)

        # Re-raise overlay after setup, since setCurrentIndex may
        # have shown a new page widget on top of it.
        overlay.raise_()

        # 4. Fade out the overlay to reveal the new content
        fade_effect = QGraphicsOpacityEffect(overlay)
        overlay.setGraphicsEffect(fade_effect)

        self._tab_crossfade = QPropertyAnimation(fade_effect, b"opacity")
        self._tab_crossfade.setDuration(300)
        self._tab_crossfade.setStartValue(1.0)
        self._tab_crossfade.setEndValue(0.0)
        self._tab_crossfade.setEasingCurve(QEasingCurve.InOutQuad)

        def cleanup():
            overlay.setParent(None)
            overlay.deleteLater()
            self._tab_overlay = None

        self._tab_crossfade.finished.connect(cleanup)
        self._tab_crossfade.start()

    def _weekplan_crossfade(self, entering_weekplan, is_weekplan, setup_fn):
        """Full-container crossfade that hides splitter resize during week plan transitions."""
        # Stop any running transition
        anim = getattr(self, '_tab_crossfade', None)
        if anim is not None:
            anim.stop()
        old_overlay = getattr(self, '_tab_overlay', None)
        if old_overlay is not None:
            old_overlay.setParent(None)
            old_overlay.deleteLater()
            self._tab_overlay = None

        # 1. Snapshot the ENTIRE main container BEFORE any resize
        snapshot = self._main_container.grab()

        # 2. Place overlay on main_container to cover everything
        overlay = QLabel(self._main_container)
        overlay.setPixmap(snapshot)
        overlay.setGeometry(self._main_container.rect())
        overlay.setAttribute(Qt.WA_TransparentForMouseEvents)
        overlay.show()
        overlay.raise_()
        self._tab_overlay = overlay

        # 3. Resize splitter underneath the overlay (invisible to user)
        if entering_weekplan:
            self._normal_splitter_sizes = self.main_splitter.sizes()
            bar_w = self.left_tabs.tabBar().sizeHint().width() + 2
            self.left_tabs.setMinimumWidth(0)
            self.left_tabs.setMaximumWidth(bar_w)
            self.main_splitter.setCollapsible(0, True)
            total = sum(self.main_splitter.sizes())
            self.main_splitter.setSizes([bar_w, total - bar_w])
            self._weekplan_is_fullwidth = True
        else:
            self._weekplan_is_fullwidth = False
            self.left_tabs.setMinimumWidth(430)
            self.left_tabs.setMaximumWidth(16777215)
            self.main_splitter.setCollapsible(0, False)
            if self._normal_splitter_sizes:
                self.main_splitter.setSizes(self._normal_splitter_sizes)

        # 4. Adjust margins
        if is_weekplan:
            self._right_layout.setContentsMargins(0, 0, 0, 0)
        else:
            self._right_layout.setContentsMargins(10, 10, 10, 10)

        # 5. Switch content underneath
        if setup_fn:
            setup_fn()

        # Let layout settle after all changes
        QApplication.processEvents()
        overlay.raise_()

        # 6. Fade out overlay to reveal the new fully-laid-out state
        fade_effect = QGraphicsOpacityEffect(overlay)
        overlay.setGraphicsEffect(fade_effect)

        self._tab_crossfade = QPropertyAnimation(fade_effect, b"opacity")
        self._tab_crossfade.setDuration(300)
        self._tab_crossfade.setStartValue(1.0)
        self._tab_crossfade.setEndValue(0.0)
        self._tab_crossfade.setEasingCurve(QEasingCurve.InOutQuad)

        def cleanup():
            overlay.setParent(None)
            overlay.deleteLater()
            self._tab_overlay = None

        self._tab_crossfade.finished.connect(cleanup)
        self._tab_crossfade.start()

    def _crossfade_internal_stack(self, stack, target_index, anim_attr, overlay_attr):
        """Snapshot-crossfade between pages of an internal QStackedWidget."""
        if stack.currentIndex() == target_index:
            return

        # Stop any running transition on this stack
        anim = getattr(self, anim_attr, None)
        if anim is not None:
            anim.stop()
        old_overlay = getattr(self, overlay_attr, None)
        if old_overlay is not None:
            old_overlay.setParent(None)
            old_overlay.deleteLater()
            setattr(self, overlay_attr, None)

        # Snapshot current state
        snapshot = stack.grab()

        # Place overlay on top
        overlay = QLabel(stack)
        overlay.setPixmap(snapshot)
        overlay.setGeometry(stack.rect())
        overlay.setAttribute(Qt.WA_TransparentForMouseEvents)
        overlay.show()
        overlay.raise_()
        setattr(self, overlay_attr, overlay)

        # Switch page underneath
        stack.setCurrentIndex(target_index)
        overlay.raise_()

        # Fade out overlay to reveal new page
        fade_effect = QGraphicsOpacityEffect(overlay)
        overlay.setGraphicsEffect(fade_effect)

        anim_obj = QPropertyAnimation(fade_effect, b"opacity")
        anim_obj.setDuration(300)
        anim_obj.setStartValue(1.0)
        anim_obj.setEndValue(0.0)
        anim_obj.setEasingCurve(QEasingCurve.InOutQuad)

        def cleanup():
            overlay.setParent(None)
            overlay.deleteLater()
            setattr(self, overlay_attr, None)

        anim_obj.finished.connect(cleanup)
        setattr(self, anim_attr, anim_obj)
        anim_obj.start()

    def _build_reports_left_panel(self, parent: QWidget):
        layout = QVBoxLayout(parent)
        layout.setContentsMargins(5, 5, 5, 5)
        layout.setSpacing(5)
        parent.setMinimumWidth(0)

        # Apply neutral grey background for progress reports left panel
        parent.setStyleSheet("""
            QWidget {
                background-color: rgb(200, 200, 200);
            }
            QListWidget {
                background-color: rgba(255, 255, 255, 200);
            }
            QPushButton {
                background-color: rgba(255, 255, 255, 220);
            }
        """)

        layout.addWidget(QLabel("Progress Reports"))

        # Sort toggle button
        self.report_sort_btn = QPushButton("Sort: Date ↓")
        self.report_sort_btn.setToolTip("Click to toggle sort order")
        self.report_sort_btn.setCheckable(True)
        self.report_sort_btn.setChecked(True)  # Default: descending (newest first)
        self.report_sort_btn.clicked.connect(self._toggle_report_sort)
        layout.addWidget(self.report_sort_btn)

        self.report_list = QListWidget()
        self.report_list.currentItemChanged.connect(self._on_report_selected)
        # Enable drag-and-drop for adding presentations
        self.report_list.setAcceptDrops(True)
        self.report_list.setDragDropMode(QListWidget.DropOnly)
        self.report_list.installEventFilter(self)
        # Handle clicking on empty space to clear selection
        self.report_list.clicked.connect(self._on_report_list_clicked)
        layout.addWidget(self.report_list, 1)

        btn_row = QHBoxLayout()
        self.add_report_btn = QPushButton("+ Add")
        self.del_report_btn = QPushButton("− Remove")
        self.add_report_btn.clicked.connect(self._add_report)
        self.del_report_btn.clicked.connect(self._delete_report)
        btn_row.addWidget(self.add_report_btn)
        btn_row.addWidget(self.del_report_btn)
        btn_row.addStretch(1)
        layout.addLayout(btn_row)

        self._refresh_report_list()

    def _build_projects_left_panel(self, parent: QWidget):
        layout = QVBoxLayout(parent)
        layout.setContentsMargins(5, 5, 5, 5)
        layout.setSpacing(5)
        # Allow the panel to shrink
        parent.setMinimumWidth(0)

        layout.addWidget(QLabel("Open Projects"))
        proj_row = QHBoxLayout()

        self.project_dropdown = QComboBox()
        self.project_dropdown.setMinimumWidth(0)
        self.project_dropdown.setSizePolicy(QSizePolicy.Ignored, QSizePolicy.Fixed)
        self.project_dropdown.currentIndexChanged.connect(self._on_project_changed)
        self.project_dropdown.setContextMenuPolicy(Qt.CustomContextMenu)
        self.project_dropdown.customContextMenuRequested.connect(
            self._project_context_menu
        )
        proj_row.addWidget(self.project_dropdown, 1)

        # Put project buttons on a second row (so long project names remain visible)
        btn_row = QHBoxLayout()
        # Center project buttons horizontally
        btn_row.addStretch(1)
        self.add_project_btn = QPushButton("+ Project")
        self.del_project_btn = QPushButton("− Project")
        self.add_project_btn.clicked.connect(self._add_project)
        self.del_project_btn.clicked.connect(self._delete_project)
        btn_row.addWidget(self.add_project_btn)
        btn_row.addWidget(self.del_project_btn)

        self.archive_project_btn = QPushButton("Archive Project")
        self.archive_project_btn.clicked.connect(self._archive_current_project)
        btn_row.addWidget(self.archive_project_btn)

        self.archived_projects_btn = QPushButton("Archived Projects")
        self.archived_projects_btn.clicked.connect(self._show_archived_projects_dialog)
        btn_row.addWidget(self.archived_projects_btn)
        btn_row.addStretch(1)

        layout.addLayout(proj_row)
        layout.addLayout(btn_row)

        # Bin controls + project management on a single row
        mgmt_row = QHBoxLayout()
        mgmt_row.addStretch(1)
        self.bin_toggle_btn = QPushButton("Go to Bin")
        self.bin_empty_btn = QPushButton("Empty Bin")
        self.bin_toggle_btn.setToolTip(
            "Toggle between normal experiments and the Bin for this project"
        )
        self.bin_empty_btn.setToolTip(
            "Permanently delete all experiments in the Bin for this project"
        )
        self.bin_toggle_btn.clicked.connect(self._toggle_bin_view)
        self.bin_empty_btn.clicked.connect(self._empty_bin_from_menu)
        mgmt_row.addWidget(self.bin_toggle_btn)
        mgmt_row.addWidget(self.bin_empty_btn)

        self.project_notes_btn = QPushButton("Project Notes")
        self.project_notes_btn.clicked.connect(self._show_project_notes_dialog)
        mgmt_row.addWidget(self.project_notes_btn)

        self.project_contents_btn = QPushButton("Project Contents")
        self.project_contents_btn.clicked.connect(self._show_project_contents_dialog)
        mgmt_row.addWidget(self.project_contents_btn)
        mgmt_row.addStretch(1)
        layout.addLayout(mgmt_row)

        # Publication Content on its own row
        pub_row = QHBoxLayout()
        pub_row.addStretch(1)
        self.publication_content_btn = QPushButton("Publication Content")
        self.publication_content_btn.clicked.connect(self._show_publication_content_dialog)
        pub_row.addWidget(self.publication_content_btn)
        pub_row.addStretch(1)
        layout.addLayout(pub_row)

        layout.addWidget(QLabel("Search"))
        self.search_box = QLineEdit()
        self.search_box.setPlaceholderText("Search title/results…")
        self.search_box.textChanged.connect(self._refresh_experiment_list)
        layout.addWidget(self.search_box)

        layout.addWidget(QLabel("Experiments"))

        # Sort bar for experiments
        self.exp_sort_button = QPushButton("Sort: A → Z")
        self.exp_sort_button.setCheckable(True)
        self.exp_sort_button.setChecked(True)
        self.exp_sort_button.setStyleSheet(
            "QPushButton { text-align: left; padding: 4px; background-color: #1a1a1a; color: white; border: 1px solid white; }"
            "QPushButton:hover { background-color: #333333; }"
        )
        self.exp_sort_button.clicked.connect(self._toggle_experiment_sort)
        layout.addWidget(self.exp_sort_button)

        self.experiment_list = QListWidget()
        self.experiment_list.setSelectionMode(QListWidget.ExtendedSelection)
        self.experiment_list.currentItemChanged.connect(self._on_experiment_selected)
        self.experiment_list.setContextMenuPolicy(Qt.CustomContextMenu)
        self.experiment_list.customContextMenuRequested.connect(
            self._experiments_context_menu
        )
        layout.addWidget(self.experiment_list, 1)

        btn_row = QHBoxLayout()
        self.add_exp_btn = QPushButton("+")
        self.del_exp_btn = QPushButton("−")
        self.del_exp_btn.setToolTip("Move selected experiment to Bin")
        # Restore button - only visible in Bin view
        self.restore_exp_btn = QPushButton("Restore")
        self.restore_exp_btn.setToolTip("Restore selected experiment from Bin")
        self.restore_exp_btn.hide()  # Hidden by default, shown only in Bin view
        # Move experiment up/down buttons
        self.exp_up_btn = QPushButton("↑")
        self.exp_down_btn = QPushButton("↓")
        self.exp_up_btn.setToolTip("Move selected experiment up")
        self.exp_down_btn.setToolTip("Move selected experiment down")

        self.add_exp_btn.clicked.connect(self._add_experiment)
        self.del_exp_btn.clicked.connect(self._delete_or_bin_experiment)
        self.restore_exp_btn.clicked.connect(self._restore_experiment)
        self.exp_up_btn.clicked.connect(lambda: self._move_experiment("up"))
        self.exp_down_btn.clicked.connect(lambda: self._move_experiment("down"))

        btn_row.addStretch(1)
        btn_row.addWidget(self.add_exp_btn)
        btn_row.addWidget(self.del_exp_btn)
        btn_row.addWidget(self.restore_exp_btn)
        btn_row.addWidget(self.exp_up_btn)
        btn_row.addWidget(self.exp_down_btn)
        btn_row.addStretch(1)
        layout.addLayout(btn_row)

        self._update_bin_ui()

    def _build_reagents_left_panel(self, parent: QWidget):
        layout = QVBoxLayout(parent)
        layout.setContentsMargins(5, 5, 5, 5)
        layout.setSpacing(5)
        parent.setMinimumWidth(0)

        layout.addWidget(QLabel("Reagents"))
        self.reagent_search = QLineEdit()
        self.reagent_search.setPlaceholderText(
            "Search reagents (name/alias/CAS/toxicity)…"
        )
        self.reagent_search.textChanged.connect(self._load_reagents)
        layout.addWidget(self.reagent_search)

        self.msds_import_btn = QPushButton("Import MSDS as new reagent…")
        self.msds_import_btn.clicked.connect(self._import_msds_as_reagent)
        layout.addWidget(self.msds_import_btn)

        self.reagent_list = QListWidget()
        self.reagent_list.currentItemChanged.connect(self._on_reagent_selected)
        layout.addWidget(self.reagent_list, 1)

        btn_row = QHBoxLayout()
        self.reagent_add_btn = QPushButton("+")
        self.reagent_del_btn = QPushButton("−")
        self.reagent_del_btn.setToolTip("Delete selected reagent")
        btn_row.addStretch(1)
        btn_row.addWidget(self.reagent_add_btn)
        btn_row.addWidget(self.reagent_del_btn)
        btn_row.addStretch(1)
        layout.addLayout(btn_row)

        self.reagent_add_btn.clicked.connect(self._add_reagent)
        self.reagent_del_btn.clicked.connect(self._delete_reagent)

        form_box = QGroupBox("Reagent details")
        form = QFormLayout(form_box)

        self.reagent_name = QLineEdit()
        self.reagent_aliases = QLineEdit()
        self.reagent_mw = QLineEdit()
        self.reagent_density = QLineEdit()
        self.reagent_cas = QLineEdit()
        self.reagent_toxicity = QTextEdit()
        self.reagent_toxicity.setMinimumHeight(90)

        self.msds_label = QLabel("MSDS: (none)")
        self.msds_attach_btn = QPushButton("Attach and autofill from MSDS…")
        self.msds_open_btn = QPushButton("Open MSDS")
        self.msds_remove_btn = QPushButton("Remove MSDS")

        msds_row = QHBoxLayout()
        msds_row.addWidget(self.msds_attach_btn)
        msds_row.addWidget(self.msds_open_btn)
        msds_row.addWidget(self.msds_remove_btn)
        msds_row.addStretch(1)

        # Name row with Copy Name button
        name_row = QHBoxLayout()
        name_row.addWidget(self.reagent_name, 1)
        self.reagent_copy_name_btn = QPushButton("Copy Name")
        self.reagent_copy_name_btn.clicked.connect(self._copy_reagent_name_to_clipboard)
        name_row.addWidget(self.reagent_copy_name_btn)
        form.addRow("Name", name_row)
        form.addRow("Aliases", self.reagent_aliases)
        form.addRow("Molecular weight", self.reagent_mw)
        form.addRow("Density", self.reagent_density)
        cas_row = QHBoxLayout()
        cas_row.addWidget(self.reagent_cas, 1)
        self.reagent_copy_cas_btn = QPushButton("Copy CAS")
        self.reagent_copy_cas_btn.setEnabled(False)
        self.reagent_copy_cas_btn.clicked.connect(self._copy_reagent_cas_to_clipboard)
        cas_row.addWidget(self.reagent_copy_cas_btn)
        form.addRow("CAS", cas_row)
        form.addRow("Toxicity", self.reagent_toxicity)
        form.addRow(self.msds_label)
        form.addRow(msds_row)

        layout.addWidget(form_box)

        self.reagent_mw.editingFinished.connect(self._reagent_units_mw)
        self.reagent_density.editingFinished.connect(self._reagent_units_density)
        self.reagent_cas.editingFinished.connect(self._reagent_normalize_cas)

        self.reagent_name.editingFinished.connect(self._save_reagent_fields)
        self.reagent_aliases.editingFinished.connect(self._save_reagent_fields)
        self.reagent_mw.editingFinished.connect(self._save_reagent_fields)
        self.reagent_density.editingFinished.connect(self._save_reagent_fields)
        self.reagent_cas.editingFinished.connect(self._save_reagent_fields)
        self.reagent_toxicity.textChanged.connect(self._save_reagent_fields_no_reload)

        self.msds_attach_btn.clicked.connect(self._attach_and_autofill_msds)
        self.msds_open_btn.clicked.connect(self._open_msds)
        self.msds_remove_btn.clicked.connect(self._remove_msds)

        self._set_reagent_editor_enabled(False)

    def _build_compounds_left_panel(self, parent: QWidget):
        layout = QVBoxLayout(parent)
        layout.setContentsMargins(5, 5, 5, 5)
        layout.setSpacing(5)
        parent.setMinimumWidth(0)

        layout.addWidget(QLabel("Compounds"))

        # Sort bar for compounds
        self.comp_sort_button = QPushButton("Sort: A → Z")
        self.comp_sort_button.setCheckable(True)
        self.comp_sort_button.setChecked(True)
        self.comp_sort_button.setStyleSheet(
            "QPushButton { text-align: left; padding: 4px; background-color: #1a1a1a; color: white; border: 1px solid white; }"
            "QPushButton:hover { background-color: #333333; }"
        )
        self.comp_sort_button.clicked.connect(self._toggle_compound_sort)
        layout.addWidget(self.comp_sort_button)

        self.compound_search = QLineEdit()
        self.compound_search.setPlaceholderText(
            "Search by name, formula (e.g. C6H6), or molecular mass (e.g. 312.2)"
        )
        self.compound_search.textChanged.connect(self._load_compounds)
        layout.addWidget(self.compound_search)

        self.compound_list = QListWidget()
        self.compound_list.currentItemChanged.connect(self._on_compound_selected)
        layout.addWidget(self.compound_list, 1)

        row = QHBoxLayout()
        self.compound_add_btn = QPushButton("+")
        self.compound_del_btn = QPushButton("−")
        self.compound_del_btn.setToolTip("Delete selected compound")
        row.addStretch(1)
        row.addWidget(self.compound_add_btn)
        row.addWidget(self.compound_del_btn)
        row.addStretch(1)
        layout.addLayout(row)

        self.compound_add_btn.clicked.connect(self._add_compound)
        self.compound_del_btn.clicked.connect(self._delete_compound)

    # ---------- Week Plan tab ----------

    def _build_weekplan_left_panel(self, parent: QWidget):
        """Minimal left panel — just holds watcher/timer setup."""
        layout = QVBoxLayout(parent)
        layout.setContentsMargins(0, 0, 0, 0)
        parent.setMinimumWidth(0)
        layout.addStretch(1)

        # File system watcher for auto-update
        self._weekplan_watcher = QFileSystemWatcher()
        self._weekplan_watcher.fileChanged.connect(self._weekplan_on_file_changed)
        self._weekplan_debounce_timer = QTimer()
        self._weekplan_debounce_timer.setSingleShot(True)
        self._weekplan_debounce_timer.setInterval(1000)
        self._weekplan_debounce_timer.timeout.connect(self._weekplan_generate_preview)

        # Load existing week plan on startup (deferred so right panel is built)
        QTimer.singleShot(0, self._weekplan_load)

    def _build_weekplan_right_panel(self) -> QWidget:
        """Build the full-width Week Plan panel with preview, toolbar, and Edit button."""
        container = QWidget()
        container.setAcceptDrops(True)
        container.dragEnterEvent = self._weekplan_drag_enter
        container.dragMoveEvent = self._weekplan_drag_enter
        container.dropEvent = self._weekplan_drop_event

        # Apply orange background image (stretched to fill)
        bg_path = Path(__file__).parent / "weekplan_bg.png"
        if bg_path.exists():
            bg_css = str(bg_path).replace("\\", "/")
            container.setStyleSheet(
                f"QWidget#weekplan_container {{"
                f"  border-image: url({bg_css}) 0 0 0 0 stretch stretch;"
                f"}}"
            )
            container.setObjectName("weekplan_container")

        layout = QVBoxLayout(container)
        layout.setContentsMargins(0, 0, 0, 0)
        layout.setSpacing(0)

        # Top spacer to visually center the preview
        # (compensates for status label + edit button height at the bottom)
        layout.addSpacing(60)

        # Large preview image that fills the entire panel
        self.weekplan_preview = ClickableLabel(
            "No week plan set.\n\nDrag and drop a ChemDraw file here\nto set your Week Plan."
        )
        self.weekplan_preview.setAlignment(Qt.AlignCenter)
        self.weekplan_preview.setWordWrap(True)
        self.weekplan_preview.setStyleSheet("background: transparent;")
        opacity = QGraphicsOpacityEffect(self.weekplan_preview)
        opacity.setOpacity(0.95)
        self.weekplan_preview.setGraphicsEffect(opacity)
        layout.addWidget(self.weekplan_preview, 1)

        # Status label
        self.weekplan_status_label = QLabel("ChemDraw: (none)")
        self.weekplan_status_label.setStyleSheet(
            "background: transparent; color: #FFD700; font-size: 11px; padding: 4px 8px;"
        )
        layout.addWidget(self.weekplan_status_label)

        # Full-width "Edit Week Plan" button bar at the bottom
        self.weekplan_edit_btn = QPushButton("Edit Week Plan")
        self.weekplan_edit_btn.setToolTip("Open the ChemDraw file for editing")
        self.weekplan_edit_btn.setMinimumHeight(36)
        self.weekplan_edit_btn.setStyleSheet(
            "QPushButton { background-color: #333; color: #FFD700; border: 1px solid #555;"
            " font-weight: bold; font-size: 13px; }"
            "QPushButton:hover { background-color: #555; }"
            "QPushButton:disabled { background-color: #222; color: #666; }"
        )
        self.weekplan_edit_btn.clicked.connect(self._weekplan_edit)
        self.weekplan_edit_btn.setEnabled(False)
        layout.addWidget(self.weekplan_edit_btn)

        return container

    def _weekplan_dir(self) -> Path:
        """Return the week plan storage directory, creating it if needed."""
        d = self.paths.data_dir / "week_plan"
        d.mkdir(parents=True, exist_ok=True)
        return d

    def _weekplan_load(self):
        """Load the week plan preview and ChemDraw file reference on startup."""
        cdx_path = self._settings.value("week_plan/cdx_path", "")
        if cdx_path:
            abs_path = self.paths.app_dir / cdx_path
            if abs_path.exists():
                self.weekplan_status_label.setText(
                    f"ChemDraw: {abs_path.name}"
                )
                self.weekplan_edit_btn.setEnabled(True)
                # Start watching the file
                self._weekplan_watcher.addPath(str(abs_path))
            else:
                self.weekplan_status_label.setText("ChemDraw: (file missing)")

        # Load preview image
        preview_path = self._weekplan_dir() / "week_plan_preview.png"
        if preview_path.exists():
            self._weekplan_update_preview(str(preview_path))

    def _weekplan_update_preview(self, image_path: str = None):
        """Load and display the week plan preview image."""
        if image_path is None:
            image_path = str(self._weekplan_dir() / "week_plan_preview.png")
        if not Path(image_path).exists():
            self.weekplan_preview.setText(
                "No week plan set.\n\nDrag and drop a ChemDraw file here\nto set your Week Plan."
            )
            self.weekplan_preview.setBasePixmap(None)
            return
        pix = QPixmap(image_path)
        if pix.isNull():
            self.weekplan_preview.setText("Cannot preview this image.")
            self.weekplan_preview.setBasePixmap(None)
            return
        self.weekplan_preview.setBasePixmap(pix)
        self.weekplan_preview.setText("")

    def _weekplan_set_chemdraw_file(self, source_path: str):
        """Import a ChemDraw file into the week plan storage."""
        src = Path(source_path)
        if not src.exists():
            return
        dest = self._weekplan_dir() / f"week_plan{src.suffix}"
        shutil.copy2(str(src), str(dest))

        # Store relative path
        rel_path = dest.relative_to(self.paths.app_dir)
        self._settings.setValue("week_plan/cdx_path", str(rel_path))
        self.weekplan_status_label.setText(f"ChemDraw: {dest.name}")
        self.weekplan_edit_btn.setEnabled(True)

        # Watch the file for changes
        old_files = self._weekplan_watcher.files()
        if old_files:
            self._weekplan_watcher.removePaths(old_files)
        self._weekplan_watcher.addPath(str(dest))

        # Generate preview silently via COM (no visible ChemDraw window)
        self.weekplan_preview.setText("Generating preview...")
        self.status_label.setText("Week plan file set. Generating preview...")
        self._weekplan_generate_preview()

    def _weekplan_edit(self):
        """Open the ChemDraw file for editing."""
        cdx_path = self._settings.value("week_plan/cdx_path", "")
        if not cdx_path:
            QMessageBox.information(
                self, "No file set",
                "No ChemDraw file is linked. Drag and drop a .cdx or .cdxml file "
                "onto the Week Plan tab first.",
            )
            return
        abs_path = self.paths.app_dir / cdx_path
        if not abs_path.exists():
            QMessageBox.warning(
                self, "File missing",
                f"The ChemDraw file could not be found:\n{abs_path}",
            )
            return
        os.startfile(str(abs_path))

    def _weekplan_drag_enter(self, event):
        """Accept drag-and-drop of ChemDraw files."""
        if event.mimeData().hasUrls():
            for url in event.mimeData().urls():
                path = url.toLocalFile().lower()
                if path.endswith(".cdx") or path.endswith(".cdxml"):
                    event.acceptProposedAction()
                    return
        event.ignore()

    def _weekplan_drop_event(self, event):
        """Handle drop of a ChemDraw file."""
        for url in event.mimeData().urls():
            path = url.toLocalFile()
            if path.lower().endswith((".cdx", ".cdxml")):
                self._weekplan_set_chemdraw_file(path)
                event.acceptProposedAction()
                return
        event.ignore()

    def _weekplan_on_file_changed(self, path: str):
        """Called when the watched ChemDraw file is modified."""
        # Re-add the watch (QFileSystemWatcher drops it after some save operations)
        self._weekplan_rewatch_path = path
        self._weekplan_ensure_watch()
        # Debounce: wait for file writes to settle before trying export
        self._weekplan_debounce_timer.start()

    def _weekplan_ensure_watch(self):
        """Re-add file to watcher, retrying if the file is momentarily gone."""
        path = getattr(self, '_weekplan_rewatch_path', None)
        if not path:
            return
        if path in self._weekplan_watcher.files():
            return
        if Path(path).exists():
            self._weekplan_watcher.addPath(path)
        else:
            # File might be momentarily deleted during save — retry shortly
            QTimer.singleShot(500, self._weekplan_ensure_watch)

    def _weekplan_generate_preview(self):
        """Generate a preview PNG from the linked ChemDraw file.

        Uses COM automation via VBScript to export as PNG.
        Tries GetObject first (attach to running ChemDraw), then CreateObject.
        Falls back to window capture if COM fails.
        """
        cdx_path = self._settings.value("week_plan/cdx_path", "")
        if not cdx_path:
            return
        abs_cdx = self.paths.app_dir / cdx_path
        if not abs_cdx.exists():
            return

        # Don't start a new export if one is already running
        proc = getattr(self, '_weekplan_export_process', None)
        if proc and proc.state() != QProcess.NotRunning:
            return

        dest_png = self._weekplan_dir() / "week_plan_preview.png"

        # Write the VBScript for ChemDraw → PNG export
        # Tries GetObject first (attach to already-running ChemDraw),
        # then falls back to CreateObject (new hidden instance).
        vbs_path = self._weekplan_dir() / "_export.vbs"
        vbs_content = (
            'On Error Resume Next\n'
            'Dim app, doc, createdNew\n'
            'createdNew = False\n'
            '\n'
            '\'  Try to attach to running ChemDraw first\n'
            'Set app = GetObject(, "ChemDraw.Application")\n'
            'If Err.Number <> 0 Then\n'
            '    Err.Clear\n'
            '    Set app = CreateObject("ChemDraw.Application")\n'
            '    If Err.Number <> 0 Then\n'
            '        WScript.StdErr.Write "COM_INIT_FAILED"\n'
            '        WScript.Quit 1\n'
            '    End If\n'
            '    app.Visible = False\n'
            '    createdNew = True\n'
            'End If\n'
            '\n'
            'Set doc = app.Documents.Open(WScript.Arguments(0))\n'
            'If Err.Number <> 0 Then\n'
            '    If createdNew Then app.Quit\n'
            '    WScript.StdErr.Write "OPEN_FAILED"\n'
            '    WScript.Quit 2\n'
            'End If\n'
            '\n'
            'Dim outPath\n'
            'outPath = WScript.Arguments(1)\n'
            '\n'
            '\'  Attempt 1: Export with MIME type\n'
            'doc.Export outPath, "chemical/x-png"\n'
            'If Err.Number = 0 Then\n'
            '    doc.Close False\n'
            '    If createdNew Then app.Quit\n'
            '    WScript.Quit 0\n'
            'End If\n'
            'Err.Clear\n'
            '\n'
            '\'  Attempt 2: Export with format name\n'
            'doc.Export outPath, "PNG"\n'
            'If Err.Number = 0 Then\n'
            '    doc.Close False\n'
            '    If createdNew Then app.Quit\n'
            '    WScript.Quit 0\n'
            'End If\n'
            'Err.Clear\n'
            '\n'
            '\'  Attempt 3: SaveAs (auto-detect from extension)\n'
            'doc.SaveAs outPath\n'
            'If Err.Number = 0 Then\n'
            '    doc.Close False\n'
            '    If createdNew Then app.Quit\n'
            '    WScript.Quit 0\n'
            'End If\n'
            'Err.Clear\n'
            '\n'
            'doc.Close False\n'
            'If createdNew Then app.Quit\n'
            'WScript.StdErr.Write "EXPORT_FAILED"\n'
            'WScript.Quit 3\n'
        )
        vbs_path.write_text(vbs_content, encoding='utf-8')

        # Run the VBScript via cscript.exe (non-blocking)
        self._weekplan_export_process = QProcess(self)
        self._weekplan_export_process.finished.connect(
            self._weekplan_on_export_finished
        )
        self._weekplan_export_process.start(
            "cscript.exe",
            ["//NoLogo", str(vbs_path), str(abs_cdx), str(dest_png)],
        )

    def _weekplan_autocrop_png(self, path: str) -> bool:
        """Auto-crop whitespace from an exported PNG using numpy. Returns True if successful."""
        import numpy as np
        img = QImage(path)
        if img.isNull():
            return False
        img = img.convertToFormat(QImage.Format_RGB32)
        w, h = img.width(), img.height()
        if w < 10 or h < 10:
            return False

        # Convert QImage to numpy array
        ptr = img.bits()
        arr = np.frombuffer(ptr, dtype=np.uint8).reshape((h, w, 4))  # BGRA

        # Find non-white pixels (any channel below threshold)
        WHITE_THRESH = 250
        non_white = np.any(arr[:, :, :3] < WHITE_THRESH, axis=2)
        rows = np.any(non_white, axis=1)
        cols = np.any(non_white, axis=0)

        if not rows.any():
            return False  # entirely white

        min_y, max_y = np.where(rows)[0][[0, -1]]
        min_x, max_x = np.where(cols)[0][[0, -1]]

        # Add padding (20px or 3% of dimension, whichever is larger)
        pad_x = max(20, int(0.03 * (max_x - min_x)))
        pad_y = max(20, int(0.03 * (max_y - min_y)))
        min_x = max(0, min_x - pad_x)
        min_y = max(0, min_y - pad_y)
        max_x = min(w - 1, max_x + pad_x)
        max_y = min(h - 1, max_y + pad_y)

        cropped = QPixmap.fromImage(img).copy(min_x, min_y, max_x - min_x + 1, max_y - min_y + 1)
        cropped.save(path, "PNG")
        return True

    def _weekplan_on_export_finished(self, exit_code, exit_status):
        """Handle completion of the VBScript COM export."""
        dest_png = self._weekplan_dir() / "week_plan_preview.png"

        if exit_code == 0 and dest_png.exists():
            self._weekplan_autocrop_png(str(dest_png))
            self._weekplan_update_preview(str(dest_png))
            self.status_label.setText("Week plan preview updated.")
            return

        # COM export failed — try window capture as fallback
        if self._weekplan_capture_window():
            return

        # Both methods failed
        stderr = ""
        if hasattr(self._weekplan_export_process, 'readAllStandardError'):
            stderr = bytes(self._weekplan_export_process.readAllStandardError()).decode(errors='ignore')
        if "COM_INIT_FAILED" in stderr:
            msg = "ChemDraw COM not available. Save the file in ChemDraw to trigger auto-capture."
        else:
            msg = "Could not generate preview. Save the file in ChemDraw to trigger auto-capture."
        self.weekplan_preview.setText(
            "Could not generate preview automatically.\n\n"
            "Open 'Edit Week Plan' and save the file\nto trigger auto-capture."
        )
        self.status_label.setText(msg)

    def _weekplan_capture_window(self) -> bool:
        """Fallback: capture the ChemDraw window via Win32 PrintWindow.

        Returns True if a preview was successfully generated.
        """
        hwnd = self._weekplan_find_chemdraw_hwnd()
        if hwnd is None:
            return False

        user32 = ctypes.windll.user32
        gdi32 = ctypes.windll.gdi32

        client_rect = ctypes.wintypes.RECT()
        user32.GetClientRect(hwnd, ctypes.byref(client_rect))
        cw = client_rect.right
        ch = client_rect.bottom
        if cw < 100 or ch < 100:
            return False

        hdc = user32.GetDC(hwnd)
        mem_dc = gdi32.CreateCompatibleDC(hdc)
        bmp = gdi32.CreateCompatibleBitmap(hdc, cw, ch)
        old_bmp = gdi32.SelectObject(mem_dc, bmp)
        user32.PrintWindow(hwnd, mem_dc, 1)  # PW_CLIENTONLY

        class BITMAPINFOHEADER(ctypes.Structure):
            _fields_ = [
                ('biSize', ctypes.c_uint32),
                ('biWidth', ctypes.c_int32),
                ('biHeight', ctypes.c_int32),
                ('biPlanes', ctypes.c_uint16),
                ('biBitCount', ctypes.c_uint16),
                ('biCompression', ctypes.c_uint32),
                ('biSizeImage', ctypes.c_uint32),
                ('biXPelsPerMeter', ctypes.c_int32),
                ('biYPelsPerMeter', ctypes.c_int32),
                ('biClrUsed', ctypes.c_uint32),
                ('biClrImportant', ctypes.c_uint32),
            ]

        bi = BITMAPINFOHEADER()
        bi.biSize = ctypes.sizeof(BITMAPINFOHEADER)
        bi.biWidth = cw
        bi.biHeight = -ch
        bi.biPlanes = 1
        bi.biBitCount = 32
        bi.biCompression = 0

        buf = ctypes.create_string_buffer(cw * ch * 4)
        gdi32.GetDIBits(mem_dc, bmp, 0, ch, buf, ctypes.byref(bi), 0)

        gdi32.SelectObject(mem_dc, old_bmp)
        gdi32.DeleteObject(bmp)
        gdi32.DeleteDC(mem_dc)
        user32.ReleaseDC(hwnd, hdc)

        img = QImage(buf, cw, ch, cw * 4, QImage.Format_RGB32).copy()

        # Validate capture (not all-black)
        pw_valid = False
        for sx, sy in [(cw // 2, ch // 2), (cw // 3, ch // 3), (2 * cw // 3, 2 * ch // 3)]:
            if (img.pixel(sx, sy) & 0xFFFFFF) != 0:
                pw_valid = True
                break

        if pw_valid:
            rect = self._weekplan_find_white_rect(img)
            if not rect.isNull() and rect.width() >= 50 and rect.height() >= 50:
                cropped = QPixmap.fromImage(img).copy(rect)
                dest = self._weekplan_dir() / "week_plan_preview.png"
                cropped.save(str(dest), "PNG")
                self._weekplan_update_preview(str(dest))
                self.status_label.setText("Week plan preview auto-updated.")
                return True

        # Screen-grab fallback
        screen = QApplication.primaryScreen()
        if screen:
            win_rect = ctypes.wintypes.RECT()
            user32.GetWindowRect(hwnd, ctypes.byref(win_rect))
            fb_pix = screen.grabWindow(
                0, win_rect.left, win_rect.top,
                win_rect.right - win_rect.left,
                win_rect.bottom - win_rect.top,
            )
            if not fb_pix.isNull():
                fb_img = fb_pix.toImage().convertToFormat(QImage.Format_RGB32)
                rect = self._weekplan_find_white_rect(fb_img)
                if not rect.isNull() and rect.width() >= 50 and rect.height() >= 50:
                    cropped = fb_pix.copy(rect)
                    dest = self._weekplan_dir() / "week_plan_preview.png"
                    cropped.save(str(dest), "PNG")
                    self._weekplan_update_preview(str(dest))
                    self.status_label.setText("Week plan preview auto-updated.")
                    return True
        return False

    def _weekplan_find_chemdraw_hwnd(self):
        """Find the ChemDraw window handle via Windows API."""
        candidates = []

        @ctypes.WINFUNCTYPE(ctypes.c_bool, ctypes.wintypes.HWND, ctypes.wintypes.LPARAM)
        def callback(hwnd, lparam):
            if not ctypes.windll.user32.IsWindowVisible(hwnd):
                return True
            length = ctypes.windll.user32.GetWindowTextLengthW(hwnd)
            if length > 0:
                buf = ctypes.create_unicode_buffer(length + 1)
                ctypes.windll.user32.GetWindowTextW(hwnd, buf, length + 1)
                title = buf.value
                if "ChemDraw" in title:
                    candidates.append((int(hwnd), title))
            return True

        ctypes.windll.user32.EnumWindows(callback, 0)
        if not candidates:
            return None
        for hwnd, title in candidates:
            if "week_plan" in title.lower():
                return hwnd
        return candidates[0][0]

    def _weekplan_find_white_rect(self, img: QImage) -> QRect:
        """Find the white page rectangle by walking outward from centre."""
        w, h = img.width(), img.height()
        if w < 100 or h < 100:
            return QRect()

        threshold = 230

        def is_white(x, y):
            if x < 0 or x >= w or y < 0 or y >= h:
                return False
            rgb = img.pixel(x, y)
            r = (rgb >> 16) & 0xFF
            g = (rgb >> 8) & 0xFF
            b = rgb & 0xFF
            return min(r, g, b) > threshold

        cx, cy = w // 2, h // 2

        if not is_white(cx, cy):
            found = False
            for radius in range(1, max(w, h) // 3):
                for dx, dy in [(0, -radius), (0, radius),
                               (-radius, 0), (radius, 0)]:
                    nx, ny = cx + dx, cy + dy
                    if is_white(nx, ny):
                        cx, cy = nx, ny
                        found = True
                        break
                if found:
                    break
            if not found:
                return QRect()

        pstep = 2
        spread = w // 10

        x_probes = [cx - 2 * spread, cx - spread, cx, cx + spread, cx + 2 * spread]
        x_probes = [max(0, min(w - 1, xp)) for xp in x_probes]
        top_hits = []
        for xp in x_probes:
            hit = 0
            for y in range(cy, -1, -pstep):
                if not is_white(xp, y):
                    hit = y + pstep
                    break
            top_hits.append(hit)

        bot_hits = []
        for xp in x_probes:
            hit = h - 1
            for y in range(cy, h, pstep):
                if not is_white(xp, y):
                    hit = y - pstep
                    break
            bot_hits.append(hit)

        y_spread = h // 10
        y_probes = [cy - 2 * y_spread, cy - y_spread, cy, cy + y_spread, cy + 2 * y_spread]
        y_probes = [max(0, min(h - 1, yp)) for yp in y_probes]
        left_hits = []
        for yp in y_probes:
            hit = 0
            for x in range(cx, -1, -pstep):
                if not is_white(x, yp):
                    hit = x + pstep
                    break
            left_hits.append(hit)

        right_hits = []
        for yp in y_probes:
            hit = w - 1
            for x in range(cx, w, pstep):
                if not is_white(x, yp):
                    hit = x - pstep
                    break
            right_hits.append(hit)

        top_hits.sort()
        bot_hits.sort()
        left_hits.sort()
        right_hits.sort()
        top = top_hits[2]
        bottom = bot_hits[2]
        left = left_hits[2]
        right = right_hits[2]

        if bottom <= top + 30 or right <= left + 30:
            return QRect()

        inset = 4
        return QRect(
            left + inset, top + inset,
            max(1, right - left - 2 * inset),
            max(1, bottom - top - 2 * inset),
        )

    # ---------- Right side (per left tab) ----------
    def _build_right_side(self) -> QWidget:
        container = QWidget()
        self._right_layout = QVBoxLayout(container)
        self._right_layout.setContentsMargins(10, 10, 10, 10)
        self._right_layout.setSpacing(10)

        self.right_stack = QStackedWidget()
        self._right_layout.addWidget(self.right_stack, 1)

        self.reports_right = self._build_reports_right_panel()
        self.projects_right = self._build_projects_right_panel()
        self.reagents_right = self._build_reagents_right_panel()
        self.compounds_right = self._build_compounds_right_panel()

        self.right_stack.addWidget(self.reports_right)
        self.right_stack.addWidget(self.projects_right)
        self.right_stack.addWidget(self.reagents_right)
        self.right_stack.addWidget(self.compounds_right)
        self.weekplan_right = self._build_weekplan_right_panel()
        self.right_stack.addWidget(self.weekplan_right)

        footer = QFrame()
        footer_layout = QHBoxLayout(footer)
        footer_layout.setContentsMargins(8, 8, 8, 8)
        self.status_label = QLabel("Ready.")
        footer_layout.addWidget(self.status_label)
        footer_layout.addStretch(1)
        self._right_layout.addWidget(footer)

        self.right_stack.setCurrentIndex(1)  # Start on Projects panel
        self._set_right_enabled(False)
        return container

    def _build_reports_right_panel(self) -> QWidget:
        """Build the progress reports right panel with background image support."""
        # Main container with solid green background to cover chemistry/biology
        container = QWidget()
        container.setAutoFillBackground(True)
        container.setStyleSheet("background-color: rgb(180, 50, 50);")
        container_layout = QVBoxLayout(container)
        container_layout.setContentsMargins(0, 0, 0, 0)
        container_layout.setSpacing(0)

        # Stacked widget for background and content layers
        self.reports_stack = QStackedWidget()
        self.reports_stack.setContentsMargins(0, 0, 0, 0)
        self.reports_stack.setStyleSheet("background-color: rgb(180, 50, 50);")

        # Background widget (shows when no report selected)
        self.reports_bg_widget = QWidget()
        self.reports_bg_widget.setAutoFillBackground(True)
        self.reports_bg_widget.setStyleSheet("background-color: rgb(180, 50, 50);")
        reports_bg_layout = QVBoxLayout(self.reports_bg_widget)
        reports_bg_layout.setContentsMargins(0, 0, 0, 0)

        # Background image label - stretches to fill entire panel
        self.reports_bg_label = QLabel()
        self.reports_bg_label.setAlignment(Qt.AlignCenter)
        self.reports_bg_label.setScaledContents(True)  # Stretch image to fill
        self.reports_bg_label.setSizePolicy(QSizePolicy.Ignored, QSizePolicy.Ignored)  # Prevent image from pushing splitter
        self.reports_bg_label.setStyleSheet("background-color: rgb(180, 50, 50);")
        # Apply half opacity to the background image
        self._reports_bg_opacity_effect = QGraphicsOpacityEffect(self.reports_bg_label)
        self._reports_bg_opacity_effect.setOpacity(0.5)
        self.reports_bg_label.setGraphicsEffect(self._reports_bg_opacity_effect)
        reports_bg_layout.addWidget(self.reports_bg_label)

        # Load the progress reports background image
        self._load_reports_background_image()

        self.reports_stack.addWidget(self.reports_bg_widget)  # Index 0: background

        # Content widget (shows when a report is selected)
        self.reports_content_widget = QWidget()
        self.reports_content_widget.setAutoFillBackground(True)
        self.reports_content_widget.setStyleSheet("""
            background-color: rgb(180, 50, 50);
            QLabel { color: white; }
        """)
        self._reports_content_opacity = 1.0

        w = self.reports_content_widget
        layout = QVBoxLayout(w)
        layout.setContentsMargins(10, 10, 10, 10)
        layout.setSpacing(10)

        self.report_header_label = QLabel("No report selected.")
        self.report_header_label.setStyleSheet("""
            font-size: 16px;
            font-weight: 600;
            color: black;
            background-color: rgba(255, 255, 255, 220);
            border-radius: 6px;
            padding: 8px 12px;
        """)
        self.report_header_label.setCursor(Qt.PointingHandCursor)
        self.report_header_label.setToolTip("Click to return to background view")
        self.report_header_label.mousePressEvent = self._on_report_header_clicked
        layout.addWidget(self.report_header_label)

        # Report details form
        form_layout = QFormLayout()

        # Common style for white text inputs
        white_input_style = "background-color: white; border: 1px solid #ccc; border-radius: 3px; padding: 4px;"

        # Date of Presentation with manual entry and calendar picker
        date_row = QHBoxLayout()
        self.report_date_edit = QLineEdit()
        self.report_date_edit.setPlaceholderText("e.g. Monday 15 January 2025")
        self.report_date_edit.setStyleSheet(white_input_style)
        self.report_date_edit.editingFinished.connect(self._on_report_date_changed)
        date_row.addWidget(self.report_date_edit)
        self.report_date_cal_btn = QPushButton("📅")
        self.report_date_cal_btn.setFixedWidth(32)
        self.report_date_cal_btn.setToolTip("Pick date from calendar")
        self.report_date_cal_btn.clicked.connect(self._pick_report_date)
        date_row.addWidget(self.report_date_cal_btn)
        form_layout.addRow("Date of Presentation:", date_row)

        # Title of Presentation
        self.report_title_edit = QLineEdit()
        self.report_title_edit.setPlaceholderText("Enter presentation title...")
        self.report_title_edit.setStyleSheet(white_input_style)
        self.report_title_edit.editingFinished.connect(self._on_report_title_changed)
        form_layout.addRow("Title of Presentation:", self.report_title_edit)

        self.report_desc_edit = QTextEdit()
        self.report_desc_edit.setPlaceholderText("Optional description or notes about this report...")
        self.report_desc_edit.setStyleSheet(white_input_style)
        self.report_desc_edit.setMaximumHeight(120)
        # Auto-save notes with debounce timer
        self._report_notes_timer = QTimer()
        self._report_notes_timer.setSingleShot(True)
        self._report_notes_timer.setInterval(800)  # 800ms debounce
        self._report_notes_timer.timeout.connect(self._save_report_notes)
        self.report_desc_edit.textChanged.connect(self._on_report_notes_changed)
        form_layout.addRow("Notes:", self.report_desc_edit)

        layout.addLayout(form_layout)

        # Common button style matching left panel
        report_btn_style = "background-color: rgba(255, 255, 255, 220); border: 1px solid #aaa; border-radius: 3px; padding: 5px 10px;"

        # Open and Download file buttons
        btn_row = QHBoxLayout()
        self.report_open_btn = QPushButton("Open Presentation")
        self.report_open_btn.setToolTip("Open the PowerPoint file in your default application")
        self.report_open_btn.setStyleSheet(report_btn_style)
        self.report_open_btn.clicked.connect(self._open_report_file)
        btn_row.addWidget(self.report_open_btn)

        self.report_download_btn = QPushButton("Download Presentation")
        self.report_download_btn.setToolTip("Save the PowerPoint file to your computer")
        self.report_download_btn.setStyleSheet(report_btn_style)
        self.report_download_btn.clicked.connect(self._download_report_file)
        btn_row.addWidget(self.report_download_btn)

        btn_row.addStretch(1)
        layout.addLayout(btn_row)

        # Slide images section
        slides_label = QLabel("Slides / Images")
        slides_label.setStyleSheet("font-weight: 600; margin-top: 10px; color: white;")
        layout.addWidget(slides_label)

        # Instructions label
        slides_hint = QLabel("Drag and drop images here, or paste from clipboard (Ctrl+V)")
        slides_hint.setStyleSheet("color: rgba(255, 255, 255, 160); font-size: 11px;")
        layout.addWidget(slides_hint)

        # Scrollable area for slide thumbnails
        self.report_slides_scroll = QScrollArea()
        self.report_slides_scroll.setWidgetResizable(True)
        self.report_slides_scroll.setMinimumHeight(200)
        self.report_slides_scroll.setAcceptDrops(True)
        self.report_slides_scroll.setStyleSheet("QScrollArea { border: 1px dashed #888; background: palette(base); }")

        # Container widget with flow layout for thumbnails
        self.report_slides_container = QWidget()
        self.report_slides_layout = FlowLayout(self.report_slides_container)
        self.report_slides_layout.setSpacing(8)
        self.report_slides_scroll.setWidget(self.report_slides_container)

        # Enable drag-and-drop on the scroll area
        self.report_slides_scroll.dragEnterEvent = self._report_slides_drag_enter
        self.report_slides_scroll.dragMoveEvent = self._report_slides_drag_enter
        self.report_slides_scroll.dropEvent = self._report_slides_drop

        layout.addWidget(self.report_slides_scroll, 1)

        # Add slide buttons
        slide_btn_row = QHBoxLayout()
        self.report_paste_slide_btn = QPushButton("Paste Image")
        self.report_paste_slide_btn.setToolTip("Paste an image from clipboard (Ctrl+V)")
        self.report_paste_slide_btn.setStyleSheet(report_btn_style)
        self.report_paste_slide_btn.clicked.connect(self._paste_report_slide)
        slide_btn_row.addWidget(self.report_paste_slide_btn)

        self.report_add_slide_btn = QPushButton("Add Image File...")
        self.report_add_slide_btn.setToolTip("Add an image file from disk")
        self.report_add_slide_btn.setStyleSheet(report_btn_style)
        self.report_add_slide_btn.clicked.connect(self._add_report_slide_from_file)
        slide_btn_row.addWidget(self.report_add_slide_btn)

        slide_btn_row.addStretch(1)
        layout.addLayout(slide_btn_row)

        # Add content widget to stack
        self.reports_stack.addWidget(self.reports_content_widget)  # Index 1: content

        # Add the stack to container
        container_layout.addWidget(self.reports_stack)

        # Start with background showing (no report selected)
        self.reports_stack.setCurrentIndex(0)

        return container

    def _load_reports_background_image(self):
        """Load the progress reports background image."""
        # Try to load the custom background image
        bg_path = Path(__file__).parent / "progress_bg.png"
        if bg_path.exists():
            pixmap = QPixmap(str(bg_path))
            if not pixmap.isNull():
                self._reports_bg_pixmap = pixmap
                # Set the pixmap immediately so it shows stretched from the start
                self.reports_bg_label.setPixmap(pixmap)
                self.reports_bg_label.setStyleSheet("")  # Clear solid color
                return
        # Fallback: no image, just use green background
        self._reports_bg_pixmap = None

    def _update_reports_background(self):
        """Update the reports background image to fill the entire panel."""
        if not hasattr(self, 'reports_bg_label') or not hasattr(self, '_reports_bg_pixmap'):
            return

        # Check if backgrounds are enabled via toggle
        show_bg = self._settings.value("view/show_decorative_background", True, type=bool)
        if not show_bg:
            # Background toggle is off - show neutral grey, no image
            self.reports_bg_label.clear()
            self.reports_bg_label.setStyleSheet("background-color: rgb(200, 200, 200);")
            return

        if self._reports_bg_pixmap is None:
            # No image - show solid green
            self.reports_bg_label.clear()
            self.reports_bg_label.setStyleSheet("background-color: rgb(180, 50, 50);")
            return

        # Set the pixmap - setScaledContents(True) handles the stretching
        self.reports_bg_label.setPixmap(self._reports_bg_pixmap)
        self.reports_bg_label.setStyleSheet("")  # Clear any solid color

    def _load_reagents_background_image(self):
        """Load the reagents background image."""
        bg_path = Path(__file__).parent / "reagents_bg.png"
        if bg_path.exists():
            pixmap = QPixmap(str(bg_path))
            if not pixmap.isNull():
                self._reagents_bg_pixmap = pixmap
                self.reagents_bg_label.setPixmap(pixmap)
                self.reagents_bg_label.setStyleSheet("")
                return
        self._reagents_bg_pixmap = None

    def _update_reagents_background(self):
        """Update the reagents background image based on toggle setting."""
        if not hasattr(self, 'reagents_bg_label') or not hasattr(self, '_reagents_bg_pixmap'):
            return

        show_bg = self._settings.value("view/show_decorative_background", True, type=bool)
        if not show_bg:
            self.reagents_bg_label.clear()
            self.reagents_bg_label.setStyleSheet("background-color: rgb(200, 200, 200);")
            return

        if self._reagents_bg_pixmap is None:
            self.reagents_bg_label.clear()
            self.reagents_bg_label.setStyleSheet("background-color: rgb(200, 170, 50);")
            return

        self.reagents_bg_label.setPixmap(self._reagents_bg_pixmap)
        self.reagents_bg_label.setStyleSheet("")

    def _load_compounds_background_image(self):
        """Load the compounds background image."""
        bg_path = Path(__file__).parent / "compounds_bg.png"
        if bg_path.exists():
            pixmap = QPixmap(str(bg_path))
            if not pixmap.isNull():
                self._compounds_bg_pixmap = pixmap
                self.compounds_bg_label.setPixmap(pixmap)
                self.compounds_bg_label.setStyleSheet("")
                return
        self._compounds_bg_pixmap = None

    def _update_compounds_background(self):
        """Update the compounds background image based on toggle setting."""
        if not hasattr(self, 'compounds_bg_label') or not hasattr(self, '_compounds_bg_pixmap'):
            return

        show_bg = self._settings.value("view/show_decorative_background", True, type=bool)
        if not show_bg:
            self.compounds_bg_label.clear()
            self.compounds_bg_label.setStyleSheet("background-color: rgb(200, 200, 200);")
            return

        if self._compounds_bg_pixmap is None:
            self.compounds_bg_label.clear()
            self.compounds_bg_label.setStyleSheet("background-color: rgb(140, 110, 180);")
            return

        self.compounds_bg_label.setPixmap(self._compounds_bg_pixmap)
        self.compounds_bg_label.setStyleSheet("")

    def _compounds_return_to_background(self, animate=True):
        """Return the compounds right panel to the background image view."""
        if hasattr(self, 'compound_list'):
            self.compound_list.blockSignals(True)
            self.compound_list.clearSelection()
            self.compound_list.setCurrentItem(None)
            self.compound_list.blockSignals(False)
        self.current_compound_id = None
        if hasattr(self, 'compounds_stack'):
            if animate and self.compounds_stack.currentIndex() != 0:
                self._crossfade_internal_stack(
                    self.compounds_stack, 0,
                    '_compounds_crossfade', '_compounds_overlay'
                )
            else:
                self.compounds_stack.setCurrentIndex(0)
        self._clear_compound_editor()
        self._set_compound_editor_enabled(False)

    def _reagents_return_to_background(self, animate=True):
        """Return the reagents right panel to the background image view."""
        if hasattr(self, 'reagent_list'):
            self.reagent_list.blockSignals(True)
            self.reagent_list.clearSelection()
            self.reagent_list.setCurrentItem(None)
            self.reagent_list.blockSignals(False)
        self.current_reagent_id = None
        if hasattr(self, 'reagents_stack'):
            if animate and self.reagents_stack.currentIndex() != 0:
                self._crossfade_internal_stack(
                    self.reagents_stack, 0,
                    '_reagents_crossfade', '_reagents_overlay'
                )
            else:
                self.reagents_stack.setCurrentIndex(0)
        doc = getattr(self, 'msds_document', None)
        if doc is not None:
            doc.close()
        self._msds_reset_page_controls()

    def _show_reports_content(self, show: bool, animate: bool = True):
        """Show or hide the reports content with snapshot crossfade."""
        if not hasattr(self, 'reports_stack'):
            return
        target_index = 1 if show else 0
        if self.reports_stack.currentIndex() == target_index:
            return
        if animate:
            self._crossfade_internal_stack(
                self.reports_stack, target_index,
                '_reports_crossfade', '_reports_overlay'
            )
        else:
            self.reports_stack.setCurrentIndex(target_index)

    def _build_projects_right_panel(self) -> QWidget:
        w = QWidget()
        layout = QVBoxLayout(w)
        layout.setContentsMargins(0, 0, 0, 0)
        layout.setSpacing(10)

        # Header row with label
        header_row = QHBoxLayout()
        header_row.setContentsMargins(0, 0, 0, 0)
        header_row.setSpacing(8)

        self.header_label = QLabel("No experiment selected.")
        self.header_label.setStyleSheet("""
            font-size: 16px;
            font-weight: 600;
            background-color: rgba(255, 255, 255, 220);
            border-radius: 6px;
            padding: 8px 12px;
        """)
        header_row.addWidget(self.header_label, 1)

        layout.addLayout(header_row)

        # Create a container for the tabs with decorative background
        tabs_container = QWidget()
        tabs_container_layout = QVBoxLayout(tabs_container)
        tabs_container_layout.setContentsMargins(0, 0, 0, 0)
        tabs_container_layout.setSpacing(0)

        self.tabs = QTabWidget()

        # Make tab widget transparent to show colorful decorative background
        # Interactive widgets (inputs, tables, etc.) have white backgrounds
        self.tabs.setStyleSheet("""
            QTabWidget::pane {
                background-color: transparent;
                border: none;
            }
            QTabWidget > QWidget {
                background-color: transparent;
            }
            QTabBar::tab {
                background-color: rgba(255, 255, 255, 200);
                border: 1px solid #aaa;
                border-bottom: none;
                padding: 8px 16px;
                margin-right: 2px;
                border-top-left-radius: 4px;
                border-top-right-radius: 4px;
            }
            QTabBar::tab:selected {
                background-color: rgba(255, 255, 255, 240);
                border-bottom: 1px solid rgba(255, 255, 255, 240);
            }
            QTabBar::tab:hover:!selected {
                background-color: rgba(255, 255, 255, 220);
            }
            /* Transparent containers */
            QScrollArea {
                background-color: transparent;
                border: none;
            }
            QScrollArea > QWidget > QWidget {
                background-color: transparent;
            }
            QWidget#exp_content, QWidget#raw_content, QWidget#refs_content {
                background-color: transparent;
            }
            QGroupBox {
                background-color: rgba(255, 255, 255, 180);
                border: 1px solid #ccc;
                border-radius: 4px;
                margin-top: 12px;
                padding-top: 8px;
            }
            QGroupBox::title {
                subcontrol-origin: margin;
                left: 10px;
                padding: 0 5px;
            }
            /* White backgrounds for interactive widgets */
            QLineEdit {
                background-color: white;
                border: 1px solid #ccc;
                border-radius: 3px;
                padding: 4px;
            }
            QTextEdit {
                background-color: white;
                border: 1px solid #ccc;
                border-radius: 3px;
            }
            QComboBox {
                background-color: white;
                border: 1px solid #ccc;
                border-radius: 3px;
                padding: 4px 4px 4px 6px;
            }
            QComboBox:editable {
                padding-left: 0px;
            }
            QComboBox QAbstractItemView {
                background-color: white;
            }
            QSpinBox, QDoubleSpinBox {
                background-color: white;
                border: 1px solid #ccc;
                border-radius: 3px;
                padding: 4px;
            }
            QTableWidget {
                background-color: white;
                border: 1px solid #ccc;
                gridline-color: #ddd;
            }
            QTableWidget::item {
                background-color: white;
                color: black;
            }
            QTableWidget::item:selected {
                background-color: #0078d7;
                color: white;
            }
            QHeaderView::section {
                background-color: #f0f0f0;
                border: 1px solid #ccc;
                padding: 4px;
            }
            QListWidget {
                background-color: white;
                border: 1px solid #ccc;
            }
            /* Labels should be transparent */
            QLabel {
                background-color: transparent;
            }
            /* Buttons with subtle background */
            QPushButton {
                background-color: rgba(255, 255, 255, 220);
                border: 1px solid #aaa;
                border-radius: 4px;
                padding: 6px 12px;
            }
            QPushButton:hover {
                background-color: rgba(255, 255, 255, 255);
            }
            QPushButton:pressed {
                background-color: rgba(230, 230, 230, 255);
            }
        """)

        tabs_container_layout.addWidget(self.tabs, 1)

        layout.addWidget(tabs_container, 1)

        self.tab_exp = QWidget()
        self.tabs.addTab(self.tab_exp, "Experimental")
        self._build_tab_experimental(self.tab_exp)

        self.tab_raw = QWidget()
        self.tabs.addTab(self.tab_raw, "Raw Data")
        self._build_tab_raw(self.tab_raw)

        self.tab_refs = QWidget()
        self.tabs.addTab(self.tab_refs, "References")
        self._build_tab_refs(self.tab_refs)

        # Apply initial experiment-kind UI (default chemistry)
        self._apply_experiment_kind_ui()

        return w

    def _build_reagents_right_panel(self) -> QWidget:
        """Build the reagents right panel with background image support."""
        # Main container with solid yellow background
        container = QWidget()
        container.setAutoFillBackground(True)
        container.setStyleSheet("background-color: rgb(200, 170, 50);")
        container_layout = QVBoxLayout(container)
        container_layout.setContentsMargins(0, 0, 0, 0)
        container_layout.setSpacing(0)

        # Stacked widget for background and content layers
        self.reagents_stack = QStackedWidget()
        self.reagents_stack.setContentsMargins(0, 0, 0, 0)
        self.reagents_stack.setStyleSheet("background-color: rgb(200, 170, 50);")

        # Background widget (shows when no reagent/MSDS selected)
        self.reagents_bg_widget = QWidget()
        self.reagents_bg_widget.setAutoFillBackground(True)
        self.reagents_bg_widget.setStyleSheet("background-color: rgb(200, 170, 50);")
        reagents_bg_layout = QVBoxLayout(self.reagents_bg_widget)
        reagents_bg_layout.setContentsMargins(0, 0, 0, 0)

        # Background image label - stretches to fill entire panel
        self.reagents_bg_label = QLabel()
        self.reagents_bg_label.setAlignment(Qt.AlignCenter)
        self.reagents_bg_label.setScaledContents(True)
        self.reagents_bg_label.setSizePolicy(QSizePolicy.Ignored, QSizePolicy.Ignored)
        self.reagents_bg_label.setStyleSheet("background-color: rgb(200, 170, 50);")
        # Apply half opacity to the background image
        self._reagents_bg_opacity_effect = QGraphicsOpacityEffect(self.reagents_bg_label)
        self._reagents_bg_opacity_effect.setOpacity(0.5)
        self.reagents_bg_label.setGraphicsEffect(self._reagents_bg_opacity_effect)
        reagents_bg_layout.addWidget(self.reagents_bg_label)

        # Load the reagents background image
        self._load_reagents_background_image()

        self.reagents_stack.addWidget(self.reagents_bg_widget)  # Index 0: background

        # Content widget (shows when MSDS is loaded)
        self.reagents_content_widget = QWidget()
        self.reagents_content_widget.setAutoFillBackground(True)
        self.reagents_content_widget.setStyleSheet("background-color: rgb(200, 170, 50);")
        content_layout = QVBoxLayout(self.reagents_content_widget)
        content_layout.setContentsMargins(6, 6, 6, 6)
        content_layout.setSpacing(10)

        self.msds_title_btn = QPushButton("MSDS viewer")
        self.msds_title_btn.setStyleSheet(
            "font-size: 16px; font-weight: 600; border: none; text-align: left; "
            "padding: 2px 0; background: transparent;"
        )
        self.msds_title_btn.setCursor(Qt.PointingHandCursor)
        self.msds_title_btn.clicked.connect(self._reagents_return_to_background)
        content_layout.addWidget(self.msds_title_btn)

        self.msds_view_label = QLabel(
            "Select a reagent on the left to preview its attached MSDS.\n"
            "Use 'Attach and autofill from MSDS…' or 'Import MSDS as new reagent…' to add one."
        )
        self.msds_view_label.setAlignment(Qt.AlignCenter)

        if QPdfDocument is not None and QPdfView is not None:
            self.msds_document = QPdfDocument(self)
            self.msds_view = QPdfView(self)
            self.msds_view.setDocument(self.msds_document)
            try:
                self.msds_view.setZoomMode(QPdfView.ZoomMode.FitInView)
            except Exception:
                pass
            content_layout.addWidget(self.msds_view, 1)

            # Page controls
            controls = QHBoxLayout()
            self.msds_prev_btn = QPushButton("Previous Page")
            self.msds_next_btn = QPushButton("Next Page")
            self.msds_page_spin = QSpinBox()
            self.msds_page_spin.setMinimum(1)
            self.msds_page_spin.setMaximum(1)
            self.msds_page_spin.setValue(1)
            self.msds_page_label = QLabel("/ 0")

            self.msds_prev_btn.clicked.connect(self._msds_prev_page)
            self.msds_next_btn.clicked.connect(self._msds_next_page)
            self.msds_page_spin.valueChanged.connect(self._msds_page_spin_changed)

            self.msds_prev_btn.setEnabled(False)
            self.msds_next_btn.setEnabled(False)
            self.msds_page_spin.setEnabled(False)

            controls.addWidget(self.msds_prev_btn)
            controls.addWidget(self.msds_next_btn)
            controls.addSpacing(12)
            controls.addWidget(QLabel("Page"))
            controls.addWidget(self.msds_page_spin)
            controls.addWidget(self.msds_page_label)
            controls.addStretch(1)
            content_layout.addLayout(controls)

            content_layout.addWidget(self.msds_view_label)
        else:
            self.msds_document = None
            self.msds_view = None
            self.msds_prev_btn = None
            self.msds_next_btn = None
            self.msds_page_spin = None
            self.msds_page_label = None
            content_layout.addWidget(self.msds_view_label, 1)

        self.reagents_stack.addWidget(self.reagents_content_widget)  # Index 1: MSDS content

        container_layout.addWidget(self.reagents_stack)
        return container

    def _build_compounds_right_panel(self) -> QWidget:
        """Build the compounds right panel with background image support."""
        # Main container with solid purple background
        container = QWidget()
        container.setAutoFillBackground(True)
        container.setStyleSheet("background-color: rgb(140, 110, 180);")
        container_layout = QVBoxLayout(container)
        container_layout.setContentsMargins(0, 0, 0, 0)
        container_layout.setSpacing(0)

        # Stacked widget for background and content layers
        self.compounds_stack = QStackedWidget()
        self.compounds_stack.setContentsMargins(0, 0, 0, 0)
        self.compounds_stack.setStyleSheet("background-color: rgb(140, 110, 180);")

        # Background widget (shows when no compound selected)
        self.compounds_bg_widget = QWidget()
        self.compounds_bg_widget.setAutoFillBackground(True)
        self.compounds_bg_widget.setStyleSheet("background-color: rgb(140, 110, 180);")
        compounds_bg_layout = QVBoxLayout(self.compounds_bg_widget)
        compounds_bg_layout.setContentsMargins(0, 0, 0, 0)

        # Background image label - stretches to fill entire panel
        self.compounds_bg_label = QLabel()
        self.compounds_bg_label.setAlignment(Qt.AlignCenter)
        self.compounds_bg_label.setScaledContents(True)
        self.compounds_bg_label.setSizePolicy(QSizePolicy.Ignored, QSizePolicy.Ignored)
        self.compounds_bg_label.setStyleSheet("background-color: rgb(140, 110, 180);")
        # Apply half opacity to the background image
        self._compounds_bg_opacity_effect = QGraphicsOpacityEffect(self.compounds_bg_label)
        self._compounds_bg_opacity_effect.setOpacity(0.5)
        self.compounds_bg_label.setGraphicsEffect(self._compounds_bg_opacity_effect)
        compounds_bg_layout.addWidget(self.compounds_bg_label)

        # Load the compounds background image
        self._load_compounds_background_image()

        self.compounds_stack.addWidget(self.compounds_bg_widget)  # Index 0: background

        # Content widget (shows when a compound is selected)
        self.compounds_content_widget = QWidget()
        self.compounds_content_widget.setAutoFillBackground(True)
        self.compounds_content_widget.setStyleSheet("background-color: rgb(140, 110, 180);")
        content_layout = QVBoxLayout(self.compounds_content_widget)
        content_layout.setContentsMargins(0, 0, 0, 0)
        content_layout.setSpacing(0)

        # Clickable title to return to background
        self.compound_title_btn = QPushButton("Compounds")
        self.compound_title_btn.setStyleSheet(
            "font-size: 16px; font-weight: 600; border: none; text-align: left; "
            "padding: 6px 10px; background: transparent;"
        )
        self.compound_title_btn.setCursor(Qt.PointingHandCursor)
        self.compound_title_btn.clicked.connect(self._compounds_return_to_background)
        content_layout.addWidget(self.compound_title_btn)

        # Create container for tabs
        self.compound_tabs = QTabWidget()
        self.compound_tabs.setStyleSheet("""
            QTabWidget::pane {
                background-color: transparent;
            }
            QTabBar::tab {
                background-color: rgba(255, 255, 255, 200);
                padding: 8px 16px;
                border: 1px solid #ccc;
                border-bottom: none;
                border-top-left-radius: 4px;
                border-top-right-radius: 4px;
            }
            QTabBar::tab:selected {
                background-color: rgba(255, 255, 255, 240);
            }
            QTabBar::tab:hover {
                background-color: rgba(255, 255, 255, 220);
            }
            QWidget {
                background-color: transparent;
            }
            QScrollArea {
                background-color: transparent;
            }
            QLabel {
                background-color: transparent;
            }
            QLineEdit, QTextEdit, QSpinBox, QDoubleSpinBox, QComboBox {
                background-color: white;
            }
            QTableWidget {
                background-color: white;
            }
            QGroupBox {
                background-color: rgba(255, 255, 255, 180);
            }
            QPushButton {
                background-color: rgba(255, 255, 255, 220);
                border: 1px solid #aaa;
                border-radius: 4px;
                padding: 6px 12px;
            }
            QPushButton:hover {
                background-color: rgba(255, 255, 255, 255);
            }
            QPushButton:pressed {
                background-color: rgba(230, 230, 230, 255);
            }
        """)
        content_layout.addWidget(self.compound_tabs, 1)

        compound_info = QWidget()
        compound_info.setAttribute(Qt.WA_TranslucentBackground)
        self._build_tab_compound_details(compound_info)
        self.compound_tabs.addTab(compound_info, "Compound Info")

        compound_raw = QWidget()
        compound_raw.setAttribute(Qt.WA_TranslucentBackground)
        self._build_tab_compound_raw(compound_raw)
        self.compound_tabs.addTab(compound_raw, "Raw Data")

        compound_refs = QWidget()
        compound_refs.setAttribute(Qt.WA_TranslucentBackground)
        self._build_tab_compound_attachments(compound_refs)
        self.compound_tabs.addTab(compound_refs, "Attachments")

        self.compounds_stack.addWidget(self.compounds_content_widget)  # Index 1: content

        container_layout.addWidget(self.compounds_stack)
        self.compounds_right = container
        return container

    def _set_right_enabled(self, enabled: bool):
        if hasattr(self, "tabs"):
            self.tabs.setEnabled(enabled)

    # ---------- Experiment tab ----------
    def _build_tab_experimental(self, parent: QWidget):
        parent.setAttribute(Qt.WA_TranslucentBackground)
        outer = QVBoxLayout(parent)
        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        scroll.setFrameShape(QFrame.NoFrame)
        outer.addWidget(scroll)

        content = QWidget()
        content.setObjectName("exp_content")
        scroll.setWidget(content)
        layout = QVBoxLayout(content)
        layout.setContentsMargins(6, 6, 6, 6)
        layout.setSpacing(10)

        form = QFormLayout()
        self.title_edit = QLineEdit()
        self.title_edit.returnPressed.connect(self.title_edit.clearFocus)

        date_row = QHBoxLayout()
        self.date_edit = QLineEdit()
        self.date_edit.setPlaceholderText("YYYY-MM-DD")
        self.date_edit.returnPressed.connect(self.date_edit.clearFocus)
        self.date_calendar_btn = QPushButton("Calendar…")
        self.date_calendar_btn.clicked.connect(self._open_date_calendar)
        date_row.addWidget(self.date_edit, 1)

        # Biology multi-date widgets (hidden by default, shown for biology experiments)
        self.bio_date_combo = QComboBox()
        self.bio_date_combo.setMinimumWidth(160)
        self.bio_date_combo.currentIndexChanged.connect(self._on_bio_date_combo_changed)
        self.bio_date_combo.setVisible(False)
        self.bio_add_date_btn = QPushButton("Add Entry")
        self.bio_add_date_btn.clicked.connect(self._add_bio_date)
        self.bio_add_date_btn.setVisible(False)
        self.bio_remove_date_btn = QPushButton("Remove Entry")
        self.bio_remove_date_btn.clicked.connect(self._remove_bio_date)
        self.bio_remove_date_btn.setVisible(False)
        date_row.addWidget(self.bio_date_combo, 1)
        date_row.addWidget(self.bio_add_date_btn)
        date_row.addWidget(self.bio_remove_date_btn)
        # Calendar button goes last (rightmost)
        date_row.addWidget(self.date_calendar_btn)

        self.current_bio_session_id = None
        self._bio_session_loading = False

        self.completed_chk = QCheckBox("")
        self.completed_chk.stateChanged.connect(self._save_completed)

        # Hidden yield fields (kept only for backward compatibility with the database)
        self.yield_value_edit = QLineEdit()
        self.yield_unit_edit = QLineEdit()

        form.addRow("Title", self.title_edit)
        form.addRow("Completed", self.completed_chk)
        form.addRow("Date", date_row)

        # Biology-specific metadata fields (currently used for biology experiments)
        self.bio_enzyme_label = QLabel("Protein")
        self.bio_enzyme_edit = QLineEdit()
        self.bio_enzyme_edit.setPlaceholderText("Start typing protein name…")
        self.bio_enzyme_edit.returnPressed.connect(self.bio_enzyme_edit.clearFocus)
        self.bio_vector_label = QLabel("Vector")
        # Editable combo box with autocomplete from Vector Maps
        self.bio_vector_edit = QComboBox()
        self.bio_vector_edit.setEditable(True)
        self.bio_vector_edit.setInsertPolicy(QComboBox.NoInsert)
        self.bio_vector_edit.completer().setFilterMode(Qt.MatchContains)
        self.bio_vector_edit.completer().setCompletionMode(QCompleter.PopupCompletion)
        self.bio_vector_edit.lineEdit().returnPressed.connect(self.bio_vector_edit.clearFocus)
        self.bio_vector_goto_btn = QPushButton("Go to Vector Map")
        self.bio_vector_goto_btn.setFixedWidth(120)
        self.bio_vector_goto_btn.clicked.connect(self._goto_vector_map)
        self.bio_cell_line_label = QLabel("Cell Line")
        self.bio_cell_line_edit = QComboBox()
        self.bio_cell_line_edit.setEditable(True)
        self.bio_cell_line_edit.setInsertPolicy(QComboBox.NoInsert)
        self.bio_cell_line_edit.completer().setFilterMode(Qt.MatchContains)
        self.bio_cell_line_edit.completer().setCompletionMode(QCompleter.PopupCompletion)
        self.bio_cell_line_edit.lineEdit().returnPressed.connect(self.bio_cell_line_edit.clearFocus)

        self.bio_antibiotic_label = QLabel("Antibiotic Resistance")
        self.bio_antibiotic_combo = QComboBox()
        self._setup_bio_combo(
            self.bio_antibiotic_combo,
            [
                "Ampicillin",
                "Kanamycin",
                "Chloramphenicol",
                "Tetracycline",
            ],
        )

        self.bio_expression_media_label = QLabel("Expression Media")
        self.bio_expression_media_combo = QComboBox()
        self._setup_bio_combo(
            self.bio_expression_media_combo,
            [
                "Lysogeny Broth (LB)",
                "Terrific Broth (TB)",
                "Yeast Extract-Tryptone",
                "Defined/Minimal Media (M9)",
            ],
        )

        self.bio_induction_label = QLabel("Induction")
        self.bio_induction_combo = QComboBox()
        self._setup_bio_combo(
            self.bio_induction_combo,
            [
                "IPTG",
                "Auto-induction",
            ],
        )

        # Protein row with Protein Info + Manage buttons
        bio_enzyme_row = QHBoxLayout()
        bio_enzyme_row.addWidget(self.bio_enzyme_edit, 1)
        self.bio_enzyme_info_btn = QPushButton("Protein Info")
        self.bio_enzyme_info_btn.setFixedWidth(100)
        self.bio_enzyme_info_btn.setToolTip("View/edit protein sequence and notes")
        self.bio_enzyme_info_btn.clicked.connect(self._open_enzyme_info)
        bio_enzyme_row.addWidget(self.bio_enzyme_info_btn)
        self.bio_enzyme_manage_btn = QPushButton("Manage")
        self.bio_enzyme_manage_btn.setFixedWidth(70)
        self.bio_enzyme_manage_btn.setToolTip("Manage Protein Profiles")
        self.bio_enzyme_manage_btn.clicked.connect(self._open_enzyme_profiles_manager)
        bio_enzyme_row.addWidget(self.bio_enzyme_manage_btn)
        form.addRow(self.bio_enzyme_label, bio_enzyme_row)
        # Vector row with Go to Vector Map button and Manage button
        bio_vector_row = QHBoxLayout()
        bio_vector_row.addWidget(self.bio_vector_edit, 1)
        bio_vector_row.addWidget(self.bio_vector_goto_btn)
        self.bio_vector_manage_btn = QPushButton("Manage")
        self.bio_vector_manage_btn.setFixedWidth(70)
        self.bio_vector_manage_btn.setToolTip("Open Vector Maps Manager")
        self.bio_vector_manage_btn.clicked.connect(lambda: self._open_vector_maps_manager())
        bio_vector_row.addWidget(self.bio_vector_manage_btn)
        form.addRow(self.bio_vector_label, bio_vector_row)
        # Cell Line row with Manage button
        bio_cell_line_row = QHBoxLayout()
        bio_cell_line_row.addWidget(self.bio_cell_line_edit, 1)
        self.bio_cell_line_manage_btn = QPushButton("Manage")
        self.bio_cell_line_manage_btn.setFixedWidth(70)
        self.bio_cell_line_manage_btn.setToolTip("Manage Cell Line Library")
        self.bio_cell_line_manage_btn.clicked.connect(self._open_cell_line_library)
        bio_cell_line_row.addWidget(self.bio_cell_line_manage_btn)
        form.addRow(self.bio_cell_line_label, bio_cell_line_row)
        form.addRow(self.bio_antibiotic_label, self.bio_antibiotic_combo)
        form.addRow(self.bio_expression_media_label, self.bio_expression_media_combo)
        form.addRow(self.bio_induction_label, self.bio_induction_combo)

        # Save experiment when biology header fields are edited
        self.bio_enzyme_edit.editingFinished.connect(self._save_experiment_fields)
        self.bio_vector_edit.lineEdit().editingFinished.connect(self._save_experiment_fields)
        self.bio_vector_edit.currentIndexChanged.connect(self._save_experiment_fields)
        self.bio_cell_line_edit.lineEdit().editingFinished.connect(self._save_experiment_fields)
        self.bio_cell_line_edit.currentIndexChanged.connect(self._save_experiment_fields)

        # Set up enzyme autocomplete and cell line dropdown
        self._refresh_enzyme_completer()
        self._refresh_bio_cell_line_dropdown()

        layout.addLayout(form)

        self.scheme_label = QLabel("Reaction scheme / image")
        layout.addWidget(self.scheme_label)
        scheme_row = QHBoxLayout()
        self.scheme_preview = QLabel("No scheme image set.\n\nDrag and drop ChemDraw files here")
        self.scheme_preview.setMinimumHeight(180)
        self.scheme_preview.setFrameShape(QFrame.StyledPanel)
        self.scheme_preview.setAlignment(Qt.AlignCenter)
        # Enable drag-and-drop of ChemDraw files onto the scheme preview
        self.scheme_preview.setAcceptDrops(True)
        self.scheme_preview.dragEnterEvent = self._scheme_chemdraw_drag_enter
        self.scheme_preview.dragMoveEvent = self._scheme_chemdraw_drag_enter
        self.scheme_preview.dropEvent = self._scheme_chemdraw_drop_event
        scheme_row.addWidget(self.scheme_preview, 1)

        scheme_btns = QVBoxLayout()

        self.scheme_chemdraw_label = QLabel("ChemDraw: (none)")

        self.scheme_paste_btn = QPushButton("Paste scheme (from Clipboard)")
        self.scheme_clear_btn = QPushButton("Clear Pasted Scheme")
        self.scheme_attach_chemdraw_btn = QPushButton("Attach ChemDraw Scheme")
        self.scheme_open_chemdraw_btn = QPushButton("Open ChemDraw Scheme")
        self.scheme_download_chemdraw_btn = QPushButton("Download ChemDraw Scheme")
        self.scheme_delete_chemdraw_btn = QPushButton("Delete ChemDraw Scheme")

        self.scheme_paste_btn.clicked.connect(self._paste_scheme_image)
        self.scheme_clear_btn.clicked.connect(self._clear_scheme_image)
        self.scheme_attach_chemdraw_btn.clicked.connect(self._attach_scheme_chemdraw)
        self.scheme_open_chemdraw_btn.clicked.connect(self._open_scheme_chemdraw)
        self.scheme_download_chemdraw_btn.clicked.connect(
            self._download_scheme_chemdraw
        )
        self.scheme_delete_chemdraw_btn.clicked.connect(self._delete_scheme_chemdraw)

        self.scheme_open_chemdraw_btn.setEnabled(False)
        self.scheme_download_chemdraw_btn.setEnabled(False)
        self.scheme_delete_chemdraw_btn.setEnabled(False)

        scheme_btns.addWidget(self.scheme_chemdraw_label)
        scheme_btns.addWidget(self.scheme_paste_btn)
        scheme_btns.addWidget(self.scheme_clear_btn)
        scheme_btns.addWidget(self.scheme_attach_chemdraw_btn)
        scheme_btns.addWidget(self.scheme_open_chemdraw_btn)
        scheme_btns.addWidget(self.scheme_download_chemdraw_btn)
        scheme_btns.addWidget(self.scheme_delete_chemdraw_btn)
        scheme_btns.addStretch(1)

        scheme_row.addLayout(scheme_btns)
        layout.addLayout(scheme_row)

        self.components_table = QTableWidget(0, 10)  # ID hidden + 9 visible
        self.components_table.setContextMenuPolicy(Qt.CustomContextMenu)
        self.components_table.customContextMenuRequested.connect(
            self._components_context_menu
        )
        self.components_table.setSelectionBehavior(QTableWidget.SelectRows)
        self.components_table.setEditTriggers(
            QTableWidget.DoubleClicked 
            | QTableWidget.SelectedClicked 
            | QTableWidget.EditKeyPressed
            | QTableWidget.AnyKeyPressed
        )
        self.components_table.setColumnHidden(0, True)

        hf = self.components_table.horizontalHeader().font()
        hf.setBold(True)
        self.components_table.horizontalHeader().setFont(hf)
        # All columns Interactive so user can resize + double-click borders
        self.components_table.horizontalHeader().setSectionResizeMode(
            QHeaderView.Interactive
        )
        # Last visible column (Safety) stretches to fill remaining space
        self.components_table.horizontalHeader().setStretchLastSection(True)
        # Set initial column widths
        self.components_table.setColumnWidth(COL_COMPOUND, 300)
        self.components_table.setColumnWidth(COL_MR, 90)
        self.components_table.setColumnWidth(COL_DENSITY, 85)
        self.components_table.setColumnWidth(COL_VOLUME, 85)
        self.components_table.setColumnWidth(COL_MASS, 90)
        self.components_table.setColumnWidth(COL_MMOL, 85)
        self.components_table.setColumnWidth(COL_CONC, 65)
        self.components_table.setColumnWidth(COL_EQUIV, 75)
        # Double-click a column border to auto-fit that column to its content
        self.components_table.horizontalHeader().sectionHandleDoubleClicked.connect(
            lambda col: self.components_table.resizeColumnToContents(col)
        )
        self.components_table.verticalHeader().setVisible(False)
        self.components_table.setVerticalScrollBarPolicy(Qt.ScrollBarAlwaysOff)

        self._refresh_table_headers()
        self.components_table.setItemDelegateForColumn(
            COL_COMPOUND, CompoundDelegate(self)
        )
        layout.addWidget(self.components_table)

        comp_btns = QHBoxLayout()
        self.comp_add_btn = QPushButton("Add row")
        self.comp_del_btn = QPushButton("Remove row")
        self.comp_up_btn = QPushButton("Move row up")
        self.comp_down_btn = QPushButton("Move row down")
        self.comp_link_reagent_btn = QPushButton("Go to reagent")
        comp_btns.addWidget(self.comp_add_btn)
        comp_btns.addWidget(self.comp_del_btn)
        comp_btns.addWidget(self.comp_up_btn)
        comp_btns.addWidget(self.comp_down_btn)
        comp_btns.addWidget(self.comp_link_reagent_btn)
        comp_btns.addStretch(1)
        layout.addLayout(comp_btns)

        self.comp_add_btn.clicked.connect(self._add_component_row)
        self.comp_del_btn.clicked.connect(self._remove_component_row)
        self.comp_up_btn.clicked.connect(lambda: self._move_component_row("up"))
        self.comp_down_btn.clicked.connect(lambda: self._move_component_row("down"))
        self.comp_link_reagent_btn.clicked.connect(
            self._components_goto_selected_reagent
        )

        self.components_table.itemChanged.connect(self._on_component_changed)

        # Yield calculator section (chemistry only)
        yield_calc_layout = QHBoxLayout()
        yield_calc_layout.setSpacing(10)

        # Section 1: "Product" label
        self.yield_product_label = QLabel("Product")
        self.yield_product_label.setMinimumWidth(80)
        self.yield_product_label.setAlignment(Qt.AlignCenter)
        self.yield_product_label.setStyleSheet("font-weight: bold; padding: 5px;")
        yield_calc_layout.addWidget(self.yield_product_label)

        # Section 2: Product molecular mass input
        self.yield_product_mr_edit = QLineEdit()
        self.yield_product_mr_edit.setPlaceholderText("Insert molecular mass of product")
        self.yield_product_mr_edit.setMinimumWidth(200)
        self.yield_product_mr_edit.editingFinished.connect(self._format_yield_product_mr)
        self.yield_product_mr_edit.editingFinished.connect(self._save_experiment_fields)
        self.yield_product_mr_edit.textChanged.connect(self._calculate_yield)
        self.yield_product_mr_edit.returnPressed.connect(self.yield_product_mr_edit.clearFocus)
        yield_calc_layout.addWidget(self.yield_product_mr_edit, 2)

        # Section 3: Actual mass obtained input
        self.yield_actual_mass_edit = QLineEdit()
        self.yield_actual_mass_edit.setPlaceholderText("Mass obtained (g or mg)")
        self.yield_actual_mass_edit.setMinimumWidth(150)
        self.yield_actual_mass_edit.editingFinished.connect(self._save_experiment_fields)
        self.yield_actual_mass_edit.textChanged.connect(self._calculate_yield)
        self.yield_actual_mass_edit.returnPressed.connect(self.yield_actual_mass_edit.clearFocus)
        yield_calc_layout.addWidget(self.yield_actual_mass_edit, 1)

        # Section 4: Calculated percentage yield (read-only)
        self.yield_percentage_display = QLineEdit()
        self.yield_percentage_display.setPlaceholderText("Percentage yield")
        self.yield_percentage_display.setReadOnly(True)
        self.yield_percentage_display.setMinimumWidth(150)
        self.yield_percentage_display.setStyleSheet(
            "QLineEdit { background-color: #f0f0f0; font-weight: bold; }"
        )
        yield_calc_layout.addWidget(self.yield_percentage_display, 1)

        layout.addLayout(yield_calc_layout)
        layout.addSpacing(10)

        layout.addWidget(QLabel("Observations"))

        # Formatting toolbar for the Results box
        results_toolbar = QHBoxLayout()
        self.results_font_size_combo = QComboBox()
        for size in [8, 10, 12, 14, 16, 18, 24]:
            self.results_font_size_combo.addItem(str(size))
        self.results_font_size_combo.setCurrentText("12")
        self.results_font_size_combo.setFixedWidth(70)
        results_toolbar.addWidget(self.results_font_size_combo)

        self.results_bold_btn = QPushButton("B")
        self.results_bold_btn.setCheckable(True)
        bold_font = self.results_bold_btn.font()
        bold_font.setBold(True)
        self.results_bold_btn.setFont(bold_font)
        results_toolbar.addWidget(self.results_bold_btn)

        self.results_italic_btn = QPushButton("I")
        self.results_italic_btn.setCheckable(True)
        italic_font = self.results_italic_btn.font()
        italic_font.setItalic(True)
        self.results_italic_btn.setFont(italic_font)
        results_toolbar.addWidget(self.results_italic_btn)

        self.results_underline_btn = QPushButton("U")
        self.results_underline_btn.setCheckable(True)
        underline_font = self.results_underline_btn.font()
        underline_font.setUnderline(True)
        self.results_underline_btn.setFont(underline_font)
        results_toolbar.addWidget(self.results_underline_btn)

        self.results_subscript_btn = QPushButton("x₂")
        self.results_subscript_btn.setCheckable(True)
        results_toolbar.addWidget(self.results_subscript_btn)

        self.results_superscript_btn = QPushButton("x²")
        self.results_superscript_btn.setCheckable(True)
        results_toolbar.addWidget(self.results_superscript_btn)

        self.results_bullet_btn = QPushButton("•")
        results_toolbar.addWidget(self.results_bullet_btn)

        results_toolbar.addStretch(1)

        # TLC Plates button (chemistry only) - opens dialog
        self.tlc_open_btn = QPushButton("TLC Plates")
        self.tlc_open_btn.setToolTip("Open TLC plate viewer and editor")
        self.tlc_open_btn.clicked.connect(self._open_tlc_dialog)
        results_toolbar.addWidget(self.tlc_open_btn)

        layout.addLayout(results_toolbar)

        self.results_edit = QTextEdit()
        self.results_edit.setMinimumHeight(280)
        self.results_edit.setPlaceholderText('Type "?" for reagent autofill')
        # Set default font to Times New Roman 12pt
        default_font = QFont("Times New Roman", 12)
        self.results_edit.setFont(default_font)
        # Set the default character format to maintain consistent font
        char_format = QTextCharFormat()
        char_format.setFont(default_font)
        self.results_edit.setCurrentCharFormat(char_format)
        # Install event filter to maintain consistent font size on new lines
        self.results_edit.installEventFilter(self)
        layout.addWidget(self.results_edit)

        # Reagent autocomplete state (triggered by '+' key)
        self._reagent_popup = None
        self._reagent_popup_active = False
        self._reagent_trigger_pos = -1
        self._reagent_filter_text = ""

        # Show all sections button (for restoring hidden NMR spectrum section)
        exp_show_all_row = QHBoxLayout()
        exp_show_all_row.addStretch(1)
        self.exp_show_all_sections_btn = QPushButton("Show all sections")
        self.exp_show_all_sections_btn.clicked.connect(self._exp_show_all_sections)
        exp_show_all_row.addWidget(self.exp_show_all_sections_btn)
        layout.addLayout(exp_show_all_row)

        # ¹H NMR Spectrum section (chemistry only, hideable)
        self.nmr_spectrum_box = QGroupBox("¹H NMR Spectrum")
        nmr_spec_layout = QVBoxLayout(self.nmr_spectrum_box)
        
        # Header with Hide section button
        nmr_header = QHBoxLayout()
        nmr_header.addStretch(1)
        self.nmr_spectrum_hide_btn = QPushButton("Hide section")
        self.nmr_spectrum_hide_btn.setFixedWidth(120)
        self.nmr_spectrum_hide_btn.clicked.connect(self._hide_nmr_spectrum_section)
        nmr_header.addWidget(self.nmr_spectrum_hide_btn)
        nmr_spec_layout.addLayout(nmr_header)
        
        self.nmr_spectrum_image = ClickableLabel("No image - paste screenshot from clipboard")
        self.nmr_spectrum_image.setAlignment(Qt.AlignCenter)
        self.nmr_spectrum_image.setMinimumHeight(200)
        self.nmr_spectrum_image.setStyleSheet(
            "border: 1px solid #ccc; background-color: #f9f9f9;"
        )
        self.nmr_spectrum_image.clicked.connect(
            lambda: self._open_image_viewer(getattr(self, "_nmr_spectrum_pixmap", None), "¹H NMR Spectrum")
        )
        nmr_spec_layout.addWidget(self.nmr_spectrum_image)
        
        nmr_spec_btns = QHBoxLayout()
        self.nmr_spectrum_paste_btn = QPushButton("Paste screenshot")
        self.nmr_spectrum_paste_btn.clicked.connect(self._paste_nmr_spectrum)
        self.nmr_spectrum_remove_btn = QPushButton("Remove image")
        self.nmr_spectrum_remove_btn.clicked.connect(self._remove_nmr_spectrum)
        nmr_spec_btns.addWidget(self.nmr_spectrum_paste_btn)
        nmr_spec_btns.addWidget(self.nmr_spectrum_remove_btn)
        nmr_spec_btns.addStretch(1)
        nmr_spec_layout.addLayout(nmr_spec_btns)
        
        layout.addWidget(self.nmr_spectrum_box)

        # Biology yield summary fields (only shown for biology experiments)
        self.bio_yield_group = QWidget()
        yield_row = QHBoxLayout(self.bio_yield_group)
        yield_row.setContentsMargins(0, 0, 0, 0)
        yield_row.setSpacing(8)

        # Biomass yield (g/L)
        self.bio_biomass_yield_label = QLabel("Biomass yield")
        self.bio_biomass_yield_edit = QLineEdit()
        yield_row.addWidget(self.bio_biomass_yield_label)
        yield_row.addWidget(self.bio_biomass_yield_edit)

        # Protein yield (mg/L)
        self.bio_protein_yield_label = QLabel("Protein yield")
        self.bio_protein_yield_edit = QLineEdit()
        yield_row.addWidget(self.bio_protein_yield_label)
        yield_row.addWidget(self.bio_protein_yield_edit)

        # Protein concentration (mg/mL)
        self.bio_enzyme_conc_label = QLabel("Protein concentration")
        self.bio_enzyme_conc_edit = QLineEdit()
        yield_row.addWidget(self.bio_enzyme_conc_label)
        yield_row.addWidget(self.bio_enzyme_conc_edit)

        # Specific activity (U/mg)
        self.bio_specific_activity_label = QLabel("Specific activity")
        self.bio_specific_activity_edit = QLineEdit()
        yield_row.addWidget(self.bio_specific_activity_label)
        yield_row.addWidget(self.bio_specific_activity_edit)

        layout.addWidget(self.bio_yield_group)

        # Biology screenshot section: SDS-PAGE
        self.bio_sds_label = QLabel("SDS-PAGE")
        layout.addWidget(self.bio_sds_label)

        self.bio_sds_image = ClickableLabel("No image")
        self.bio_sds_image.setAlignment(Qt.AlignCenter)
        self.bio_sds_image.setMinimumHeight(180)
        self.bio_sds_image.setFrameShape(QFrame.StyledPanel)
        layout.addWidget(self.bio_sds_image)

        sds_btns = QHBoxLayout()
        self.bio_sds_paste_btn = QPushButton("Paste (from Clipboard)")
        self.bio_sds_copy_btn = QPushButton("Copy Image")
        self.bio_sds_download_btn = QPushButton("Download Image")
        self.bio_sds_clear_btn = QPushButton("Clear Image")
        sds_btns.addWidget(self.bio_sds_paste_btn)
        sds_btns.addWidget(self.bio_sds_copy_btn)
        sds_btns.addWidget(self.bio_sds_download_btn)
        sds_btns.addWidget(self.bio_sds_clear_btn)
        sds_btns.addStretch(1)
        layout.addLayout(sds_btns)

        # Biology screenshot section: Äkta Chromatogram
        self.bio_akta_label = QLabel("Äkta Chromatogram")
        layout.addWidget(self.bio_akta_label)

        self.bio_akta_image = ClickableLabel("No image")
        self.bio_akta_image.setAlignment(Qt.AlignCenter)
        self.bio_akta_image.setMinimumHeight(180)
        self.bio_akta_image.setFrameShape(QFrame.StyledPanel)
        layout.addWidget(self.bio_akta_image)

        akta_btns = QHBoxLayout()
        self.bio_akta_paste_btn = QPushButton("Paste (from Clipboard)")
        self.bio_akta_copy_btn = QPushButton("Copy Image")
        self.bio_akta_download_btn = QPushButton("Download Image")
        self.bio_akta_clear_btn = QPushButton("Clear Image")
        akta_btns.addWidget(self.bio_akta_paste_btn)
        akta_btns.addWidget(self.bio_akta_copy_btn)
        akta_btns.addWidget(self.bio_akta_download_btn)
        akta_btns.addWidget(self.bio_akta_clear_btn)
        akta_btns.addStretch(1)
        layout.addLayout(akta_btns)

        # Wire yield field unit handlers
        self.bio_biomass_yield_edit.editingFinished.connect(self._bio_biomass_yield_units)
        self.bio_protein_yield_edit.editingFinished.connect(self._bio_protein_yield_units)
        self.bio_enzyme_conc_edit.editingFinished.connect(self._bio_enzyme_conc_units)
        self.bio_specific_activity_edit.editingFinished.connect(self._bio_specific_activity_units)

        # Save experiment when biology yield fields are edited
        self.bio_biomass_yield_edit.editingFinished.connect(self._save_experiment_fields)
        self.bio_protein_yield_edit.editingFinished.connect(self._save_experiment_fields)
        self.bio_enzyme_conc_edit.editingFinished.connect(self._save_experiment_fields)
        self.bio_specific_activity_edit.editingFinished.connect(self._save_experiment_fields)

        # Wire biology screenshot buttons
        self.bio_sds_paste_btn.clicked.connect(self._bio_sds_paste_from_clipboard)
        self.bio_sds_copy_btn.clicked.connect(self._bio_sds_copy_to_clipboard)
        self.bio_sds_download_btn.clicked.connect(self._bio_sds_download_image)
        self.bio_sds_clear_btn.clicked.connect(self._bio_sds_clear_image)

        self.bio_akta_paste_btn.clicked.connect(self._bio_akta_paste_from_clipboard)
        self.bio_akta_copy_btn.clicked.connect(self._bio_akta_copy_to_clipboard)
        self.bio_akta_download_btn.clicked.connect(self._bio_akta_download_image)
        self.bio_akta_clear_btn.clicked.connect(self._bio_akta_clear_image)

        # Clicking on the biology image panels opens a larger viewer
        self.bio_sds_image.clicked.connect(
            lambda: self._open_image_viewer(getattr(self, "_bio_sds_pixmap", None), "SDS-PAGE")
        )
        self.bio_akta_image.clicked.connect(
            lambda: self._open_image_viewer(getattr(self, "_bio_akta_pixmap", None), "Äkta chromatogram")
        )

        # Wire up results formatting actions
        self.results_font_size_combo.currentTextChanged.connect(
            self._results_set_font_size
        )
        self.results_bold_btn.toggled.connect(self._results_set_bold)
        self.results_italic_btn.toggled.connect(self._results_set_italic)
        self.results_underline_btn.toggled.connect(self._results_set_underline)
        self.results_subscript_btn.toggled.connect(self._results_set_subscript)
        self.results_superscript_btn.toggled.connect(self._results_set_superscript)
        self.results_bullet_btn.clicked.connect(self._results_toggle_bullet_list)
        # Update button states when cursor moves
        self.results_edit.cursorPositionChanged.connect(self._update_results_format_buttons)

        # Keyboard shortcuts for text formatting (Ctrl+B, Ctrl+I, Ctrl+U)
        bold_shortcut = QShortcut(QKeySequence("Ctrl+B"), self)
        bold_shortcut.activated.connect(self._toggle_bold)
        italic_shortcut = QShortcut(QKeySequence("Ctrl+I"), self)
        italic_shortcut.activated.connect(self._toggle_italic)
        underline_shortcut = QShortcut(QKeySequence("Ctrl+U"), self)
        underline_shortcut.activated.connect(self._toggle_underline)

        self.title_edit.editingFinished.connect(self._save_experiment_fields)
        self.date_edit.editingFinished.connect(self._save_experiment_fields)
        self.results_edit.textChanged.connect(self._save_results_only)

        layout.addStretch(1)

    def _results_merge_format_on_selection(self, fmt: QTextCharFormat):
        """Apply a character format to the current selection or word under cursor.

        The formatting is applied to whichever QTextEdit currently has focus.
        If none has focus, it defaults to the main Observations editor.
        """
        editor = None
        fw = QApplication.focusWidget()
        if isinstance(fw, QTextEdit):
            editor = fw
        else:
            editor = self.results_edit

        cursor = editor.textCursor()
        if not cursor.hasSelection():
            cursor.select(QTextCursor.WordUnderCursor)
        cursor.mergeCharFormat(fmt)
        editor.mergeCurrentCharFormat(fmt)
        # Clear selection after applying format
        cursor.clearSelection()
        editor.setTextCursor(cursor)

    def _update_results_format_buttons(self):
        """Update formatting button states based on current cursor position."""
        cursor = self.results_edit.textCursor()
        fmt = cursor.charFormat()
        # Block signals to prevent triggering formatting changes
        self.results_bold_btn.blockSignals(True)
        self.results_italic_btn.blockSignals(True)
        self.results_underline_btn.blockSignals(True)
        self.results_subscript_btn.blockSignals(True)
        self.results_superscript_btn.blockSignals(True)
        try:
            self.results_bold_btn.setChecked(fmt.fontWeight() == QFont.Bold)
            self.results_italic_btn.setChecked(fmt.fontItalic())
            self.results_underline_btn.setChecked(fmt.fontUnderline())
            vert = fmt.verticalAlignment()
            self.results_subscript_btn.setChecked(vert == QTextCharFormat.AlignSubScript)
            self.results_superscript_btn.setChecked(vert == QTextCharFormat.AlignSuperScript)
        finally:
            self.results_bold_btn.blockSignals(False)
            self.results_italic_btn.blockSignals(False)
            self.results_underline_btn.blockSignals(False)
            self.results_subscript_btn.blockSignals(False)
            self.results_superscript_btn.blockSignals(False)

    def _results_set_font_size(self, text: str):
        try:
            size = int(text)
        except Exception:
            return
        fmt = QTextCharFormat()
        fmt.setFontPointSize(size)
        self._results_merge_format_on_selection(fmt)

    def _apply_font_size_to_current_line(self, size: int):
        """Apply the specified font size to the current cursor position.

        This is called after pressing Enter to ensure the new line
        maintains consistent font sizing.
        """
        if not hasattr(self, 'results_edit'):
            return
        cursor = self.results_edit.textCursor()
        fmt = QTextCharFormat()
        fmt.setFontPointSize(size)
        cursor.mergeCharFormat(fmt)
        self.results_edit.mergeCurrentCharFormat(fmt)

    def _results_set_bold(self, checked: bool):
        fmt = QTextCharFormat()
        fmt.setFontWeight(QFont.Bold if checked else QFont.Normal)
        self._results_merge_format_on_selection(fmt)

    def _results_set_italic(self, checked: bool):
        fmt = QTextCharFormat()
        fmt.setFontItalic(checked)
        self._results_merge_format_on_selection(fmt)

    def _results_set_underline(self, checked: bool):
        fmt = QTextCharFormat()
        fmt.setFontUnderline(checked)
        self._results_merge_format_on_selection(fmt)

    def _toggle_bold(self):
        """Toggle bold formatting via keyboard shortcut."""
        fw = QApplication.focusWidget()
        if isinstance(fw, QTextEdit):
            cursor = fw.textCursor()
            is_bold = cursor.charFormat().fontWeight() == QFont.Bold
            self.results_bold_btn.setChecked(not is_bold)

    def _toggle_italic(self):
        """Toggle italic formatting via keyboard shortcut."""
        fw = QApplication.focusWidget()
        if isinstance(fw, QTextEdit):
            cursor = fw.textCursor()
            is_italic = cursor.charFormat().fontItalic()
            self.results_italic_btn.setChecked(not is_italic)

    def _toggle_underline(self):
        """Toggle underline formatting via keyboard shortcut."""
        fw = QApplication.focusWidget()
        if isinstance(fw, QTextEdit):
            cursor = fw.textCursor()
            is_underline = cursor.charFormat().fontUnderline()
            self.results_underline_btn.setChecked(not is_underline)

    def _results_set_subscript(self, checked: bool):
        # Turn off superscript if subscript is enabled
        if checked and self.results_superscript_btn.isChecked():
            self.results_superscript_btn.setChecked(False)
        
        # Check if focus is on a QLineEdit (e.g., table cell editor)
        fw = QApplication.focusWidget()
        if isinstance(fw, QLineEdit):
            self._apply_unicode_subscript(fw)
            return
        
        fmt = QTextCharFormat()
        if checked:
            fmt.setVerticalAlignment(QTextCharFormat.AlignSubScript)
        else:
            fmt.setVerticalAlignment(QTextCharFormat.AlignNormal)
        self._results_merge_format_on_selection(fmt)

    def _results_set_superscript(self, checked: bool):
        # Turn off subscript if superscript is enabled
        if checked and self.results_subscript_btn.isChecked():
            self.results_subscript_btn.setChecked(False)
        
        # Check if focus is on a QLineEdit (e.g., table cell editor)
        fw = QApplication.focusWidget()
        if isinstance(fw, QLineEdit):
            self._apply_unicode_superscript(fw)
            return
        
        fmt = QTextCharFormat()
        if checked:
            fmt.setVerticalAlignment(QTextCharFormat.AlignSuperScript)
        else:
            fmt.setVerticalAlignment(QTextCharFormat.AlignNormal)
        self._results_merge_format_on_selection(fmt)

    def _apply_unicode_subscript(self, line_edit: QLineEdit):
        """Convert selected text to Unicode subscript characters in a QLineEdit."""
        subscript_map = {
            '0': '₀', '1': '₁', '2': '₂', '3': '₃', '4': '₄',
            '5': '₅', '6': '₆', '7': '₇', '8': '₈', '9': '₉',
            '+': '₊', '-': '₋', '=': '₌', '(': '₍', ')': '₎',
            'a': 'ₐ', 'e': 'ₑ', 'h': 'ₕ', 'i': 'ᵢ', 'j': 'ⱼ',
            'k': 'ₖ', 'l': 'ₗ', 'm': 'ₘ', 'n': 'ₙ', 'o': 'ₒ',
            'p': 'ₚ', 'r': 'ᵣ', 's': 'ₛ', 't': 'ₜ', 'u': 'ᵤ',
            'v': 'ᵥ', 'x': 'ₓ',
        }
        if line_edit.hasSelectedText():
            sel = line_edit.selectedText()
            converted = ''.join(subscript_map.get(c, c) for c in sel)
            line_edit.insert(converted)

    def _apply_unicode_superscript(self, line_edit: QLineEdit):
        """Convert selected text to Unicode superscript characters in a QLineEdit."""
        superscript_map = {
            '0': '⁰', '1': '¹', '2': '²', '3': '³', '4': '⁴',
            '5': '⁵', '6': '⁶', '7': '⁷', '8': '⁸', '9': '⁹',
            '+': '⁺', '-': '⁻', '=': '⁼', '(': '⁽', ')': '⁾',
            'a': 'ᵃ', 'b': 'ᵇ', 'c': 'ᶜ', 'd': 'ᵈ', 'e': 'ᵉ',
            'f': 'ᶠ', 'g': 'ᵍ', 'h': 'ʰ', 'i': 'ⁱ', 'j': 'ʲ',
            'k': 'ᵏ', 'l': 'ˡ', 'm': 'ᵐ', 'n': 'ⁿ', 'o': 'ᵒ',
            'p': 'ᵖ', 'r': 'ʳ', 's': 'ˢ', 't': 'ᵗ', 'u': 'ᵘ',
            'v': 'ᵛ', 'w': 'ʷ', 'x': 'ˣ', 'y': 'ʸ', 'z': 'ᶻ',
        }
        if line_edit.hasSelectedText():
            sel = line_edit.selectedText()
            converted = ''.join(superscript_map.get(c, c) for c in sel)
            line_edit.insert(converted)

    def _results_toggle_bullet_list(self):
        cursor = self.results_edit.textCursor()
        cursor.beginEditBlock()
        current_list = cursor.currentList()
        if current_list is not None:
            # Remove list formatting
            current_list.remove(cursor.block())
        else:
            list_fmt = QTextListFormat()
            list_fmt.setStyle(QTextListFormat.ListDisc)
            list_fmt.setIndent(1)

            # Add spacing between bullet and text (6 character widths)
            # Calculate approximate width of six characters
            font_metrics = self.results_edit.fontMetrics()
            char_width = font_metrics.averageCharWidth()
            text_indent = char_width * 6

            # Set text indent to create space after the bullet
            block_fmt = cursor.blockFormat()
            block_fmt.setTextIndent(text_indent)
            cursor.setBlockFormat(block_fmt)

            cursor.createList(list_fmt)
        cursor.endEditBlock()
        # Set cursor and focus so user can start typing immediately
        self.results_edit.setTextCursor(cursor)
        self.results_edit.setFocus()

    def _refresh_table_headers(self):
        headers = [
            "ID",
            "Compound",
            "Mᵣ",
            "density",
            "volume",
            "mass",
            "mmol",
            "mM",
            "equiv",
            "Safety",
        ]
        self.components_table.setHorizontalHeaderLabels(headers)

    # ---------- Raw Data tab ----------
    def _build_tab_raw(self, parent: QWidget):
        parent.setAttribute(Qt.WA_TranslucentBackground)
        outer = QVBoxLayout(parent)

        top_row = QHBoxLayout()
        self.raw_show_all_sections_btn = QPushButton("Show all sections")
        self.raw_show_all_sections_btn.clicked.connect(self._raw_show_all_sections)
        top_row.addWidget(self.raw_show_all_sections_btn)
        self.raw_link_compound_btn = QPushButton("Link to Compound")
        self.raw_link_compound_btn.clicked.connect(self._raw_show_link_compound_panel)
        top_row.addWidget(self.raw_link_compound_btn)
        top_row.addStretch(1)
        outer.addLayout(top_row)

        # Linked compound display row
        link_display_row = QHBoxLayout()
        link_display_row.addWidget(QLabel("Linked Compound:"))
        self.raw_linked_compound_label = ClickableLabel("None")
        self.raw_linked_compound_label.setStyleSheet("color: gray;")
        self.raw_linked_compound_label.setCursor(Qt.PointingHandCursor)
        self.raw_linked_compound_label.clicked.connect(self._raw_navigate_to_linked_compound)
        link_display_row.addWidget(self.raw_linked_compound_label)
        self.raw_unlink_btn = QPushButton("Unlink")
        self.raw_unlink_btn.setFixedWidth(60)
        self.raw_unlink_btn.clicked.connect(self._raw_unlink_compound)
        self.raw_unlink_btn.hide()
        link_display_row.addWidget(self.raw_unlink_btn)
        link_display_row.addStretch(1)
        outer.addLayout(link_display_row)

        # Link to Compound panel (hidden by default)
        self.raw_link_panel = QWidget()
        link_layout = QVBoxLayout(self.raw_link_panel)
        link_layout.setContentsMargins(10, 10, 10, 10)

        link_layout.addWidget(QLabel("Select a compound to link to this experiment:"))

        self.raw_link_search = QLineEdit()
        self.raw_link_search.setPlaceholderText("Search compounds...")
        self.raw_link_search.textChanged.connect(self._raw_link_refresh_compound_list)
        link_layout.addWidget(self.raw_link_search)

        self.raw_link_compound_list = QListWidget()
        self.raw_link_compound_list.itemDoubleClicked.connect(self._raw_link_to_compound)
        link_layout.addWidget(self.raw_link_compound_list, 1)

        link_btn_row = QHBoxLayout()
        link_btn = QPushButton("Link")
        link_btn.clicked.connect(self._raw_link_to_compound)
        cancel_btn = QPushButton("Cancel")
        cancel_btn.clicked.connect(self._raw_hide_link_compound_panel)
        link_btn_row.addStretch(1)
        link_btn_row.addWidget(link_btn)
        link_btn_row.addWidget(cancel_btn)
        link_layout.addLayout(link_btn_row)

        self.raw_link_panel.hide()
        outer.addWidget(self.raw_link_panel)

        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        self.raw_scroll = scroll  # Store reference for show/hide
        outer.addWidget(scroll)

        content = QWidget()
        scroll.setWidget(content)
        layout = QVBoxLayout(content)
        layout.setContentsMargins(10, 10, 10, 10)
        layout.setSpacing(12)

        self.raw_boxes = {}
        self.raw_tables = {}

        for cat in RAW_CATEGORIES:
            box = QGroupBox(cat)
            self.raw_boxes[cat] = box
            v = QVBoxLayout(box)

            header = QHBoxLayout()
            header.addStretch(1)
            hide_btn = QPushButton("Hide section")
            hide_btn.setFixedWidth(120)
            hide_btn.clicked.connect(lambda _=False, c=cat: self._raw_hide_section(c))
            header.addWidget(hide_btn)
            v.addLayout(header)

            table = FileDropTableWidget(0, 2)
            table.setHorizontalHeaderLabels(["File", "Description"])
            table.horizontalHeader().setSectionResizeMode(
                0, QHeaderView.ResizeToContents
            )
            table.horizontalHeader().setSectionResizeMode(1, QHeaderView.Stretch)
            table.setSelectionBehavior(QTableWidget.SelectRows)
            table.setEditTriggers(
                QTableWidget.DoubleClicked
                | QTableWidget.EditKeyPressed
                | QTableWidget.SelectedClicked
            )
            # Ensure the first ~3 rows are fully visible; overflow can be scrolled.
            header_h = table.horizontalHeader().height()
            row_h = table.verticalHeader().defaultSectionSize()
            table.setMinimumHeight(header_h + row_h * 3 + 8)
            v.addWidget(table)

            self.raw_tables[cat] = table
            # Double-click a raw-data row to open the attached file
            table.cellDoubleClicked.connect(
                lambda _row, _col, c=cat: self._raw_open_selected(c)
            )
            table.cellChanged.connect(
                lambda row, col, c=cat: self._raw_table_cell_changed(c, row, col)
            )

            btns = QHBoxLayout()
            addb = QPushButton("Add File")
            openb = QPushButton("Open")
            downb = QPushButton("Download")
            delb = QPushButton("Remove")
            btns.addWidget(addb)
            btns.addWidget(openb)
            btns.addWidget(downb)
            btns.addWidget(delb)
            btns.addStretch(1)
            v.addLayout(btns)

            addb.clicked.connect(lambda _=False, c=cat: self._raw_add_file(c))
            openb.clicked.connect(lambda _=False, c=cat: self._raw_open_selected(c))
            downb.clicked.connect(lambda _=False, c=cat: self._raw_download_selected(c))
            delb.clicked.connect(lambda _=False, c=cat: self._raw_remove_selected(c))

            # Drag-and-drop directly onto the table area
            table.files_dropped.connect(
                lambda paths, c=cat: self._raw_import_files_from_paths(c, paths)
            )

            layout.addWidget(box)

        layout.addStretch(1)

    def _build_tab_refs(self, parent: QWidget):
        parent.setAttribute(Qt.WA_TranslucentBackground)
        layout = QVBoxLayout(parent)
        self.refs_table = FileDropTableWidget(0, 3)
        self.refs_table.setHorizontalHeaderLabels(["ID", "Reference", "Type"])
        self.refs_table.horizontalHeader().setSectionResizeMode(QHeaderView.Stretch)
        self.refs_table.setSelectionBehavior(QTableWidget.SelectRows)
        self.refs_table.setEditTriggers(QTableWidget.NoEditTriggers)
        self.refs_table.setColumnHidden(0, True)
        # Make each reference row tall enough to see the full attachment name
        self.refs_table.verticalHeader().setSectionResizeMode(
            QHeaderView.ResizeToContents
        )
        self.refs_table.verticalHeader().setMinimumSectionSize(60)
        layout.addWidget(self.refs_table, 1)
        # Double-click a reference row to open the attached file/link
        self.refs_table.cellDoubleClicked.connect(self._on_refs_cell_double_clicked)

        # Drag-and-drop files directly onto the references table
        self.refs_table.files_dropped.connect(self._refs_files_dropped)

        # Link / DOI field for the whole experiment
        link_row = QHBoxLayout()
        link_label = QLabel("Link / DOI:")
        # Use LinkLineEdit so Enter opens the link without triggering `editingFinished`.
        self.refs_link_edit = LinkLineEdit(on_enter=self._open_refs_link)
        self.refs_link_edit.setPlaceholderText(
            "Paste a link or DOI for this experiment…"
        )
        self.refs_link_open_btn = QPushButton("Open")
        link_row.addWidget(link_label)
        link_row.addWidget(self.refs_link_edit, 1)
        link_row.addWidget(self.refs_link_open_btn)
        layout.addLayout(link_row)

        btns = QHBoxLayout()
        self.add_ref_attach_only_btn = QPushButton("Add Attachment")
        self.open_ref_file_btn = QPushButton("Open Selected")
        self.download_ref_file_btn = QPushButton("Download")
        self.del_ref_btn = QPushButton("Remove Selected")

        btns.addWidget(self.add_ref_attach_only_btn)
        btns.addWidget(self.open_ref_file_btn)
        btns.addWidget(self.download_ref_file_btn)
        btns.addWidget(self.del_ref_btn)
        btns.addStretch(1)
        layout.addLayout(btns)

        self.refs_link_edit.editingFinished.connect(self._save_refs_link)
        # Enter-to-open is handled by LinkLineEdit (without triggering editingFinished).
        self.refs_link_open_btn.clicked.connect(self._open_refs_link)

        self.add_ref_attach_only_btn.clicked.connect(self._add_or_attach_ref_attachment)
        self.del_ref_btn.clicked.connect(self._delete_ref)
        self.open_ref_file_btn.clicked.connect(self._open_ref_file)
        self.download_ref_file_btn.clicked.connect(self._download_ref_file_to_desktop)

    def _setup_bio_combo(self, combo: QComboBox, options: list[str]):
            """Initialise a biology combo with a transient '[Please Select]' entry.

            The placeholder is shown initially, but once the user picks a real option
            it is removed from the list so it cannot be re-selected.
            """
            combo.clear()
            combo.addItem("[Please Select]")
            for opt in options:
                combo.addItem(opt)

            def _on_changed(idx: int, cb=combo):
                # When a real option is chosen for the first time, drop the placeholder
                # and keep the user's selection.
                if idx > 0 and cb.count() > 0 and cb.itemText(0) == "[Please Select]":
                    # Map current index to the same text after removing placeholder
                    text = cb.itemText(idx)
                    cb.blockSignals(True)
                    cb.removeItem(0)
                    # Find index of chosen text in new list
                    new_idx = cb.findText(text)
                    if new_idx >= 0:
                        cb.setCurrentIndex(new_idx)
                    cb.blockSignals(False)
                # After a genuine user change, persist the experiment if possible.
                if getattr(self, "_exp_save_guard", False):
                    return
                if getattr(self, "current_experiment_id", None) is None or getattr(self, "show_bin", False):
                    return
                try:
                    self._save_experiment_fields()
                except Exception:
                    # Saving should never crash the UI; ignore any unexpected errors here.
                    pass

            combo.currentIndexChanged.connect(_on_changed)

    def _bio_restore_combo(self, combo: QComboBox, value: str):
        """Restore a biology combo to a stored value.

        If 'value' is empty, prefer showing the '[Please Select]' placeholder
        when it is present. If a real value is given, select that option if found.
        """
        if combo is None:
            return
        combo.blockSignals(True)
        if not value:
            # No stored value: try to show the placeholder if available,
            # otherwise just select the first entry (if any).
            if combo.count() > 0:
                # If '[Please Select]' is present, it will usually be at index 0.
                idx = 0
                combo.setCurrentIndex(idx)
        else:
            idx = combo.findText(value)
            if idx >= 0:
                combo.setCurrentIndex(idx)
        combo.blockSignals(False)

    def _bio_format_yield_field(self, line_edit: QLineEdit, unit: str):
        """Ensure a numeric biology yield field has the given unit suffix."""
        if line_edit is None:
            return
        txt = line_edit.text().strip()
        if not txt:
            return
        # Attempt to normalise decimal text, but fall back gracefully
        try:
            norm = normalize_decimal_text(txt)
        except Exception:
            norm = txt
        if not norm:
            return

        lower = norm.lower().replace(" ", "")
        unit_norm = unit.lower().replace(" ", "")
        if lower.endswith(unit_norm):
            display = norm
        else:
            display = f"{norm} {unit}"

        old_guard = getattr(self, "_bio_yield_guard", False)
        self._bio_yield_guard = True
        try:
            line_edit.setText(display)
        finally:
            self._bio_yield_guard = old_guard

    def _bio_biomass_yield_units(self):
        if getattr(self, "_bio_yield_guard", False):
            return
        self._bio_format_yield_field(self.bio_biomass_yield_edit, "g/L")

    def _bio_protein_yield_units(self):
        if getattr(self, "_bio_yield_guard", False):
            return
        self._bio_format_yield_field(self.bio_protein_yield_edit, "mg/L")

    def _bio_enzyme_conc_units(self):
        if getattr(self, "_bio_yield_guard", False):
            return
        self._bio_format_yield_field(self.bio_enzyme_conc_edit, "mg/mL")

    def _bio_specific_activity_units(self):
        if getattr(self, "_bio_yield_guard", False):
            return
        self._bio_format_yield_field(self.bio_specific_activity_edit, "U/mg")

    # --- Biology screenshot helpers ---

    def _bio_get_clipboard_image(self):
        cb = QApplication.clipboard()
        img = cb.image()
        return img if not img.isNull() else None

    def _bio_sds_paste_from_clipboard(self):
        if self.current_experiment_id is None or self.show_bin:
            return
        img = self._bio_get_clipboard_image()
        if img is None:
            QMessageBox.information(self, "No image", "Clipboard does not contain an image.")
            return
        dst_dir = self._bio_image_dir_for_experiment()
        dst = dst_dir / "sds_page.png"
        if not img.save(str(dst), "PNG"):
            QMessageBox.warning(self, "Paste failed", "Could not save SDS-PAGE image.")
            return
        rel = dst.relative_to(self.paths.app_dir)
        # Persist path in DB (bio_sessions if active, else experiments)
        if self.current_bio_session_id is not None:
            self.db.update_bio_session(self.current_bio_session_id, bio_sds_image_path=str(rel))
        else:
            self.db.update_experiment(self.current_experiment_id, bio_sds_image_path=str(rel))
        pm = QPixmap.fromImage(img)
        self._bio_sds_pixmap = pm
        self.bio_sds_image.setBasePixmap(pm)
        self.bio_sds_image.setText("")
        self.status_label.setText("SDS-PAGE image pasted from clipboard.")

    def _bio_sds_copy_to_clipboard(self):
        pm = getattr(self, "_bio_sds_pixmap", None)
        if pm is None:
            return
        QApplication.clipboard().setImage(pm.toImage())

    def _bio_sds_download_image(self):
        pm = getattr(self, "_bio_sds_pixmap", None)
        if pm is None:
            QMessageBox.information(self, "No image", "There is no SDS-PAGE image to download.")
            return
        fn, _ = QFileDialog.getSaveFileName(
            self,
            "Save SDS-PAGE image",
            "",
            "PNG Images (*.png);;JPEG Images (*.jpg *.jpeg);;All Files (*)",
        )
        if not fn:
            return
        pm.save(fn)

    def _bio_sds_clear_image(self):
        self._bio_sds_pixmap = None
        self.bio_sds_image.setBasePixmap(None)
        self.bio_sds_image.clear()
        self.bio_sds_image.setText("No image")
        if self.current_bio_session_id is not None:
            self.db.update_bio_session(self.current_bio_session_id, bio_sds_image_path="")
        elif self.current_experiment_id is not None:
            self.db.update_experiment(self.current_experiment_id, bio_sds_image_path="")

    def _bio_akta_paste_from_clipboard(self):
        if self.current_experiment_id is None or self.show_bin:
            return
        img = self._bio_get_clipboard_image()
        if img is None:
            QMessageBox.information(self, "No image", "Clipboard does not contain an image.")
            return
        dst_dir = self._bio_image_dir_for_experiment()
        dst = dst_dir / "akta_chromatogram.png"
        if not img.save(str(dst), "PNG"):
            QMessageBox.warning(self, "Paste failed", "Could not save Äkta chromatogram image.")
            return
        rel = dst.relative_to(self.paths.app_dir)
        if self.current_bio_session_id is not None:
            self.db.update_bio_session(self.current_bio_session_id, bio_akta_image_path=str(rel))
        else:
            self.db.update_experiment(self.current_experiment_id, bio_akta_image_path=str(rel))
        pm = QPixmap.fromImage(img)
        self._bio_akta_pixmap = pm
        self.bio_akta_image.setBasePixmap(pm)
        self.bio_akta_image.setText("")
        self.status_label.setText("Äkta chromatogram image pasted from clipboard.")

    def _bio_akta_copy_to_clipboard(self):
        pm = getattr(self, "_bio_akta_pixmap", None)
        if pm is None:
            return
        QApplication.clipboard().setImage(pm.toImage())

    def _bio_akta_download_image(self):
        pm = getattr(self, "_bio_akta_pixmap", None)
        if pm is None:
            QMessageBox.information(self, "No image", "There is no Äkta chromatogram image to download.")
            return
        fn, _ = QFileDialog.getSaveFileName(
            self,
            "Save Äkta chromatogram image",
            "",
            "PNG Images (*.png);;JPEG Images (*.jpg *.jpeg);;All Files (*)",
        )
        if not fn:
            return
        pm.save(fn)

    def _bio_akta_clear_image(self):
        self._bio_akta_pixmap = None
        self.bio_akta_image.setBasePixmap(None)
        self.bio_akta_image.clear()
        self.bio_akta_image.setText("No image")
        if self.current_bio_session_id is not None:
            self.db.update_bio_session(self.current_bio_session_id, bio_akta_image_path="")
        elif self.current_experiment_id is not None:
            self.db.update_experiment(self.current_experiment_id, bio_akta_image_path="")

    # ---------- Vector Maps ----------
    def _goto_vector_map(self):
        """Open the vector map for the vector entered in bio_vector_edit."""
        vector_name = self.bio_vector_edit.currentText().strip()
        if not vector_name:
            # Open the vector maps manager to let user browse
            self._open_vector_maps_manager()
            return
        
        # Try to find a matching vector map
        vec = self.db.get_vector_map_by_name(vector_name)
        if vec:
            # Found - show the image
            self._show_vector_map_image(vec)
        else:
            # Not found - offer to create one or open manager
            reply = QMessageBox.question(
                self,
                "Vector Map Not Found",
                f"No vector map found for '{vector_name}'.\n\n"
                "Would you like to create a new vector map with this name?",
                QMessageBox.Yes | QMessageBox.No | QMessageBox.Cancel
            )
            if reply == QMessageBox.Yes:
                vec_id = self.db.create_vector_map(vector_name)
                # Open dialog to set image
                dlg = VectorMapsDialog(self.db, self.paths, self, select_mode=False, initial_search=vector_name)
                # Select the newly created vector
                for i in range(dlg.vector_list.count()):
                    item = dlg.vector_list.item(i)
                    if item.data(Qt.UserRole) == vec_id:
                        dlg.vector_list.setCurrentItem(item)
                        break
                dlg.exec()
                # Refresh dropdown after dialog closes
                self._refresh_bio_vector_dropdown()
            elif reply == QMessageBox.No:
                # Open manager to browse
                self._open_vector_maps_manager(initial_search=vector_name)
    
    def _show_vector_map_image(self, vec):
        """Display the vector map image in a viewer."""
        img_path = vec["image_path"] or ""
        if not img_path:
            QMessageBox.information(
                self, "No Image",
                f"Vector map '{vec['name']}' exists but has no image set.\n\n"
                "Opening Vector Maps Manager to add an image."
            )
            self._open_vector_maps_manager(initial_search=vec["name"])
            return
        
        abs_path = self.paths.app_dir / img_path
        if not abs_path.exists():
            QMessageBox.warning(
                self, "Image Not Found",
                f"The image file for '{vec['name']}' was not found."
            )
            return
        
        # Open in image viewer
        self._open_image_viewer(QPixmap(str(abs_path)), f"Vector Map: {vec['name']}")
    
    def _open_vector_maps_manager(self, initial_search=""):
        """Open the Vector Maps Manager dialog."""
        dlg = VectorMapsDialog(self.db, self.paths, self, select_mode=False, initial_search=initial_search)
        dlg.exec()
        # Refresh the vector dropdown after closing the manager
        self._refresh_bio_vector_dropdown()

    def _refresh_bio_vector_dropdown(self):
        """Refresh the bio_vector_edit dropdown with current vector map names."""
        if not hasattr(self, "bio_vector_edit"):
            return
        
        # Remember current text
        current_text = self.bio_vector_edit.currentText()
        
        # Block signals while updating
        self.bio_vector_edit.blockSignals(True)
        self.bio_vector_edit.clear()
        
        # Add empty option first
        self.bio_vector_edit.addItem("")
        
        # Get vector map names from database
        try:
            names = self.db.get_vector_map_names()
            for name in names:
                self.bio_vector_edit.addItem(name)
        except Exception:
            pass
        
        # Restore the current text
        self.bio_vector_edit.setCurrentText(current_text)
        self.bio_vector_edit.blockSignals(False)

    # ---------- Protein Profiles ----------

    def _open_enzyme_profiles_manager(self):
        """Open the Protein Profiles Manager dialog."""
        from dialogs import EnzymeProfilesDialog
        dlg = EnzymeProfilesDialog(self.db, parent=self)
        dlg.exec()
        # Refresh completer and dropdowns in case profiles/libraries were modified
        self._refresh_enzyme_completer()
        self._refresh_bio_vector_dropdown()
        self._refresh_bio_cell_line_dropdown()

    def _refresh_enzyme_completer(self):
        """Set up or refresh the QCompleter on the enzyme edit field."""
        if not hasattr(self, "bio_enzyme_edit"):
            return
        try:
            names = self.db.get_enzyme_profile_names()
        except Exception:
            names = []
        model = QStringListModel(names)
        comp = QCompleter(model, self.bio_enzyme_edit)
        comp.setCaseSensitivity(Qt.CaseInsensitive)
        comp.setFilterMode(Qt.MatchContains)
        comp.setCompletionMode(QCompleter.PopupCompletion)
        comp.setMaxVisibleItems(10)
        comp.activated.connect(self._on_enzyme_profile_selected)
        self.bio_enzyme_edit.setCompleter(comp)
        # Store refs to prevent garbage collection
        self.bio_enzyme_edit._completer = comp
        self.bio_enzyme_edit._model = model

    def _on_enzyme_profile_selected(self, name: str):
        """Autofill biology fields from the selected enzyme profile."""
        profile = self.db.get_enzyme_profile_by_name(name)
        if not profile:
            return
        self._exp_save_guard = True
        try:
            if profile["vector"]:
                self._refresh_bio_vector_dropdown()
                self.bio_vector_edit.setCurrentText(profile["vector"])
            if profile["cell_line"]:
                self._refresh_bio_cell_line_dropdown()
                self.bio_cell_line_edit.setCurrentText(profile["cell_line"])
            if profile["antibiotic"]:
                self._bio_restore_combo(self.bio_antibiotic_combo, profile["antibiotic"])
            if profile["expression_media"]:
                self._bio_restore_combo(
                    self.bio_expression_media_combo, profile["expression_media"]
                )
            if profile["induction"]:
                self._bio_restore_combo(self.bio_induction_combo, profile["induction"])
        finally:
            self._exp_save_guard = False
        self._save_experiment_fields()
        self.status_label.setText(f"Autofilled from protein profile: {name}")

    def _refresh_bio_cell_line_dropdown(self):
        """Refresh the bio_cell_line_edit dropdown with current cell line names."""
        if not hasattr(self, "bio_cell_line_edit"):
            return
        current_text = self.bio_cell_line_edit.currentText()
        self.bio_cell_line_edit.blockSignals(True)
        self.bio_cell_line_edit.clear()
        self.bio_cell_line_edit.addItem("")
        try:
            names = self.db.get_cell_line_names()
            for name in names:
                self.bio_cell_line_edit.addItem(name)
        except Exception:
            pass
        self.bio_cell_line_edit.setCurrentText(current_text)
        self.bio_cell_line_edit.blockSignals(False)

    def _open_cell_line_library(self):
        """Open the Cell Line Library dialog."""
        from dialogs import CellLineLibraryDialog
        dlg = CellLineLibraryDialog(self.db, parent=self)
        dlg.exec()
        self._refresh_bio_cell_line_dropdown()

    def _open_enzyme_info(self):
        """Open protein info/sequence dialog for the currently entered protein."""
        enzyme_name = self.bio_enzyme_edit.text().strip()
        if not enzyme_name:
            QMessageBox.information(
                self, "No protein",
                "Enter a protein name first, then click Protein Info.",
            )
            return
        profile = self.db.get_enzyme_profile_by_name(enzyme_name)
        if not profile:
            QMessageBox.information(
                self, "No profile found",
                f"No protein profile found for '{enzyme_name}'.\n"
                "Add one via the Manage button first.",
            )
            return
        from dialogs import EnzymeInfoDialog
        notes = profile["notes"] or ""
        dlg = EnzymeInfoDialog(self.db, int(profile["id"]), enzyme_name, notes, parent=self)
        dlg.exec()

    # ---------- ¹H NMR Spectrum Section ----------
    def _paste_nmr_spectrum(self):
        """Paste an image from clipboard into the ¹H NMR Spectrum section."""
        if self.current_experiment_id is None or self.show_bin:
            return
        img = self._bio_get_clipboard_image()
        if img is None:
            QMessageBox.information(self, "No image", "Clipboard does not contain an image.")
            return
        dst_dir = self._bio_image_dir_for_experiment()
        dst = dst_dir / "nmr_spectrum.png"
        if not img.save(str(dst), "PNG"):
            QMessageBox.warning(self, "Paste failed", "Could not save NMR spectrum image.")
            return
        rel = dst.relative_to(self.paths.app_dir)
        self.db.update_experiment(self.current_experiment_id, nmr_spectrum_image_path=str(rel))
        pm = QPixmap.fromImage(img)
        self._nmr_spectrum_pixmap = pm
        self.nmr_spectrum_image.setBasePixmap(pm)
        self.nmr_spectrum_image.setText("")
        self.status_label.setText("¹H NMR Spectrum image pasted from clipboard.")

    def _remove_nmr_spectrum(self):
        """Remove the ¹H NMR Spectrum image."""
        self._nmr_spectrum_pixmap = None
        self.nmr_spectrum_image.setBasePixmap(None)
        self.nmr_spectrum_image.clear()
        self.nmr_spectrum_image.setText("No image - paste screenshot from clipboard")
        if self.current_experiment_id is not None:
            self.db.update_experiment(self.current_experiment_id, nmr_spectrum_image_path="")
        self.status_label.setText("¹H NMR Spectrum image removed.")

    def _hide_nmr_spectrum_section(self):
        """Hide the ¹H NMR Spectrum section for this experiment."""
        if self.current_experiment_id is None:
            return
        self.db.update_experiment(self.current_experiment_id, nmr_spectrum_section_hidden=1)
        self.nmr_spectrum_box.setVisible(False)
        self.status_label.setText("¹H NMR Spectrum section hidden.")

    def _show_nmr_spectrum_section(self):
        """Show the ¹H NMR Spectrum section for this experiment."""
        if self.current_experiment_id is None:
            return
        self.db.update_experiment(self.current_experiment_id, nmr_spectrum_section_hidden=0)
        self.nmr_spectrum_box.setVisible(True)

    def _load_nmr_spectrum_image(self, rel_path: str):
        """Load the NMR spectrum image from the given relative path."""
        self._nmr_spectrum_pixmap = None
        self.nmr_spectrum_image.setBasePixmap(None)
        self.nmr_spectrum_image.setText("No image - paste screenshot from clipboard")
        if not rel_path:
            return
        abs_path = self.paths.app_dir / rel_path
        if abs_path.exists():
            pm = QPixmap(str(abs_path))
            if not pm.isNull():
                self._nmr_spectrum_pixmap = pm
                self.nmr_spectrum_image.setBasePixmap(pm)
                self.nmr_spectrum_image.setText("")

    # ---------- TLC Plates ----------
    def _open_tlc_dialog(self):
        """Open the TLC plates dialog for the current experiment."""
        if self.current_experiment_id is None:
            QMessageBox.information(self, "No experiment", "Select an experiment first.")
            return
        dialog = TLCDialog(self.db, self.current_experiment_id, self)
        dialog.exec()

    # ---------- Progress Reports ----------
    def _format_presentation_date(self, iso_date: str) -> str:
        """Convert ISO date (yyyy-MM-dd) to display format (e.g., 'Monday 15 January 2025')."""
        if not iso_date:
            return ""
        qdate = QDate.fromString(iso_date, "yyyy-MM-dd")
        if qdate.isValid():
            return qdate.toString("dddd d MMMM yyyy")
        # If not ISO format, return as-is
        return iso_date

    def _parse_display_date_to_iso(self, display_date: str) -> str:
        """Try to parse display date back to ISO format for storage."""
        if not display_date:
            return ""
        # Try ISO format first
        qdate = QDate.fromString(display_date, "yyyy-MM-dd")
        if qdate.isValid():
            return display_date
        # Try display format
        qdate = QDate.fromString(display_date, "dddd d MMMM yyyy")
        if qdate.isValid():
            return qdate.toString("yyyy-MM-dd")
        # Try other common formats
        for fmt in ["d MMMM yyyy", "MMMM d, yyyy", "d/M/yyyy", "M/d/yyyy"]:
            qdate = QDate.fromString(display_date, fmt)
            if qdate.isValid():
                return qdate.toString("yyyy-MM-dd")
        # Return as-is if unparseable
        return display_date

    def _format_report_display_text(self, display_date: str, title: str) -> str:
        """Format the display text for a report as 'Date - Title'."""
        if display_date and title:
            return f"{display_date} - {title}"
        elif display_date:
            return display_date
        elif title:
            return title
        return ""

    def _toggle_report_sort(self):
        """Toggle the sort order for progress reports."""
        if self.report_sort_btn.isChecked():
            self.report_sort_btn.setText("Sort: Date ↓")
            self.report_sort_btn.setToolTip("Newest first - click to show oldest first")
        else:
            self.report_sort_btn.setText("Sort: Date ↑")
            self.report_sort_btn.setToolTip("Oldest first - click to show newest first")
        self._refresh_report_list()

    def _refresh_report_list(self):
        """Refresh the list of progress reports in the left panel."""
        self.report_list.blockSignals(True)
        self.report_list.clear()
        # Get sort order from toggle button (checked = descending/newest first)
        descending = self.report_sort_btn.isChecked() if hasattr(self, "report_sort_btn") else True
        rows = self.db.list_progress_reports(descending=descending)
        for r in rows:
            # Display as "Date - Title" format
            iso_date = r["presentation_date"] or ""
            title = r["title"] or ""
            display_date = self._format_presentation_date(iso_date) if iso_date else ""
            display_text = self._format_report_display_text(display_date, title)
            if not display_text:
                display_text = "Untitled"
            it = QListWidgetItem(display_text)
            it.setData(Qt.UserRole, int(r["id"]))
            self.report_list.addItem(it)
        self.report_list.blockSignals(False)

        if self.report_list.count() == 0:
            self.current_report_id = None
            self._clear_report_editor()
            self._set_report_editor_enabled(False)
        elif self.report_list.currentRow() < 0:
            self.report_list.setCurrentRow(0)

    def _on_report_list_clicked(self, index):
        """Handle click on report list - clear selection if clicked on empty area."""
        if not index.isValid():
            self.report_list.clearSelection()
            self.report_list.setCurrentItem(None)
            self.current_report_id = None
            self._clear_report_editor()
            self._set_report_editor_enabled(False)
            self._show_reports_content(False)

    def _clear_report_editor(self):
        """Clear the report editor fields."""
        if not hasattr(self, "report_header_label"):
            return
        self.report_header_label.setText("No report selected.")
        self.report_date_edit.setText("")
        self.report_title_edit.setText("")
        self.report_desc_edit.blockSignals(True)
        self.report_desc_edit.setPlainText("")
        self.report_desc_edit.blockSignals(False)
        if hasattr(self, "_report_notes_timer"):
            self._report_notes_timer.stop()
        # Clear slide thumbnails
        if hasattr(self, "report_slides_layout"):
            while self.report_slides_layout.count():
                item = self.report_slides_layout.takeAt(0)
                if item.widget():
                    item.widget().deleteLater()

    def _set_report_editor_enabled(self, enabled: bool):
        """Enable or disable the report editor widgets."""
        if not hasattr(self, "report_date_edit"):
            return
        self.report_date_edit.setEnabled(enabled)
        self.report_date_cal_btn.setEnabled(enabled)
        self.report_title_edit.setEnabled(enabled)
        self.report_desc_edit.setEnabled(enabled)
        self.report_open_btn.setEnabled(enabled)
        if hasattr(self, "report_download_btn"):
            self.report_download_btn.setEnabled(enabled)
        # Slide buttons
        if hasattr(self, "report_paste_slide_btn"):
            self.report_paste_slide_btn.setEnabled(enabled)
        if hasattr(self, "report_add_slide_btn"):
            self.report_add_slide_btn.setEnabled(enabled)

    def _on_report_header_clicked(self, _event):
        """Handle click on the report header to return to background view."""
        # Clear selection and show background
        self.report_list.clearSelection()
        self.report_list.setCurrentItem(None)
        self.current_report_id = None
        self._clear_report_editor()
        self._set_report_editor_enabled(False)
        self._show_reports_content(False)
        # Refresh the background image
        self._update_reports_background()

    def _on_report_selected(self, current: QListWidgetItem, _previous: QListWidgetItem):
        """Handle selection of a report in the list."""
        if not current:
            self.current_report_id = None
            self._clear_report_editor()
            self._set_report_editor_enabled(False)
            # Show background, hide content
            self._show_reports_content(False)
            return

        # Guard: right panel widgets may not exist during initial build
        if not hasattr(self, "report_header_label"):
            return

        self.current_report_id = int(current.data(Qt.UserRole))
        r = self.db.get_progress_report(self.current_report_id)
        if not r:
            return

        # Stop any pending notes save timer
        if hasattr(self, "_report_notes_timer"):
            self._report_notes_timer.stop()

        iso_date = r["presentation_date"] or ""
        title = r["title"] or ""
        display_date = self._format_presentation_date(iso_date) if iso_date else ""

        # Header shows "Date - Title" or just one if other is missing
        header = self._format_report_display_text(display_date, title)
        if not header:
            header = Path(r["file_path"]).stem if r["file_path"] else "Untitled Report"
        self.report_header_label.setText(header)

        # Populate fields
        self.report_date_edit.setText(display_date)
        self.report_title_edit.setText(title)
        # Block signals to avoid triggering auto-save when loading
        self.report_desc_edit.blockSignals(True)
        self.report_desc_edit.setPlainText(r["description"] or "")
        self.report_desc_edit.blockSignals(False)
        self._set_report_editor_enabled(True)

        # Load slide images
        self._load_report_slides()

        # Show content, hide background
        self._show_reports_content(True)

    def _add_report(self):
        """Add a new progress report by selecting a PowerPoint file."""
        file_path, _ = QFileDialog.getOpenFileName(
            self,
            "Select PowerPoint File",
            "",
            "PowerPoint Files (*.pptx *.ppt);;All Files (*)"
        )
        if not file_path:
            return
        self._add_report_with_file(file_path)

    def _add_report_with_file(self, file_path: str):
        """Add a report with the given file, prompting for date via calendar popup."""
        # Read file content
        try:
            with open(file_path, "rb") as f:
                file_data = f.read()
        except Exception as e:
            QMessageBox.warning(self, "Error", f"Could not read file:\n{e}")
            return

        # Show calendar popup to pick the presentation date
        dlg = QDialog(self)
        dlg.setWindowTitle("Select Presentation Date")
        layout = QVBoxLayout(dlg)

        layout.addWidget(QLabel("When was/will this presentation be given?"))

        cal = QCalendarWidget(dlg)
        cal.setSelectedDate(QDate.currentDate())
        layout.addWidget(cal)

        btn_row = QHBoxLayout()
        ok_btn = QPushButton("OK")
        cancel_btn = QPushButton("Cancel")
        ok_btn.clicked.connect(dlg.accept)
        cancel_btn.clicked.connect(dlg.reject)
        btn_row.addStretch(1)
        btn_row.addWidget(ok_btn)
        btn_row.addWidget(cancel_btn)
        layout.addLayout(btn_row)

        if dlg.exec() != QDialog.Accepted:
            return

        iso_date = cal.selectedDate().toString("yyyy-MM-dd")
        # Use filename as initial title (user can change it later)
        file_name = Path(file_path).name
        title = Path(file_path).stem
        new_id = self.db.add_progress_report(
            title, file_path="", description="", presentation_date=iso_date,
            file_name=file_name, file_data=file_data
        )
        self._refresh_report_list()

        # Select the new report
        for i in range(self.report_list.count()):
            item = self.report_list.item(i)
            if item and int(item.data(Qt.UserRole)) == new_id:
                self.report_list.setCurrentRow(i)
                break

        # Auto-delete the original file after successful upload
        try:
            os.remove(file_path)
            self.status_label.setText("File uploaded and original deleted.")
        except Exception as e:
            QMessageBox.warning(self, "Error", f"Could not delete original file:\n{e}")

    def _delete_report(self):
        """Delete the selected progress report."""
        if not hasattr(self, "current_report_id") or self.current_report_id is None:
            QMessageBox.information(self, "No report", "Select a report first.")
            return

        r = self.db.get_progress_report(self.current_report_id)
        if r:
            iso_date = r["presentation_date"] or ""
            title = r["title"] or ""
            display_date = self._format_presentation_date(iso_date) if iso_date else ""
            display_name = self._format_report_display_text(display_date, title) or "this report"
        else:
            display_name = "this report"

        if QMessageBox.question(
            self, "Delete Report",
            f"Delete '{display_name}'?"
        ) != QMessageBox.Yes:
            return

        self.db.delete_progress_report(self.current_report_id)
        self.current_report_id = None
        self._refresh_report_list()

    def _on_report_date_changed(self):
        """Handle date editing finished."""
        if not hasattr(self, "current_report_id") or self.current_report_id is None:
            return
        entered_date = self.report_date_edit.text().strip()
        # Convert to ISO for storage (for chronological sorting)
        iso_date = self._parse_display_date_to_iso(entered_date)
        self.db.update_progress_report(self.current_report_id, presentation_date=iso_date)

        # Display formatted date
        display_date = self._format_presentation_date(iso_date) if iso_date else ""
        # Update the edit field to show formatted date (if we successfully parsed it)
        if iso_date and iso_date != entered_date:
            self.report_date_edit.setText(display_date)

        # Update header and list item with "Date - Title" format
        title = self.report_title_edit.text().strip()
        display_text = self._format_report_display_text(display_date, title)
        self.report_header_label.setText(display_text or "Untitled Report")

        for i in range(self.report_list.count()):
            item = self.report_list.item(i)
            if item and int(item.data(Qt.UserRole)) == self.current_report_id:
                item.setText(display_text or "Untitled")
                break

    def _on_report_title_changed(self):
        """Handle title editing finished."""
        if not hasattr(self, "current_report_id") or self.current_report_id is None:
            return
        title = self.report_title_edit.text().strip()
        self.db.update_progress_report(self.current_report_id, title=title)

        # Update header and list item with "Date - Title" format
        display_date = self.report_date_edit.text().strip()
        display_text = self._format_report_display_text(display_date, title)
        self.report_header_label.setText(display_text or "Untitled Report")

        for i in range(self.report_list.count()):
            item = self.report_list.item(i)
            if item and int(item.data(Qt.UserRole)) == self.current_report_id:
                item.setText(display_text or "Untitled")
                break

    def _pick_report_date(self):
        """Open a calendar dialog to pick the presentation date."""
        if not hasattr(self, "current_report_id") or self.current_report_id is None:
            return

        dlg = QDialog(self)
        dlg.setWindowTitle("Pick Date")
        layout = QVBoxLayout(dlg)

        cal = QCalendarWidget(dlg)
        # Try to parse existing date (could be display format or ISO)
        existing = self.report_date_edit.text().strip()
        if existing:
            # Try display format first, then ISO
            parsed = QDate.fromString(existing, "dddd d MMMM yyyy")
            if not parsed.isValid():
                parsed = QDate.fromString(existing, "yyyy-MM-dd")
            if parsed.isValid():
                cal.setSelectedDate(parsed)
        layout.addWidget(cal)

        btn_row = QHBoxLayout()
        ok_btn = QPushButton("OK")
        cancel_btn = QPushButton("Cancel")
        ok_btn.clicked.connect(dlg.accept)
        cancel_btn.clicked.connect(dlg.reject)
        btn_row.addStretch(1)
        btn_row.addWidget(ok_btn)
        btn_row.addWidget(cancel_btn)
        layout.addLayout(btn_row)

        if dlg.exec() == QDialog.Accepted:
            iso_date = cal.selectedDate().toString("yyyy-MM-dd")
            display_date = self._format_presentation_date(iso_date)
            self.report_date_edit.setText(display_date)
            # Store ISO format for sorting
            self.db.update_progress_report(self.current_report_id, presentation_date=iso_date)

            # Update header and list item with "Date - Title" format
            title = self.report_title_edit.text().strip()
            display_text = self._format_report_display_text(display_date, title)
            self.report_header_label.setText(display_text or "Untitled Report")
            for i in range(self.report_list.count()):
                item = self.report_list.item(i)
                if item and int(item.data(Qt.UserRole)) == self.current_report_id:
                    item.setText(display_text or "Untitled")
                    break

    def _on_report_notes_changed(self):
        """Handle notes text changed - start debounce timer for auto-save."""
        if not hasattr(self, "current_report_id") or self.current_report_id is None:
            return
        if hasattr(self, "_report_notes_timer"):
            self._report_notes_timer.start()  # Restart the timer

    def _open_report_file(self):
        """Open the PowerPoint file in the default application."""
        if not hasattr(self, "current_report_id") or self.current_report_id is None:
            return

        r = self.db.get_progress_report(self.current_report_id)
        if not r:
            QMessageBox.information(self, "No file", "No file attached to this report.")
            return

        # Check if file is stored in database
        file_record = self.db.get_progress_report_file(self.current_report_id)
        if file_record and file_record["file_data"]:
            # Extract to temp file and open
            file_name = file_record["file_name"] or "report.pptx"
            import tempfile
            temp_dir = tempfile.gettempdir()
            temp_path = Path(temp_dir) / f"chemjournal_{self.current_report_id}_{file_name}"
            try:
                with open(temp_path, "wb") as f:
                    f.write(file_record["file_data"])
                os.startfile(str(temp_path))
            except Exception as e:
                QMessageBox.warning(self, "Error", f"Could not open file:\n{e}")
            return

        # Fall back to legacy file_path for older reports
        if not r["file_path"]:
            QMessageBox.information(self, "No file", "No file attached to this report.")
            return

        file_path = Path(r["file_path"])
        if not file_path.exists():
            QMessageBox.warning(
                self, "File not found",
                f"The file no longer exists:\n{file_path}"
            )
            return

        os.startfile(str(file_path))

    def _download_report_file(self):
        """Download/save the PowerPoint file to a user-selected location."""
        if not hasattr(self, "current_report_id") or self.current_report_id is None:
            return

        r = self.db.get_progress_report(self.current_report_id)
        if not r:
            QMessageBox.information(self, "No file", "No file attached to this report.")
            return

        # Check if file is stored in database
        file_record = self.db.get_progress_report_file(self.current_report_id)
        if file_record and file_record["file_data"]:
            # Get original filename for save dialog
            original_name = file_record["file_name"] or "presentation.pptx"
            save_path, _ = QFileDialog.getSaveFileName(
                self,
                "Save Presentation",
                str(Path(desktop_dir()) / original_name),
                "PowerPoint Files (*.pptx *.ppt);;All Files (*)"
            )
            if save_path:
                try:
                    with open(save_path, "wb") as f:
                        f.write(file_record["file_data"])
                    self.status_label.setText(f"Saved to {Path(save_path).name}")
                except Exception as e:
                    QMessageBox.warning(self, "Error", f"Could not save file:\n{e}")
            return

        # Fall back to legacy file_path for older reports
        if not r["file_path"]:
            QMessageBox.information(self, "No file", "No file attached to this report.")
            return

        source_path = Path(r["file_path"])
        if not source_path.exists():
            QMessageBox.warning(
                self, "File not found",
                f"The file no longer exists:\n{source_path}"
            )
            return

        # Copy to user-selected location
        save_path, _ = QFileDialog.getSaveFileName(
            self,
            "Save Presentation",
            str(Path(desktop_dir()) / source_path.name),
            "PowerPoint Files (*.pptx *.ppt);;All Files (*)"
        )
        if save_path:
            try:
                shutil.copy2(source_path, save_path)
                self.status_label.setText(f"Saved to {Path(save_path).name}")
            except Exception as e:
                QMessageBox.warning(self, "Error", f"Could not save file:\n{e}")

    def _save_report_notes(self):
        """Save the description/notes for the selected report."""
        if not hasattr(self, "current_report_id") or self.current_report_id is None:
            return
        desc = self.report_desc_edit.toPlainText()
        self.db.update_progress_report(self.current_report_id, description=desc)
        self.status_label.setText("Report notes saved.")

    # ---- Progress Report Slide Methods ----
    def _report_slides_drag_enter(self, event):
        """Accept drag events for image files."""
        if event.mimeData().hasUrls() or event.mimeData().hasImage():
            event.acceptProposedAction()
        else:
            event.ignore()

    def _report_slides_drop(self, event):
        """Handle dropped images or image files."""
        if not hasattr(self, "current_report_id") or self.current_report_id is None:
            QMessageBox.information(self, "No report", "Select a progress report first.")
            event.ignore()
            return

        mime = event.mimeData()

        # Handle dropped image directly
        if mime.hasImage():
    
            from PySide6.QtCore import QBuffer, QIODevice
            image = QImage(mime.imageData())
            if not image.isNull():
                buffer = QBuffer()
                buffer.open(QIODevice.WriteOnly)
                image.save(buffer, "PNG")
                image_data = bytes(buffer.data())
                self._add_report_slide(image_data)
                event.acceptProposedAction()
                return

        # Handle dropped files
        if mime.hasUrls():
            for url in mime.urls():
                file_path = url.toLocalFile()
                if file_path:
                    ext = Path(file_path).suffix.lower()
                    if ext in [".png", ".jpg", ".jpeg", ".gif", ".bmp", ".webp"]:
                        try:
                            with open(file_path, "rb") as f:
                                image_data = f.read()
                            self._add_report_slide(image_data)
                        except Exception as e:
                            QMessageBox.warning(self, "Error", f"Could not read image:\n{e}")
            event.acceptProposedAction()
            return

        event.ignore()

    def _paste_report_slide(self):
        """Paste an image from clipboard as a slide."""
        if not hasattr(self, "current_report_id") or self.current_report_id is None:
            QMessageBox.information(self, "No report", "Select a progress report first.")
            return

        clipboard = QApplication.clipboard()
        mime = clipboard.mimeData()

        if mime.hasImage():
    
            from PySide6.QtCore import QBuffer, QIODevice
            image = QImage(mime.imageData())
            if not image.isNull():
                buffer = QBuffer()
                buffer.open(QIODevice.WriteOnly)
                image.save(buffer, "PNG")
                image_data = bytes(buffer.data())
                self._add_report_slide(image_data)
                return

        QMessageBox.information(self, "No image", "No image found in clipboard.")

    def _add_report_slide_from_file(self):
        """Add a slide image from a file."""
        if not hasattr(self, "current_report_id") or self.current_report_id is None:
            QMessageBox.information(self, "No report", "Select a progress report first.")
            return

        file_paths, _ = QFileDialog.getOpenFileNames(
            self,
            "Select Image(s)",
            "",
            "Images (*.png *.jpg *.jpeg *.gif *.bmp *.webp);;All Files (*)"
        )

        for file_path in file_paths:
            try:
                with open(file_path, "rb") as f:
                    image_data = f.read()
                self._add_report_slide(image_data)
            except Exception as e:
                QMessageBox.warning(self, "Error", f"Could not read {file_path}:\n{e}")

    def _add_report_slide(self, image_data: bytes):
        """Add a slide image to the current report."""
        if not hasattr(self, "current_report_id") or self.current_report_id is None:
            return

        self.db.add_report_slide(self.current_report_id, image_data)
        self._load_report_slides()
        self.status_label.setText("Slide added.")

    def _load_report_slides(self):
        """Load and display slides for the current report."""
        # Clear existing thumbnails
        if hasattr(self, "report_slides_layout"):
            while self.report_slides_layout.count():
                item = self.report_slides_layout.takeAt(0)
                if item.widget():
                    item.widget().deleteLater()

        if not hasattr(self, "current_report_id") or self.current_report_id is None:
            return

        slides = self.db.get_report_slides(self.current_report_id)
        for slide in slides:
            slide_id = slide["id"]
            image_data = slide["image_data"]

            # Create thumbnail widget
            thumb_widget = QWidget()
            thumb_widget.setFixedSize(120, 100)
            thumb_layout = QVBoxLayout(thumb_widget)
            thumb_layout.setContentsMargins(2, 2, 2, 2)
            thumb_layout.setSpacing(2)

            # Thumbnail label
            thumb_label = ClickableLabel()
            thumb_label.setFixedSize(116, 76)
            thumb_label.setAlignment(Qt.AlignCenter)
            thumb_label.setStyleSheet("QLabel { border: 1px solid #ccc; background: palette(base); }")

            # Load and scale image
            pix = QPixmap()
            pix.loadFromData(image_data)
            if not pix.isNull():
                scaled = pix.scaled(114, 74, Qt.KeepAspectRatio, Qt.SmoothTransformation)
                thumb_label.setPixmap(scaled)

            # Store slide_id and image_data for click handler
            thumb_label.slide_id = slide_id
            thumb_label.image_data = image_data
            thumb_label.clicked.connect(lambda checked=False, sid=slide_id, data=image_data: self._view_report_slide(sid, data))

            # Context menu for delete
            thumb_label.setContextMenuPolicy(Qt.CustomContextMenu)
            thumb_label.customContextMenuRequested.connect(
                lambda pos, sid=slide_id, widget=thumb_label: self._show_slide_context_menu(pos, sid, widget)
            )

            thumb_layout.addWidget(thumb_label)

            # Slide number label
            slide_num = slide["slide_order"] + 1
            num_label = QLabel(f"Slide {slide_num}")
            num_label.setAlignment(Qt.AlignCenter)
            num_label.setStyleSheet("font-size: 10px; color: #666;")
            thumb_layout.addWidget(num_label)

            self.report_slides_layout.addWidget(thumb_widget)

    def _view_report_slide(self, slide_id: int, image_data: bytes):
        """View a slide image in full size."""
        pix = QPixmap()
        pix.loadFromData(image_data)
        if pix.isNull():
            QMessageBox.warning(self, "Error", "Could not load image.")
            return
        self._open_image_viewer(pix, f"Slide {slide_id}")

    def _show_slide_context_menu(self, pos, slide_id: int, widget: QWidget):
        """Show context menu for a slide thumbnail."""
        menu = QMenu(self)
        delete_action = menu.addAction("Delete Slide")
        action = menu.exec(widget.mapToGlobal(pos))
        if action == delete_action:
            reply = QMessageBox.question(
                self, "Delete Slide",
                "Delete this slide image?",
                QMessageBox.Yes | QMessageBox.No
            )
            if reply == QMessageBox.Yes:
                self.db.delete_report_slide(slide_id)
                self._load_report_slides()
                self.status_label.setText("Slide deleted.")

    def _global_undo(self):
        """Global Ctrl+Z: call undo() on the focused widget, if supported."""
        w = QApplication.focusWidget()
        if w is not None and hasattr(w, "undo"):
            try:
                w.undo()
            except Exception:
                pass

    def _apply_experiment_kind_ui(self):
        """Show/hide widgets depending on whether the current experiment is chemistry or biology."""
        is_bio = getattr(self, "current_experiment_kind", "chemistry") == "biology"

        # Raw Data tab: hide for biology, show for chemistry
        try:
            idx_raw = self.tabs.indexOf(self.tab_raw)
            # setTabVisible is available in Qt 5.15+; fall back to setTabEnabled if needed
            try:
                self.tabs.setTabVisible(idx_raw, not is_bio)
            except AttributeError:
                self.tabs.setTabEnabled(idx_raw, not is_bio)
        except Exception:
            pass

        # Chemistry-only widgets (reaction scheme + components table)
        chem_only_widgets = [
            getattr(self, "scheme_label", None),
            getattr(self, "scheme_preview", None),
            getattr(self, "scheme_paste_btn", None),
            getattr(self, "scheme_clear_btn", None),
            getattr(self, "scheme_attach_chemdraw_btn", None),
            getattr(self, "scheme_open_chemdraw_btn", None),
            getattr(self, "scheme_download_chemdraw_btn", None),
            getattr(self, "scheme_delete_chemdraw_btn", None),
            getattr(self, "scheme_chemdraw_label", None),
            getattr(self, "components_table", None),
            getattr(self, "comp_add_btn", None),
            getattr(self, "comp_del_btn", None),
            getattr(self, "comp_up_btn", None),
            getattr(self, "comp_down_btn", None),
            getattr(self, "comp_link_reagent_btn", None),
            getattr(self, "yield_product_label", None),
            getattr(self, "yield_product_mr_edit", None),
            getattr(self, "yield_actual_mass_edit", None),
            getattr(self, "yield_percentage_display", None),
            getattr(self, "nmr_spectrum_box", None),
            getattr(self, "tlc_open_btn", None),
        ]
        for w in chem_only_widgets:
            if w is not None:
                w.setVisible(not is_bio)

        # Biology-only widgets (metadata rows and future screenshot areas)
        bio_widgets = [
            getattr(self, "bio_enzyme_label", None),
            getattr(self, "bio_enzyme_edit", None),
            getattr(self, "bio_enzyme_info_btn", None),
            getattr(self, "bio_enzyme_manage_btn", None),
            getattr(self, "bio_vector_label", None),
            getattr(self, "bio_vector_edit", None),
            getattr(self, "bio_vector_goto_btn", None),
            getattr(self, "bio_vector_manage_btn", None),
            getattr(self, "bio_cell_line_label", None),
            getattr(self, "bio_cell_line_edit", None),
            getattr(self, "bio_cell_line_manage_btn", None),
            getattr(self, "bio_antibiotic_label", None),
            getattr(self, "bio_antibiotic_combo", None),
            getattr(self, "bio_expression_media_label", None),
            getattr(self, "bio_expression_media_combo", None),
            getattr(self, "bio_induction_label", None),
            getattr(self, "bio_induction_combo", None),
            getattr(self, "bio_yield_group", None),
            getattr(self, "bio_biomass_yield_label", None),
            getattr(self, "bio_biomass_yield_edit", None),
            getattr(self, "bio_protein_yield_label", None),
            getattr(self, "bio_protein_yield_edit", None),
            getattr(self, "bio_enzyme_conc_label", None),
            getattr(self, "bio_enzyme_conc_edit", None),
            getattr(self, "bio_specific_activity_label", None),
            getattr(self, "bio_specific_activity_edit", None),
            getattr(self, "bio_sds_label", None),
            getattr(self, "bio_sds_image", None),
            getattr(self, "bio_sds_paste_btn", None),
            getattr(self, "bio_sds_copy_btn", None),
            getattr(self, "bio_sds_download_btn", None),
            getattr(self, "bio_sds_clear_btn", None),
            getattr(self, "bio_akta_label", None),
            getattr(self, "bio_akta_image", None),
            getattr(self, "bio_akta_paste_btn", None),
            getattr(self, "bio_akta_copy_btn", None),
            getattr(self, "bio_akta_download_btn", None),
            getattr(self, "bio_akta_clear_btn", None),
        ]
        for w in bio_widgets:
            if w is not None:
                w.setVisible(is_bio)

        # Date panel: swap between single QLineEdit (chemistry) and combo+Add (biology)
        # Calendar button stays visible for both (edits session date for biology)
        if getattr(self, "date_edit", None) is not None:
            self.date_edit.setVisible(not is_bio)
        for w in [getattr(self, "bio_date_combo", None),
                  getattr(self, "bio_add_date_btn", None),
                  getattr(self, "bio_remove_date_btn", None)]:
            if w is not None:
                w.setVisible(is_bio)

        # Update decorative background based on experiment type with crossfade animation
        self._crossfade_background("biology" if is_bio else "chemistry")

    def _download_ref_file_to_desktop(self):
        if self.current_experiment_id is None:
            return
        row = self._selected_row(self.refs_table)
        if row is None:
            QMessageBox.information(
                self, "No selection", "Please select a reference first."
            )
            return
        try:
            ref_id = int(self.refs_table.item(row, 0).text())
        except Exception:
            return

        rec = None
        try:
            # list_refs returns newest-first; find the one we need
            for r in self.db.list_refs(self.current_experiment_id):
                if int(r["id"]) == ref_id:
                    rec = r
                    break
        except Exception:
            rec = None

        if not rec:
            QMessageBox.warning(
                self,
                "Not found",
                "Could not find the selected reference in the database.",
            )
            return

        fp = rec["file_path"] or ""
        if not fp:
            QMessageBox.information(
                self, "No attachment", "The selected reference has no attached file."
            )
            return

        try:
            src = (Path(self.paths.app_dir) / fp) if not os.path.isabs(fp) else Path(fp)
            if not src.exists():
                QMessageBox.warning(
                    self,
                    "Missing file",
                    "The attached file could not be found on disk.",
                )
                return
            dst = desktop_dir() / src.name
            # avoid overwrite
            if dst.exists():
                base = dst.stem
                ext = dst.suffix
                i = 1
                while True:
                    cand = desktop_dir() / f"{base}_{i}{ext}"
                    if not cand.exists():
                        dst = cand
                        break
                    i += 1
            shutil.copy2(src, dst)
            QMessageBox.information(self, "Downloaded", f"Saved to Desktop:\n{dst}")
        except Exception as e:
            QMessageBox.warning(
                self, "Download failed", f"Could not download file to Desktop:\n{e}"
            )

    # ---------- Compound Details tab ----------
    def _build_tab_compound_details(self, parent: QWidget):
        parent.setAttribute(Qt.WA_TranslucentBackground)
        outer = QVBoxLayout(parent)
        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        scroll.setFrameShape(QFrame.NoFrame)
        scroll.setStyleSheet("QScrollArea { background-color: transparent; }")
        outer.addWidget(scroll)

        content = QWidget()
        content.setAttribute(Qt.WA_TranslucentBackground)
        scroll.setWidget(content)
        layout = QVBoxLayout(content)
        layout.setContentsMargins(6, 6, 6, 6)
        layout.setSpacing(10)

        header_row = QHBoxLayout()
        self.comp_header = QLabel("No compound selected.")
        self.comp_header.setStyleSheet("font-size: 16px; font-weight: 600;")
        header_row.addWidget(self.comp_header)
        header_row.addStretch(1)
        self.comp_generate_report_btn = QPushButton("Generate Report")
        self.comp_generate_report_btn.setToolTip("Generate a Word document (.docx) report for this compound")
        self.comp_generate_report_btn.clicked.connect(self._generate_compound_report)
        self.comp_generate_report_btn.setEnabled(False)
        if not _HAS_DOCX:
            self.comp_generate_report_btn.setVisible(False)
        header_row.addWidget(self.comp_generate_report_btn)
        layout.addLayout(header_row)

        form = QFormLayout()
        self.comp_name_edit = QLineEdit()
        self.comp_formula_edit = QLineEdit()
        self.comp_molmass_edit = QLineEdit()
        self.comp_molmass_edit.setPlaceholderText("e.g. 312.2")

        # Compound name row with Copy Name button
        name_row = QHBoxLayout()
        name_row.addWidget(self.comp_name_edit, 1)
        self.comp_name_copy_btn = QPushButton("Copy Name")
        self.comp_name_copy_btn.clicked.connect(self._copy_compound_name_to_clipboard)
        name_row.addWidget(self.comp_name_copy_btn)

        # Molecular formula row with Copy Formula button
        formula_row = QHBoxLayout()
        formula_row.addWidget(self.comp_formula_edit, 1)
        self.comp_formula_copy_btn = QPushButton("Copy Formula")
        self.comp_formula_copy_btn.clicked.connect(self._copy_formula_to_clipboard)
        formula_row.addWidget(self.comp_formula_copy_btn)

        # InChI and SMILES text fields with copy buttons
        self.comp_inchi_edit = QLineEdit()
        self.comp_inchi_edit.setPlaceholderText("Paste InChI string here")
        inchi_row = QHBoxLayout()
        inchi_row.addWidget(self.comp_inchi_edit, 1)
        self.comp_inchi_copy_btn = QPushButton("Copy InChI")
        self.comp_inchi_copy_btn.clicked.connect(self._copy_inchi_to_clipboard)
        inchi_row.addWidget(self.comp_inchi_copy_btn)

        self.comp_smiles_edit = QLineEdit()
        self.comp_smiles_edit.setPlaceholderText("Paste SMILES string here")
        smiles_row = QHBoxLayout()
        smiles_row.addWidget(self.comp_smiles_edit, 1)
        self.comp_smiles_copy_btn = QPushButton("Copy SMILES")
        self.comp_smiles_copy_btn.clicked.connect(self._copy_smiles_to_clipboard)
        smiles_row.addWidget(self.comp_smiles_copy_btn)

        form.addRow("Compound name", name_row)
        form.addRow("Molecular formula", formula_row)
        form.addRow("Molecular weight", self.comp_molmass_edit)
        # User preference: show SMILES above InChI
        form.addRow("SMILES", smiles_row)
        form.addRow("InChI", inchi_row)
        layout.addLayout(form)

        layout.addWidget(QLabel("Structure / image"))
        row = QHBoxLayout()
        self.comp_structure_preview = ClickableLabel("No structure image set.")
        self.comp_structure_preview.setMinimumHeight(180)
        self.comp_structure_preview.setFrameShape(QFrame.StyledPanel)
        self.comp_structure_preview.setAlignment(Qt.AlignCenter)
        self.comp_structure_preview.setStyleSheet(
            "QLabel { border: 1px dashed #888; background: palette(base); }"
        )
        self.comp_structure_preview.clicked.connect(
            lambda: self._open_image_viewer(getattr(self, "_comp_structure_pixmap", None), "Compound Structure")
        )
        # Enable drag-and-drop of a ChemDraw file directly onto the structure area
        self.comp_structure_preview.setAcceptDrops(True)
        self.comp_structure_preview.dragEnterEvent = self._comp_chemdraw_drag_enter
        self.comp_structure_preview.dragMoveEvent = self._comp_chemdraw_drag_enter
        self.comp_structure_preview.dropEvent = self._comp_chemdraw_drop_event
        row.addWidget(self.comp_structure_preview, 1)

        btns = QVBoxLayout()
        self.comp_chemdraw_label = QLabel("ChemDraw: (none)")

        self.comp_structure_paste_btn = QPushButton("Paste scheme (from Clipboard)")
        self.comp_structure_clear_btn = QPushButton("Clear Pasted Scheme")
        self.comp_chemdraw_attach_btn = QPushButton("Attach ChemDraw Scheme")
        self.comp_chemdraw_open_btn = QPushButton("Open ChemDraw Scheme")
        self.comp_chemdraw_download_btn = QPushButton("Download ChemDraw Scheme")
        self.comp_chemdraw_delete_btn = QPushButton("Delete ChemDraw Scheme")

        # Wire compound structure / ChemDraw buttons
        self.comp_structure_paste_btn.clicked.connect(
            self._compound_paste_structure_image
        )
        self.comp_structure_clear_btn.clicked.connect(
            self._compound_clear_structure_image
        )
        self.comp_chemdraw_attach_btn.clicked.connect(
            self._compound_attach_chemdraw_file
        )
        self.comp_chemdraw_open_btn.clicked.connect(self._compound_open_chemdraw_file)
        self.comp_chemdraw_download_btn.clicked.connect(
            self._compound_download_chemdraw_file
        )
        self.comp_chemdraw_delete_btn.clicked.connect(
            self._compound_delete_chemdraw_file
        )

        btns.addWidget(self.comp_chemdraw_label)
        btns.addWidget(self.comp_structure_paste_btn)
        btns.addWidget(self.comp_structure_clear_btn)
        btns.addWidget(self.comp_chemdraw_attach_btn)
        btns.addWidget(self.comp_chemdraw_open_btn)
        btns.addWidget(self.comp_chemdraw_download_btn)
        btns.addWidget(self.comp_chemdraw_delete_btn)
        btns.addStretch(1)

        self.comp_chemdraw_open_btn.setEnabled(False)
        self.comp_chemdraw_download_btn.setEnabled(False)
        self.comp_chemdraw_delete_btn.setEnabled(False)

        row.addLayout(btns)

        layout.addLayout(row)

        layout.addWidget(QLabel("Experimental"))
        
        # Formatting toolbar
        exp_toolbar = QHBoxLayout()
        exp_toolbar.setSpacing(2)
        
        self.comp_exp_bold_btn = QPushButton("B")
        self.comp_exp_bold_btn.setFixedWidth(28)
        self.comp_exp_bold_btn.setToolTip("Bold (Ctrl+B)")
        self.comp_exp_bold_btn.setStyleSheet("font-weight: bold;")
        self.comp_exp_bold_btn.clicked.connect(self._comp_exp_toggle_bold)
        exp_toolbar.addWidget(self.comp_exp_bold_btn)
        
        self.comp_exp_italic_btn = QPushButton("I")
        self.comp_exp_italic_btn.setFixedWidth(28)
        self.comp_exp_italic_btn.setToolTip("Italic (Ctrl+I)")
        self.comp_exp_italic_btn.setStyleSheet("font-style: italic;")
        self.comp_exp_italic_btn.clicked.connect(self._comp_exp_toggle_italic)
        exp_toolbar.addWidget(self.comp_exp_italic_btn)
        
        self.comp_exp_underline_btn = QPushButton("U")
        self.comp_exp_underline_btn.setFixedWidth(28)
        self.comp_exp_underline_btn.setToolTip("Underline (Ctrl+U)")
        self.comp_exp_underline_btn.setStyleSheet("text-decoration: underline;")
        self.comp_exp_underline_btn.clicked.connect(self._comp_exp_toggle_underline)
        exp_toolbar.addWidget(self.comp_exp_underline_btn)
        
        self.comp_exp_subscript_btn = QPushButton("X₂")
        self.comp_exp_subscript_btn.setFixedWidth(28)
        self.comp_exp_subscript_btn.setToolTip("Subscript")
        self.comp_exp_subscript_btn.clicked.connect(self._comp_exp_toggle_subscript)
        exp_toolbar.addWidget(self.comp_exp_subscript_btn)
        
        self.comp_exp_superscript_btn = QPushButton("X²")
        self.comp_exp_superscript_btn.setFixedWidth(28)
        self.comp_exp_superscript_btn.setToolTip("Superscript")
        self.comp_exp_superscript_btn.clicked.connect(self._comp_exp_toggle_superscript)
        exp_toolbar.addWidget(self.comp_exp_superscript_btn)
        
        self.comp_exp_bullet_btn = QPushButton("•")
        self.comp_exp_bullet_btn.setFixedWidth(28)
        self.comp_exp_bullet_btn.setToolTip("Bullet list")
        self.comp_exp_bullet_btn.clicked.connect(self._comp_exp_toggle_bullet)
        exp_toolbar.addWidget(self.comp_exp_bullet_btn)
        
        # Separator
        exp_toolbar.addSpacing(10)
        
        # Font size controls
        exp_toolbar.addWidget(QLabel("Size:"))
        self.comp_exp_font_size_combo = QComboBox()
        self.comp_exp_font_size_combo.setFixedWidth(55)
        self.comp_exp_font_size_combo.setToolTip("Font size")
        for size in [8, 9, 10, 11, 12, 14, 16, 18, 20, 24, 28, 32, 36]:
            self.comp_exp_font_size_combo.addItem(str(size), size)
        self.comp_exp_font_size_combo.setCurrentText("12")
        self.comp_exp_font_size_combo.currentIndexChanged.connect(self._comp_exp_change_font_size)
        exp_toolbar.addWidget(self.comp_exp_font_size_combo)
        
        exp_toolbar.addStretch(1)
        layout.addLayout(exp_toolbar)
        
        self.comp_experimental_edit = QTextEdit()
        self.comp_experimental_edit.setMinimumHeight(220)
        self.comp_experimental_edit.setAcceptRichText(True)
        # Set default font to Times New Roman 12pt
        comp_exp_font = QFont("Times New Roman", 12)
        self.comp_experimental_edit.setFont(comp_exp_font)
        # Set the default character format to maintain consistent font
        comp_char_format = QTextCharFormat()
        comp_char_format.setFont(comp_exp_font)
        self.comp_experimental_edit.setCurrentCharFormat(comp_char_format)
        layout.addWidget(self.comp_experimental_edit)

        # Attachment sections
        self.comp_attachment_lists = {}
        self.comp_attachment_boxes = {}

        # Compound Info: show/hide all sections
        info_top_row = QHBoxLayout()
        self.comp_info_show_all_sections_btn = QPushButton("Show all sections")
        self.comp_info_show_all_sections_btn.clicked.connect(
            self._compound_info_show_all_sections
        )
        info_top_row.addWidget(self.comp_info_show_all_sections_btn)
        info_top_row.addStretch(1)
        layout.addLayout(info_top_row)

        # ---- NMR Spectra Section (1H and 13C side by side) ----
        nmr_box = QGroupBox("NMR Spectra")
        nmr_box.setCheckable(False)
        self.comp_nmr_box = nmr_box
        nmr_layout = QVBoxLayout(nmr_box)

        # Header with Hide section button
        nmr_header = QHBoxLayout()
        nmr_header.addStretch(1)
        nmr_hide_btn = QPushButton("Hide section")
        nmr_hide_btn.setFixedWidth(120)
        nmr_hide_btn.clicked.connect(lambda: self.comp_nmr_box.setVisible(False))
        nmr_header.addWidget(nmr_hide_btn)
        nmr_layout.addLayout(nmr_header)

        # Main content: two panels side by side
        nmr_panels = QHBoxLayout()

        # Left panel: 1H NMR
        h1_panel = QVBoxLayout()
        h1_label = QLabel("<sup>1</sup>H NMR")
        h1_label.setTextFormat(Qt.RichText)
        h1_label.setStyleSheet("font-weight: bold;")
        h1_panel.addWidget(h1_label)

        self.h1_nmr_thumbnail = ClickableLabel("Click to paste ¹H NMR spectrum")
        self.h1_nmr_thumbnail.setMinimumSize(200, 150)
        self.h1_nmr_thumbnail.setFrameShape(QFrame.StyledPanel)
        self.h1_nmr_thumbnail.setAlignment(Qt.AlignCenter)
        self.h1_nmr_thumbnail.setStyleSheet("QLabel { border: 1px dashed #888; background: palette(base); }")
        self.h1_nmr_thumbnail.clicked.connect(lambda: self._view_nmr_image("h1"))
        self.h1_nmr_thumbnail.setContextMenuPolicy(Qt.CustomContextMenu)
        self.h1_nmr_thumbnail.customContextMenuRequested.connect(lambda pos: self._nmr_context_menu("h1", pos))
        h1_panel.addWidget(self.h1_nmr_thumbnail)

        h1_btn_row = QHBoxLayout()
        self.h1_paste_btn = QPushButton("Paste")
        self.h1_paste_btn.clicked.connect(lambda: self._paste_nmr_image("h1"))
        self.h1_clear_btn = QPushButton("Clear")
        self.h1_clear_btn.clicked.connect(lambda: self._clear_nmr_image("h1"))
        h1_btn_row.addWidget(self.h1_paste_btn)
        h1_btn_row.addWidget(self.h1_clear_btn)
        h1_btn_row.addStretch(1)
        h1_panel.addLayout(h1_btn_row)

        deltaH_label = QLabel("δ<sub>H</sub>")
        deltaH_label.setTextFormat(Qt.RichText)
        deltaH_label.setToolTip("Proton NMR chemical shifts")
        h1_panel.addWidget(deltaH_label)

        self.deltaH_edit = QTextEdit()
        self.deltaH_edit.setFixedHeight(50)
        h1_panel.addWidget(self.deltaH_edit)

        # Right panel: 13C NMR
        c13_panel = QVBoxLayout()
        c13_label = QLabel("<sup>13</sup>C NMR")
        c13_label.setTextFormat(Qt.RichText)
        c13_label.setStyleSheet("font-weight: bold;")
        c13_panel.addWidget(c13_label)

        self.c13_nmr_thumbnail = ClickableLabel("Click to paste ¹³C NMR spectrum")
        self.c13_nmr_thumbnail.setMinimumSize(200, 150)
        self.c13_nmr_thumbnail.setFrameShape(QFrame.StyledPanel)
        self.c13_nmr_thumbnail.setAlignment(Qt.AlignCenter)
        self.c13_nmr_thumbnail.setStyleSheet("QLabel { border: 1px dashed #888; background: palette(base); }")
        self.c13_nmr_thumbnail.clicked.connect(lambda: self._view_nmr_image("c13"))
        self.c13_nmr_thumbnail.setContextMenuPolicy(Qt.CustomContextMenu)
        self.c13_nmr_thumbnail.customContextMenuRequested.connect(lambda pos: self._nmr_context_menu("c13", pos))
        c13_panel.addWidget(self.c13_nmr_thumbnail)

        c13_btn_row = QHBoxLayout()
        self.c13_paste_btn = QPushButton("Paste")
        self.c13_paste_btn.clicked.connect(lambda: self._paste_nmr_image("c13"))
        self.c13_clear_btn = QPushButton("Clear")
        self.c13_clear_btn.clicked.connect(lambda: self._clear_nmr_image("c13"))
        c13_btn_row.addWidget(self.c13_paste_btn)
        c13_btn_row.addWidget(self.c13_clear_btn)
        c13_btn_row.addStretch(1)
        c13_panel.addLayout(c13_btn_row)

        deltaC_label = QLabel("δ<sub>C</sub>")
        deltaC_label.setTextFormat(Qt.RichText)
        deltaC_label.setToolTip("Carbon NMR chemical shifts")
        c13_panel.addWidget(deltaC_label)

        self.deltaC_edit = QTextEdit()
        self.deltaC_edit.setFixedHeight(50)
        c13_panel.addWidget(self.deltaC_edit)

        # Middle column with sub/superscript buttons (horizontal) and copy buttons below
        mid_col = QVBoxLayout()
        mid_col.addStretch(1)

        # Sub/superscript buttons side by side
        format_btns = QHBoxLayout()
        self.delta_subscript_btn = QPushButton("X₂")
        self.delta_subscript_btn.setFixedWidth(32)
        self.delta_subscript_btn.setToolTip("Subscript (works on focused δH or δC box)")
        self.delta_subscript_btn.setFocusPolicy(Qt.NoFocus)
        self.delta_subscript_btn.clicked.connect(self._delta_toggle_subscript)
        format_btns.addWidget(self.delta_subscript_btn)

        self.delta_superscript_btn = QPushButton("X²")
        self.delta_superscript_btn.setFixedWidth(32)
        self.delta_superscript_btn.setToolTip("Superscript (works on focused δH or δC box)")
        self.delta_superscript_btn.setFocusPolicy(Qt.NoFocus)
        self.delta_superscript_btn.clicked.connect(self._delta_toggle_superscript)
        format_btns.addWidget(self.delta_superscript_btn)
        mid_col.addLayout(format_btns)

        mid_col.addSpacing(5)

        # Copy buttons below, between the delta text boxes
        self.deltaH_copy_btn = QPushButton("Copy δH")
        self.deltaH_copy_btn.clicked.connect(self._copy_deltaH_to_clipboard)
        mid_col.addWidget(self.deltaH_copy_btn)

        self.deltaC_copy_btn = QPushButton("Copy δC")
        self.deltaC_copy_btn.clicked.connect(self._copy_deltaC_to_clipboard)
        mid_col.addWidget(self.deltaC_copy_btn)

        mid_col.addStretch(1)

        # Track which delta box was last focused
        self._last_focused_delta = self.deltaH_edit
        self.deltaH_edit.focusInEvent = lambda e, orig=self.deltaH_edit.focusInEvent: (setattr(self, '_last_focused_delta', self.deltaH_edit), orig(e))
        self.deltaC_edit.focusInEvent = lambda e, orig=self.deltaC_edit.focusInEvent: (setattr(self, '_last_focused_delta', self.deltaC_edit), orig(e))

        nmr_panels.addLayout(h1_panel, 1)
        nmr_panels.addLayout(mid_col)
        nmr_panels.addLayout(c13_panel, 1)
        nmr_layout.addLayout(nmr_panels)
        layout.addWidget(nmr_box)

        # ---- Mass Spectrum Section ----
        ms_box = QGroupBox("Mass Spectrum")
        ms_box.setCheckable(False)
        self.comp_ms_box = ms_box
        ms_layout = QVBoxLayout(ms_box)

        # Header with Hide section button
        ms_header = QHBoxLayout()
        ms_header.addStretch(1)
        ms_hide_btn = QPushButton("Hide section")
        ms_hide_btn.setFixedWidth(120)
        ms_hide_btn.clicked.connect(lambda: self.comp_ms_box.setVisible(False))
        ms_header.addWidget(ms_hide_btn)
        ms_layout.addLayout(ms_header)

        # Main content: thumbnail (3/4) and Exp vs Obs (1/4)
        ms_content = QHBoxLayout()

        # Left side: MS thumbnail (3/4 width)
        ms_left = QVBoxLayout()
        self.ms_thumbnail = ClickableLabel("Click to paste Mass Spectrum")
        self.ms_thumbnail.setMinimumSize(300, 200)
        self.ms_thumbnail.setFrameShape(QFrame.StyledPanel)
        self.ms_thumbnail.setAlignment(Qt.AlignCenter)
        self.ms_thumbnail.setStyleSheet("QLabel { border: 1px dashed #888; background: palette(base); }")
        self.ms_thumbnail.clicked.connect(self._view_ms_image)
        self.ms_thumbnail.setContextMenuPolicy(Qt.CustomContextMenu)
        self.ms_thumbnail.customContextMenuRequested.connect(self._ms_context_menu)
        ms_left.addWidget(self.ms_thumbnail)

        ms_btn_row = QHBoxLayout()
        self.ms_paste_btn = QPushButton("Paste")
        self.ms_paste_btn.clicked.connect(self._paste_ms_image)
        self.ms_clear_btn = QPushButton("Clear")
        self.ms_clear_btn.clicked.connect(self._clear_ms_image)
        ms_btn_row.addWidget(self.ms_paste_btn)
        ms_btn_row.addWidget(self.ms_clear_btn)
        ms_btn_row.addStretch(1)
        ms_left.addLayout(ms_btn_row)

        # Right side: Exp. vs. Obs text box (1/4 width)
        ms_right = QVBoxLayout()
        exp_obs_label = QLabel("Exp. vs. Obs.")
        exp_obs_label.setStyleSheet("font-weight: bold;")
        ms_right.addWidget(exp_obs_label)

        self.exp_vs_obs_edit = QTextEdit()
        self.exp_vs_obs_edit.setFixedHeight(160)
        ms_right.addWidget(self.exp_vs_obs_edit)

        # Formatting buttons below the text box (centered)
        exp_obs_btns = QHBoxLayout()
        exp_obs_btns.addStretch(1)
        self.exp_obs_subscript_btn = QPushButton("X₂")
        self.exp_obs_subscript_btn.setFixedWidth(32)
        self.exp_obs_subscript_btn.setToolTip("Subscript")
        self.exp_obs_subscript_btn.setFocusPolicy(Qt.NoFocus)
        self.exp_obs_subscript_btn.clicked.connect(self._exp_obs_toggle_subscript)
        exp_obs_btns.addWidget(self.exp_obs_subscript_btn)

        self.exp_obs_superscript_btn = QPushButton("X²")
        self.exp_obs_superscript_btn.setFixedWidth(32)
        self.exp_obs_superscript_btn.setToolTip("Superscript")
        self.exp_obs_superscript_btn.setFocusPolicy(Qt.NoFocus)
        self.exp_obs_superscript_btn.clicked.connect(self._exp_obs_toggle_superscript)
        exp_obs_btns.addWidget(self.exp_obs_superscript_btn)
        exp_obs_btns.addStretch(1)
        ms_right.addLayout(exp_obs_btns)

        ms_right.addStretch(1)

        ms_content.addLayout(ms_left, 3)
        ms_content.addLayout(ms_right, 1)
        ms_layout.addLayout(ms_content)
        layout.addWidget(ms_box)
        # "Made in" link to experiment
        self.comp_made_in_combo = QComboBox()
        self.comp_made_in_combo.setToolTip(
            "Link this compound to an experiment in the Projects tab."
        )
        self.comp_made_in_combo.currentIndexChanged.connect(
            self._on_comp_made_in_changed
        )

        self.comp_made_in_goto_btn = QPushButton("Go to experiment")
        self.comp_made_in_goto_btn.clicked.connect(self._comp_goto_made_in_experiment)

        made_box = QGroupBox("Made in")
        made_row = QHBoxLayout(made_box)

        proj_label = QLabel("Project:")
        self.comp_made_in_project_combo = QComboBox()
        self.comp_made_in_project_combo.setToolTip(
            "Choose the project for the 'Made in' experiment."
        )
        self.comp_made_in_project_combo.currentIndexChanged.connect(
            self._on_comp_made_in_project_changed
        )

        exp_label = QLabel("Experiment:")
        made_row.addWidget(proj_label)
        made_row.addWidget(self.comp_made_in_project_combo, 1)
        made_row.addWidget(exp_label)
        made_row.addWidget(self.comp_made_in_combo, 1)
        made_row.addWidget(self.comp_made_in_goto_btn)
        layout.addWidget(made_box)
        # Wire saves
        self.comp_name_edit.editingFinished.connect(self._save_compound_fields)
        self.comp_formula_edit.editingFinished.connect(self._save_compound_fields)
        self.comp_molmass_edit.editingFinished.connect(self._save_compound_fields)
        if hasattr(self, "comp_inchi_edit"):
            self.comp_inchi_edit.editingFinished.connect(self._save_compound_fields)
        if hasattr(self, "comp_smiles_edit"):
            self.comp_smiles_edit.editingFinished.connect(self._save_compound_fields)

        self.comp_chemdraw_download_btn.setEnabled(False)

        # Save experimental text and NMR shift boxes while typing
        self.comp_experimental_edit.textChanged.connect(
            self._save_compound_experimental_only
        )
        if hasattr(self, "deltaH_edit"):
            self.deltaH_edit.textChanged.connect(self._save_compound_delta_only)
        if hasattr(self, "deltaC_edit"):
            self.deltaC_edit.textChanged.connect(self._save_compound_delta_only)
        if hasattr(self, "exp_vs_obs_edit"):
            self.exp_vs_obs_edit.textChanged.connect(self._save_compound_exp_vs_obs_only)

        self._set_compound_editor_enabled(False)
        layout.addStretch(1)

    def _build_tab_compound_raw(self, parent: QWidget):
        parent.setAttribute(Qt.WA_TranslucentBackground)
        outer = QVBoxLayout(parent)

        top_row = QHBoxLayout()
        self.comp_raw_show_all_sections_btn = QPushButton("Show all sections")
        self.comp_raw_show_all_sections_btn.clicked.connect(
            self._compound_raw_show_all_sections
        )
        top_row.addWidget(self.comp_raw_show_all_sections_btn)
        top_row.addStretch(1)
        outer.addLayout(top_row)

        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        scroll.setFrameShape(QFrame.NoFrame)
        scroll.setStyleSheet("QScrollArea { background-color: transparent; }")
        outer.addWidget(scroll)

        content = QWidget()
        content.setAttribute(Qt.WA_TranslucentBackground)
        scroll.setWidget(content)
        layout = QVBoxLayout(content)
        layout.setContentsMargins(6, 6, 6, 6)
        layout.setSpacing(10)

        self.comp_raw_boxes = {}
        self.comp_raw_tables = {}

        for cat in COMPOUND_RAW_CATEGORIES:
            box = QGroupBox(cat)
            self.comp_raw_boxes[cat] = box
            v = QVBoxLayout(box)

            header = QHBoxLayout()
            header.addStretch(1)
            hide_btn = QPushButton("Hide section")
            hide_btn.setFixedWidth(120)
            hide_btn.clicked.connect(
                lambda _=False, c=cat: self._compound_raw_hide_section(c)
            )
            header.addWidget(hide_btn)
            v.addLayout(header)

            table = FileDropTableWidget(0, 2)
            table.setHorizontalHeaderLabels(["File", "Description"])
            table.horizontalHeader().setSectionResizeMode(
                0, QHeaderView.ResizeToContents
            )
            table.horizontalHeader().setSectionResizeMode(1, QHeaderView.Stretch)
            table.setSelectionBehavior(QTableWidget.SelectRows)
            table.setEditTriggers(
                QTableWidget.DoubleClicked
                | QTableWidget.EditKeyPressed
                | QTableWidget.SelectedClicked
            )
            # Ensure the first ~3 rows are fully visible; overflow can be scrolled.
            header_h = table.horizontalHeader().height()
            row_h = table.verticalHeader().defaultSectionSize()
            table.setMinimumHeight(header_h + row_h * 3 + 8)
            v.addWidget(table)

            self.comp_raw_tables[cat] = table
            table.cellChanged.connect(
                lambda row, col, c=cat: self._compound_raw_table_cell_changed(
                    c, row, col
                )
            )

            row = QHBoxLayout()
            addb = QPushButton("Add File")
            openb = QPushButton("Open")
            downb = QPushButton("Download")
            delb = QPushButton("Remove")
            row.addWidget(addb)
            row.addWidget(openb)
            row.addWidget(downb)
            row.addWidget(delb)
            row.addStretch(1)
            v.addLayout(row)

            # Drag-and-drop directly onto the table area
            table.files_dropped.connect(
                lambda paths, c=cat: self._compound_raw_import_files_from_paths(c, paths)
            )

            addb.clicked.connect(lambda _=False, c=cat: self._compound_raw_add_file(c))
            openb.clicked.connect(
                lambda _=False, c=cat: self._compound_raw_open_selected(c)
            )
            downb.clicked.connect(
                lambda _=False, c=cat: self._compound_raw_download_selected(c)
            )
            delb.clicked.connect(
                lambda _=False, c=cat: self._compound_raw_remove_selected(c)
            )
            # Double-click to open file (on first column only to not interfere with description editing)
            table.cellDoubleClicked.connect(
                lambda row, col, c=cat: self._compound_raw_open_selected(c) if col == 0 else None
            )

            layout.addWidget(box)

        layout.addStretch(1)

    def _build_tab_compound_attachments(self, parent: QWidget):
        parent.setAttribute(Qt.WA_TranslucentBackground)
        layout = QVBoxLayout(parent)
        self.comp_attach_table = FileDropTableWidget(0, 2)
        self.comp_attach_table.setHorizontalHeaderLabels(["File", "Type"])
        self.comp_attach_table.horizontalHeader().setSectionResizeMode(
            QHeaderView.Stretch
        )
        self.comp_attach_table.setSelectionBehavior(QTableWidget.SelectRows)
        layout.addWidget(self.comp_attach_table, 1)
        # Double-click a compound attachment row to open the file/link
        self.comp_attach_table.itemDoubleClicked.connect(
            lambda *_: self._compound_refs_open()
        )

        self.comp_attach_table.cellChanged.connect(
            self._compound_attachment_type_changed
        )

        # Link / DOI field for the whole compound
        link_row = QHBoxLayout()
        link_label = QLabel("Link / DOI:")
        self.comp_link_edit = QLineEdit()
        self.comp_link_edit.setPlaceholderText("Paste a link or DOI for this compound…")
        self.comp_link_open_btn = QPushButton("Open")
        link_row.addWidget(link_label)
        link_row.addWidget(self.comp_link_edit, 1)
        link_row.addWidget(self.comp_link_open_btn)
        layout.addLayout(link_row)

        btns = QHBoxLayout()
        addb = QPushButton("Add Attachment")
        openb = QPushButton("Open selected")
        downb = QPushButton("Download to Desktop")
        delb = QPushButton("Remove selected")
        btns.addWidget(addb)
        btns.addWidget(openb)
        btns.addWidget(downb)
        btns.addWidget(delb)
        btns.addStretch(1)
        layout.addLayout(btns)

        # Drag-and-drop support directly on the attachments table
        self.comp_attach_table.files_dropped.connect(
            lambda paths: self._compound_import_attachments_from_paths(
                COMPOUND_REF_CATEGORY, paths
            )
        )

        self.comp_link_edit.editingFinished.connect(self._save_compound_link)
        # Allow Enter in the compound Link/DOI field to open the link directly
        self.comp_link_edit.returnPressed.connect(self._open_compound_link)
        self.comp_link_open_btn.clicked.connect(self._open_compound_link)

        addb.clicked.connect(self._compound_refs_add)
        openb.clicked.connect(self._compound_refs_open)
        downb.clicked.connect(self._compound_refs_download)
        delb.clicked.connect(self._compound_refs_remove)

        self._reload_compound_refs_table()

    def _compound_refs_add_link(self):
        if self.current_compound_id is None:
            QMessageBox.information(self, "No compound", "Select a compound first.")
            return
        text, ok = QInputDialog.getText(
            self, "Add link", "Enter URL or local file path:"
        )
        if not ok:
            return
        link = (text or "").strip()
        if not link:
            return
        try:
            att_id = self.db.add_compound_attachment(
                self.current_compound_id,
                category=COMPOUND_REF_CATEGORY,
                label=link,
                file_path=link,
            )
            self.db.set_compound_attachment_type(att_id, "Link")
        except Exception:
            return
        self._reload_compound_refs_table()
        self.status_label.setText("Added link attachment.")

    def _set_compound_editor_enabled(self, enabled: bool):
        for w in [
            self.comp_name_edit,
            self.comp_formula_edit,
            self.comp_molmass_edit,
            self.comp_chemdraw_attach_btn,
            self.comp_structure_paste_btn,
            self.comp_chemdraw_download_btn,
            self.comp_structure_clear_btn,
            self.comp_experimental_edit,
        ]:
            w.setEnabled(enabled)
        if hasattr(self, "comp_made_in_combo"):
            self.comp_made_in_combo.setEnabled(enabled)
        if hasattr(self, "comp_made_in_goto_btn"):
            self.comp_made_in_goto_btn.setEnabled(enabled)
        for lst in getattr(self, "comp_attachment_lists", {}).values():
            lst.setEnabled(enabled)
        if hasattr(self, 'comp_generate_report_btn'):
            self.comp_generate_report_btn.setEnabled(enabled)

    # ---------- Reagent names cache ----------

    def get_reagent_completion_list(self):
        """Return a list of reagent names and aliases for autocomplete.

        Includes each reagent name plus all of its aliases (split on ';' or ',').
        """
        tokens = []
        try:
            rows = self.db.list_reagents("")
        except Exception:
            rows = []
        seen = set()
        for r in rows:
            name = (r["name"] or "").strip()
            if name and name not in seen:
                tokens.append(name)
                seen.add(name)
            aliases = (r["aliases"] or "") if "aliases" in r.keys() else ""
            if aliases:
                raw = aliases.replace(",", ";")
                for part in raw.split(";"):
                    alias = part.strip()
                    if alias and alias not in seen:
                        tokens.append(alias)
                        seen.add(alias)
        return tokens

    def get_reagent_names_cache(self):
        return list(self._reagent_names_cache)

    def _best_match_reagent_row(self, compound_text: str):
        q = (compound_text or "").strip()
        if not q:
            return None

        # First try exact name match
        r = self.db.get_reagent_by_name_exact(q)
        if r:
            return r

        qn = norm_name(q)
        if not qn:
            return None

        # Build a mapping from normalized token (name or alias) -> canonical name
        try:
            rows = self.db.list_reagents("")
        except Exception:
            rows = []

        names = []
        norm_map = {}
        for row in rows:
            name = (row["name"] or "").strip()
            if name:
                names.append(name)
                nn = norm_name(name)
                if nn:
                    norm_map[nn] = name

            aliases = (row["aliases"] or "") if "aliases" in row.keys() else ""
            if aliases:
                raw = aliases.replace(",", ";")
                for part in raw.split(";"):
                    alias = part.strip()
                    if not alias:
                        continue
                    names.append(alias)
                    nn = norm_name(alias)
                    if nn and nn not in norm_map:
                        norm_map[nn] = name

        if not names:
            return None

        # Direct normalized hit
        if qn in norm_map:
            return self.db.get_reagent_by_name_exact(norm_map[qn])

        # Substring-style candidates
        candidates = []
        for token in names:
            nn = norm_name(token)
            if qn and nn and (qn in nn or nn in qn):
                candidates.append(token)
        if candidates:
            candidates.sort(key=lambda x: (len(x), x.lower()))
            best_token = candidates[0]
            best_norm = norm_name(best_token)
            best_name = norm_map.get(best_norm)
            if best_name:
                return self.db.get_reagent_by_name_exact(best_name)

        # Fallback to difflib close matches on the normalized map keys
        norm_names = list(norm_map.keys())
        matches = difflib.get_close_matches(qn, norm_names, n=1, cutoff=0.6)
        if matches:
            best_name = norm_map.get(matches[0])
            if best_name:
                return self.db.get_reagent_by_name_exact(best_name)

        return None

    # ---------- MSDS extraction ----------
    def _read_pdf_text(self, pdf_path: Path) -> str:
        if PdfReader is None:
            raise RuntimeError(
                "pypdf is not installed. Install it with: python -m pip install pypdf"
            )
        try:
            reader = PdfReader(str(pdf_path))
            parts = []
            for page in reader.pages:
                parts.append(page.extract_text() or "")
            return "\n".join(parts)
        except Exception as e:
            raise RuntimeError(f"Could not read PDF text: {e}")

    def _extract_section_2(self, full_text: str) -> str:
        t = full_text or ""
        if not t.strip():
            return ""
        t2 = re.sub(r"\r", "\n", t)
        m_start = re.search(r"(?is)\bsection\s*2\b", t2)
        if not m_start:
            return ""
        start = m_start.start()
        after = t2[start:]
        m_end = re.search(
            r"(?is)\bsection\s*(3|4|5|6|7|8|9|10|11|12|13|14|15|16)\b", after
        )
        if m_end:
            return after[: m_end.start()]
        return after[:4000]

    def _extract_toxicity_labels_from_section2(self, section2_text: str):
        s = (section2_text or "").lower()
        labels = []
        checks = [
            ("flammable", ["flammable", "flammability", "flamm", "highly flammable"]),
            ("toxic", ["toxic", "toxicity", "poison", "poisonous", "acute toxic"]),
            (
                "irritant",
                [
                    "irritant",
                    "irritation",
                    "irritating",
                    "skin irritation",
                    "eye irritation",
                ],
            ),
            ("corrosive", ["corrosive", "corrosion", "corrodes", "causes burns"]),
            (
                "chronic effects",
                [
                    "chronic",
                    "long-term",
                    "long term",
                    "repeated exposure",
                    "carcinogen",
                    "mutagen",
                    "reprotoxic",
                ],
            ),
        ]
        for label, needles in checks:
            if any(n in s for n in needles):
                labels.append(label)
        return labels

    def _extract_msds_fields(self, pdf_path: Path) -> dict:
        """
        Extract fields from text-based MSDS PDF:
        - Product name / identifier
        - Molecular weight
        - Density: store ONLY '<number> g/mL'
        - CAS-no
        Also: infer toxicity labels from Section 2.

        This version is more robust:
        - Tries several common label variants ("Product name", "Product identifier", ...)
        - Falls back to pattern search for CAS numbers
        - Gives a clear message if the PDF has no extractable text (e.g. scanned image).
        """
        text = self._read_pdf_text(pdf_path)
        if not text or not text.strip():
            raise RuntimeError(
                "Could not extract text from MSDS. If this is a scanned PDF (image-only), "
                "automatic extraction will not work."
            )

        def find_value(label: str) -> str:
            # Try line-based match first
            patt = re.compile(rf"(?im)^\s*{re.escape(label)}\s*[:\-]?\s*(.+?)\s*$")
            for line in text.splitlines():
                m = patt.match(line.strip())
                if m:
                    return m.group(1).strip()
            # Fallback: search anywhere in the document
            patt2 = re.compile(rf"(?is){re.escape(label)}\s*[:\-]?\s*([^\n\r]+)")
            m2 = patt2.search(text)
            return m2.group(1).strip() if m2 else ""

        def find_any(labels) -> str:
            for lab in labels:
                val = find_value(lab)
                if val:
                    return val
            return ""

        # Name / product identifier
        name = find_any(
            [
                "Product name",
                "Product identifier",
                "Substance name",
                "Product name (trade name)",
            ]
        )
        name = re.sub(r"\s{2,}", " ", name).strip()

        # Molecular weight
        mw = find_any(
            [
                "Molecular weight",
                "Formula weight",
                "Relative molecular mass",
                "Molar mass",
            ]
        )
        mw = re.sub(r"\s{2,}", " ", mw).strip()

        # Density (many variants)
        density = find_any(
            [
                "Density",
                "Relative density",
                "Density (g/cm3)",
                "Density (g/cm³)",
                "Density at 20 °C",
            ]
        )
        density = re.sub(r"\s{2,}", " ", density).strip()

        # CAS number (label variants + pattern fallback)
        cas_raw = find_any(
            [
                "CAS-no",
                "CAS No.",
                "CAS number",
                "CAS-No.",
                "CAS Registry Number",
            ]
        )
        if not cas_raw:
            m_cas = re.search(r"\b\d{2,7}-\d{2}-\d\b", text)
            if m_cas:
                cas_raw = m_cas.group(0)

        # Normalise numbers / units
        mw = normalize_decimal_text(mw)
        density = normalize_decimal_text(density)

        if mw:
            mw = ensure_unit_suffix(mw, UNITS["mr"])

        if density:
            # Convert g/cm3 to g/mL if present
            if re.search(
                r"g\s*/\s*cm\s*3|g\s*/\s*cm3|g/cm3|g/cm\s*3", density, flags=re.I
            ):
                density = re.sub(
                    r"(?i)g\s*/\s*cm\s*3|g\s*/\s*cm3|g/cm3|g/cm\s*3", "g/mL", density
                )
            val = extract_first_number(density)
            if val is not None:
                density = f"{format_float(val)} {UNITS['density']}"
            else:
                density = ensure_unit_suffix(density, UNITS["density"])

        cas = normalize_cas(cas_raw)

        section2 = self._extract_section_2(text)
        tox_labels = self._extract_toxicity_labels_from_section2(section2)

        return {
            "name": name,
            "mw": mw,
            "density": density,
            "cas": cas,
            "tox_labels": tox_labels,
        }

    # ---------- Projects ----------
    def _load_projects(self):
        """Populate the project dropdown with real projects only.

        The Bin is now accessed via a separate toggle button per project,
        rather than as a special entry inside this dropdown.
        """
        self.project_dropdown.blockSignals(True)
        self.project_dropdown.clear()

        projects = self.db.list_projects()
        for p in projects:
            pid = int(p["id"])
            name = p["name"]
            # Only the "real" project entry; Bin is handled by a separate toggle
            self.project_dropdown.addItem(name, userData=pid)

        self.project_dropdown.blockSignals(False)

        if self.project_dropdown.count():
            pid = self.project_dropdown.currentData()
            self.current_project_id = int(pid)
        else:
            self.current_project_id = None
            self.show_bin = False

        # Whenever we reload projects, default to normal (non-Bin) view
        self.show_bin = False
        self._update_bin_ui()
        self._update_bin_ui()

    def _on_project_changed(self):
        data = self.project_dropdown.currentData()
        if data is None:
            self.current_project_id = None
            self.show_bin = False
            self._update_bin_ui()
            self._refresh_experiment_list()
            return

        # Data is now just the project id; Bin is controlled separately via a toggle button
        self.current_project_id = int(data)
        # When switching projects, always start in normal (non-Bin) view
        self.show_bin = False
        self._update_bin_ui()
        self._refresh_experiment_list()

    def _toggle_bin_view(self):
        """Toggle between normal experiments and the Bin for the current project."""
        if self.current_project_id is None:
            QMessageBox.information(
                self, "No project", "Please select a project first."
            )
            return

        self.show_bin = not self.show_bin
        self._update_bin_ui()
        self._refresh_experiment_list()

    def _empty_bin_from_menu(self):
        """Empty the Bin for the current project after confirmation."""
        if self.current_project_id is None:
            return
        msg = (
            "Permanently delete ALL experiments in the Bin for this project?\n"
            "This cannot be undone."
        )
        if QMessageBox.question(self, "Empty Bin", msg) != QMessageBox.Yes:
            return
        try:
            self.db.empty_bin_for_project(int(self.current_project_id))
        except Exception as e:
            QMessageBox.warning(self, "Error", str(e))
            return
        self._refresh_experiment_list()

    def _show_archived_projects_dialog(self):
        dlg = QDialog(self)
        dlg.setWindowTitle("Archived Projects")
        v = QVBoxLayout(dlg)

        v.addWidget(QLabel("Select archived project to restore:"))
        combo = QComboBox()
        archived = self.db.list_archived_projects()
        for p in archived:
            combo.addItem(p["name"], userData=int(p["id"]))
        v.addWidget(combo)

        btn_row = QHBoxLayout()
        restore_btn = QPushButton("Restore to Open Projects")
        close_btn = QPushButton("Close")
        btn_row.addWidget(restore_btn)
        btn_row.addStretch(1)
        btn_row.addWidget(close_btn)
        v.addLayout(btn_row)

        def do_restore():
            pid = combo.currentData()
            if pid is None:
                return
            self.db.restore_project(int(pid))
            self._load_projects()
            dlg.accept()

        restore_btn.clicked.connect(do_restore)
        close_btn.clicked.connect(dlg.reject)
        dlg.exec()

    def _show_project_notes_dialog(self):
        """Open a dialog to view/edit notes for the current project."""
        if self.current_project_id is None:
            QMessageBox.information(self, "No Project", "Please select a project first.")
            return
        
        project_name = self.project_dropdown.currentText()
        
        dlg = QDialog(self)
        dlg.setWindowTitle(f"Project Notes: {project_name}")
        dlg.resize(600, 400)
        
        v = QVBoxLayout(dlg)
        
        v.addWidget(QLabel(f"Notes for project: {project_name}"))
        
        notes_edit = QTextEdit()
        notes_edit.setPlaceholderText("Enter notes for this project...")
        
        # Load existing notes
        existing_notes = self.db.get_project_notes(self.current_project_id)
        notes_edit.setPlainText(existing_notes)
        v.addWidget(notes_edit, 1)
        
        btn_row = QHBoxLayout()
        save_btn = QPushButton("Save")
        cancel_btn = QPushButton("Cancel")
        btn_row.addStretch(1)
        btn_row.addWidget(save_btn)
        btn_row.addWidget(cancel_btn)
        v.addLayout(btn_row)
        
        def do_save():
            self.db.set_project_notes(self.current_project_id, notes_edit.toPlainText())
            self.status_label.setText(f"Notes saved for project '{project_name}'.")
            dlg.accept()
        
        save_btn.clicked.connect(do_save)
        cancel_btn.clicked.connect(dlg.reject)
        dlg.exec()

    def _show_publication_content_dialog(self):
        """Open a dialog to manage publication content files for the current project."""
        if self.current_project_id is None:
            QMessageBox.information(self, "No Project", "Please select a project first.")
            return

        project_name = self.project_dropdown.currentText()
        project_id = self.current_project_id

        dlg = QDialog(self)
        dlg.setWindowTitle(f"Publication Content: {project_name}")
        dlg.resize(700, 500)

        v = QVBoxLayout(dlg)

        v.addWidget(QLabel(f"Publication files for project: {project_name}"))
        v.addWidget(QLabel("Drag and drop files here or use the Add File button."))

        # File table with drag-and-drop support
        pub_table = FileDropTableWidget(0, 1)
        pub_table.setHorizontalHeaderLabels(["File"])
        pub_table.horizontalHeader().setSectionResizeMode(QHeaderView.Stretch)
        pub_table.setSelectionBehavior(QTableWidget.SelectRows)
        pub_table.setEditTriggers(QTableWidget.NoEditTriggers)
        v.addWidget(pub_table, 1)

        btn_row = QHBoxLayout()
        add_btn = QPushButton("Add File")
        open_btn = QPushButton("Open")
        download_btn = QPushButton("Download to Desktop")
        remove_btn = QPushButton("Remove")
        btn_row.addWidget(add_btn)
        btn_row.addWidget(open_btn)
        btn_row.addWidget(download_btn)
        btn_row.addWidget(remove_btn)
        btn_row.addStretch(1)
        v.addLayout(btn_row)

        close_btn = QPushButton("Close")
        close_row = QHBoxLayout()
        close_row.addStretch(1)
        close_row.addWidget(close_btn)
        v.addLayout(close_row)

        def reload_table():
            pub_table.setRowCount(0)
            rows = self.db.list_project_publications(project_id)
            for r in rows:
                row_idx = pub_table.rowCount()
                pub_table.insertRow(row_idx)
                item = QTableWidgetItem(r["label"])
                item.setData(Qt.UserRole, (r["id"], r["file_path"]))
                pub_table.setItem(row_idx, 0, item)

        def add_files(paths=None):
            if paths is None:
                paths, _ = QFileDialog.getOpenFileNames(
                    dlg, "Select Publication Files", "", "All Files (*)"
                )
            if not paths:
                return
            for path in paths:
                label = os.path.basename(path)
                self.db.add_project_publication(project_id, label, path)
            reload_table()
            self.status_label.setText(f"Added {len(paths)} publication file(s).")

        def open_selected():
            item = pub_table.currentItem()
            if not item:
                QMessageBox.information(dlg, "No Selection", "Please select a file to open.")
                return
            _, file_path = item.data(Qt.UserRole)
            if file_path and os.path.exists(file_path):
                QDesktopServices.openUrl(QUrl.fromLocalFile(file_path))
            else:
                QMessageBox.warning(dlg, "File Not Found", f"File not found:\n{file_path}")

        def download_selected():
            item = pub_table.currentItem()
            if not item:
                QMessageBox.information(dlg, "No Selection", "Please select a file to download.")
                return
            _, file_path = item.data(Qt.UserRole)
            if not file_path or not os.path.exists(file_path):
                QMessageBox.warning(dlg, "File Not Found", f"File not found:\n{file_path}")
                return
            desktop = os.path.join(os.path.expanduser("~"), "Desktop")
            dest = os.path.join(desktop, os.path.basename(file_path))
            try:
                shutil.copy2(file_path, dest)
                QMessageBox.information(dlg, "Downloaded", f"File copied to:\n{dest}")
            except Exception as e:
                QMessageBox.warning(dlg, "Error", f"Failed to copy file:\n{e}")

        def remove_selected():
            item = pub_table.currentItem()
            if not item:
                QMessageBox.information(dlg, "No Selection", "Please select a file to remove.")
                return
            pub_id, _ = item.data(Qt.UserRole)
            label = item.text()
            reply = QMessageBox.question(
                dlg,
                "Remove File",
                f"Remove '{label}' from the list?\n(The original file will not be deleted.)",
                QMessageBox.Yes | QMessageBox.No,
            )
            if reply == QMessageBox.Yes:
                self.db.delete_project_publication(pub_id)
                reload_table()
                self.status_label.setText(f"Removed '{label}' from publication content.")

        # Connect signals
        add_btn.clicked.connect(lambda: add_files())
        open_btn.clicked.connect(open_selected)
        download_btn.clicked.connect(download_selected)
        remove_btn.clicked.connect(remove_selected)
        close_btn.clicked.connect(dlg.accept)
        pub_table.files_dropped.connect(add_files)
        pub_table.itemDoubleClicked.connect(lambda: open_selected())

        reload_table()
        dlg.exec()

    def _show_project_contents_dialog(self):
        """Open a dialog to manage project content files (any type) with descriptions."""
        if self.current_project_id is None:
            QMessageBox.information(self, "No Project", "Please select a project first.")
            return

        project_name = self.project_dropdown.currentText()
        project_id = self.current_project_id

        dlg = QDialog(self)
        dlg.setWindowTitle(f"Project Contents: {project_name}")
        dlg.resize(800, 500)

        v = QVBoxLayout(dlg)

        v.addWidget(QLabel(f"Content files for project: {project_name}"))
        v.addWidget(QLabel("Drag and drop files here or use the Add File button. Double-click description to edit."))

        # File table with drag-and-drop support - 2 columns: File and Description
        contents_table = FileDropTableWidget(0, 2)
        contents_table.setHorizontalHeaderLabels(["File", "Description"])
        contents_table.horizontalHeader().setSectionResizeMode(0, QHeaderView.Interactive)
        contents_table.horizontalHeader().setSectionResizeMode(1, QHeaderView.Stretch)
        contents_table.setColumnWidth(0, 250)
        contents_table.setSelectionBehavior(QTableWidget.SelectRows)
        # Only allow editing the Description column
        contents_table.setEditTriggers(QTableWidget.DoubleClicked)
        v.addWidget(contents_table, 1)

        btn_row = QHBoxLayout()
        add_btn = QPushButton("Add File...")
        open_btn = QPushButton("Open")
        download_btn = QPushButton("Download to Desktop")
        remove_btn = QPushButton("Remove")
        btn_row.addWidget(add_btn)
        btn_row.addWidget(open_btn)
        btn_row.addWidget(download_btn)
        btn_row.addWidget(remove_btn)
        btn_row.addStretch(1)
        v.addLayout(btn_row)

        close_btn = QPushButton("Close")
        close_row = QHBoxLayout()
        close_row.addStretch(1)
        close_row.addWidget(close_btn)
        v.addLayout(close_row)

        _loading_table = [False]  # flag to suppress itemChanged during reload

        def reload_table():
            _loading_table[0] = True
            contents_table.setRowCount(0)
            rows = self.db.list_project_contents(project_id)
            for r in rows:
                row_idx = contents_table.rowCount()
                contents_table.insertRow(row_idx)
                # File name column (not editable)
                file_item = QTableWidgetItem(r["label"])
                file_item.setData(Qt.UserRole, (r["id"], r["file_path"]))
                file_item.setFlags(file_item.flags() & ~Qt.ItemIsEditable)
                contents_table.setItem(row_idx, 0, file_item)
                # Description column (editable)
                desc_item = QTableWidgetItem(r["description"] or "")
                contents_table.setItem(row_idx, 1, desc_item)
            _loading_table[0] = False

        def on_item_changed(item):
            if _loading_table[0]:
                return
            if item.column() == 1:  # Description column
                row = item.row()
                file_item = contents_table.item(row, 0)
                if file_item:
                    content_id, _ = file_item.data(Qt.UserRole)
                    self.db.update_project_content_description(content_id, item.text())

        def add_files(paths=None):
            if paths is None:
                paths, _ = QFileDialog.getOpenFileNames(
                    dlg, "Select Content Files", "", "All Files (*)"
                )
            if not paths:
                return
            for path in paths:
                label = os.path.basename(path)
                self.db.add_project_content(project_id, label, "", path)
            reload_table()
            self.status_label.setText(f"Added {len(paths)} content file(s).")

        def open_selected():
            item = contents_table.item(contents_table.currentRow(), 0)
            if not item:
                QMessageBox.information(dlg, "No Selection", "Please select a file to open.")
                return
            _, file_path = item.data(Qt.UserRole)
            if file_path and os.path.exists(file_path):
                QDesktopServices.openUrl(QUrl.fromLocalFile(file_path))
            else:
                QMessageBox.warning(dlg, "File Not Found", f"File not found:\n{file_path}")

        def download_selected():
            item = contents_table.item(contents_table.currentRow(), 0)
            if not item:
                QMessageBox.information(dlg, "No Selection", "Please select a file to download.")
                return
            _, file_path = item.data(Qt.UserRole)
            if not file_path or not os.path.exists(file_path):
                QMessageBox.warning(dlg, "File Not Found", f"File not found:\n{file_path}")
                return
            desktop = os.path.join(os.path.expanduser("~"), "Desktop")
            dest = os.path.join(desktop, os.path.basename(file_path))
            try:
                shutil.copy2(file_path, dest)
                QMessageBox.information(dlg, "Downloaded", f"File copied to:\n{dest}")
            except Exception as e:
                QMessageBox.warning(dlg, "Error", f"Failed to copy file:\n{e}")

        def remove_selected():
            item = contents_table.item(contents_table.currentRow(), 0)
            if not item:
                QMessageBox.information(dlg, "No Selection", "Please select a file to remove.")
                return
            content_id, _ = item.data(Qt.UserRole)
            label = item.text()
            reply = QMessageBox.question(
                dlg,
                "Remove File",
                f"Remove '{label}' from the list?\n(The original file will not be deleted.)",
                QMessageBox.Yes | QMessageBox.No,
            )
            if reply == QMessageBox.Yes:
                self.db.delete_project_content(content_id)
                reload_table()
                self.status_label.setText(f"Removed '{label}' from project contents.")

        # Connect signals
        add_btn.clicked.connect(lambda: add_files())
        open_btn.clicked.connect(open_selected)
        download_btn.clicked.connect(download_selected)
        remove_btn.clicked.connect(remove_selected)
        close_btn.clicked.connect(dlg.accept)
        contents_table.files_dropped.connect(add_files)
        contents_table.itemChanged.connect(on_item_changed)

        reload_table()
        dlg.exec()

    def _archive_current_project(self):
        """Archive the currently selected project into 'Archived Projects'."""
        if self.current_project_id is None:
            return
        name = self.project_dropdown.currentText()
        if (
            QMessageBox.question(self, "Archive project", f"Archive project '{name}'?")
            != QMessageBox.Yes
        ):
            return
        self.db.archive_project(int(self.current_project_id))
        self.show_bin = False
        self._load_projects()
        self._refresh_experiment_list()

    def _project_context_menu(self, pos):
        menu = QMenu(self)
        rename = menu.addAction("Rename project…")
        archive = menu.addAction("Archive project")
        chosen = menu.exec(self.project_dropdown.mapToGlobal(pos))
        if chosen == archive:
            self._archive_current_project()
        elif chosen == rename:
            self._rename_project()

    def _experiments_context_menu(self, pos):
        menu = QMenu(self)

        if self.show_bin:
            empty = menu.addAction("Empty Bin (permanent)…")
            chosen = menu.exec(self.experiment_list.mapToGlobal(pos))
            if chosen == empty:
                self._empty_bin_from_menu()
            return

        move_action = menu.addAction("Move to project…")
        delete_action = menu.addAction("Delete selected experiment")
        chosen = menu.exec(self.experiment_list.mapToGlobal(pos))
        if chosen == move_action:
            self._move_experiment_to_project()
        elif chosen == delete_action:
            # In normal view this moves the experiment to the Bin; in Bin view
            # deletion is handled by the separate "Empty Bin" action above.
            self._delete_or_bin_experiment()

    def _move_experiment_to_project(self):
        """Move the selected experiment to a different project."""
        item = self.experiment_list.currentItem()
        if not item:
            QMessageBox.information(self, "No selection", "Select an experiment first.")
            return
        exp_id = item.data(Qt.UserRole)
        if exp_id is None:
            return
        exp_title = item.text()

        # Get current project ID
        current_proj_data = self.project_dropdown.currentData()
        current_proj_id = current_proj_data[0] if isinstance(current_proj_data, tuple) else current_proj_data

        # Get list of all projects (excluding current and Bin)
        projects = self.db.list_projects()
        available = [(p["id"], p["name"]) for p in projects if p["id"] != current_proj_id]

        if not available:
            QMessageBox.information(self, "No projects", "No other projects available to move to.")
            return

        # Create dialog with dropdown
        dlg = QDialog(self)
        dlg.setWindowTitle("Move experiment")
        dlg_layout = QVBoxLayout(dlg)

        dlg_layout.addWidget(QLabel(f"Move '{exp_title}' to:"))
        combo = QComboBox()
        for proj_id, proj_name in available:
            combo.addItem(proj_name, proj_id)
        dlg_layout.addWidget(combo)

        btn_box = QDialogButtonBox(QDialogButtonBox.Ok | QDialogButtonBox.Cancel)
        btn_box.accepted.connect(dlg.accept)
        btn_box.rejected.connect(dlg.reject)
        dlg_layout.addWidget(btn_box)

        if dlg.exec() != QDialog.Accepted:
            return

        target_proj_id = combo.currentData()
        if target_proj_id is None:
            return

        # Update the experiment's project_id in the database
        self.db.move_experiment_to_project(exp_id, target_proj_id)
        self._refresh_experiment_list()
        self.status_label.setText(f"Moved experiment to '{combo.currentText()}'.")

    def _add_project(self):
        dlg = AddTextDialog("Add project", "Project name:", "e.g., Photocatalysis 2026")
        if dlg.exec() != QDialog.Accepted:
            return
        try:
            self.db.create_project(dlg.value)
        except sqlite3.IntegrityError:
            QMessageBox.warning(self, "Duplicate", "That project name already exists.")
            return
        self._load_projects()
        self._refresh_experiment_list()
        self.status_label.setText("Created project.")

    def _delete_project(self):
        data = self.project_dropdown.currentData()
        if data is None:
            return

        # Backwards-compatible: data used to be (project_id, is_bin); now it is just project_id
        project_id = data[0] if isinstance(data, tuple) else data
        name = self.project_dropdown.currentText()
        name = str(name).replace("🗑 ", "").replace(" (Bin)", "")

        if (
            QMessageBox.question(
                self,
                "Delete project",
                f"Delete project '{name}' and all experiments?",
            )
            != QMessageBox.Yes
        ):
            return

        self.db.delete_project(int(project_id))
        self.show_bin = False
        self._load_projects()
        self._refresh_experiment_list()
        self.status_label.setText("Deleted project.")

    def _rename_project(self):
        data = self.project_dropdown.currentData()
        if data is None:
            return

        project_id = data[0] if isinstance(data, tuple) else data
        current_name = (
            str(self.project_dropdown.currentText())
            .replace("🗑 ", "")
            .replace(" (Bin)", "")
        )

        new_name, ok = QInputDialog.getText(
            self, "Rename project", "New project name:", text=current_name
        )
        if not ok:
            return
        new_name = (new_name or "").strip()
        if not new_name:
            return
        self.db.rename_project(int(project_id), new_name)
        self._load_projects()
        self.status_label.setText("Renamed project.")

    def _update_bin_ui(self):
        if self.show_bin:
            self.restore_exp_btn.show()
            self.add_exp_btn.setEnabled(False)
            self.del_exp_btn.hide()  # Hide delete button in Bin view
            # Bin toggle / empty buttons (if they exist)
            if hasattr(self, "bin_toggle_btn"):
                self.bin_toggle_btn.setText("Back to Experiments")
            if hasattr(self, "bin_empty_btn"):
                self.bin_empty_btn.setEnabled(True)
        else:
            self.restore_exp_btn.hide()
            self.add_exp_btn.setEnabled(True)
            self.del_exp_btn.show()  # Show delete button in normal view
            self.del_exp_btn.setText("−")
            self.del_exp_btn.setToolTip("Move selected experiment to Bin")
            if hasattr(self, "bin_toggle_btn"):
                self.bin_toggle_btn.setText("Go to Bin")
            if hasattr(self, "bin_empty_btn"):
                # Only meaningful to empty Bin when actually viewing it
                self.bin_empty_btn.setEnabled(False)

    def _toggle_experiment_sort(self):
        """Alphabetically reorder experiments by title and persist that order.

        The up/down buttons then move experiments within this custom order.
        """
        self.exp_sort_ascending = not getattr(self, "exp_sort_ascending", True)
        if hasattr(self, "exp_sort_button"):
            self.exp_sort_button.setText(
                "Sort: A → Z" if self.exp_sort_ascending else "Sort: Z → A"
            )
        if self.current_project_id is None:
            return

        rows = self.db.list_experiments(
            self.current_project_id,
            include_deleted=self.show_bin,
            search=self.search_box.text(),
        )
        try:
            rows_sorted = sorted(
                rows,
                key=lambda r: (r["title"] or "").lower(),
                reverse=not self.exp_sort_ascending,
            )
        except Exception:
            rows_sorted = rows

        for idx, r in enumerate(rows_sorted):
            try:
                self.db.update_experiment(int(r["id"]), sort_order=idx + 1)
            except Exception:
                pass

        self._refresh_experiment_list()

    def _toggle_compound_sort(self):
        """Toggle compound list alphabetical sort order and refresh the list."""
        self.comp_sort_ascending = not self.comp_sort_ascending
        if hasattr(self, "comp_sort_button"):
            self.comp_sort_button.setText(
                "Sort: A → Z" if self.comp_sort_ascending else "Sort: Z → A"
            )
        self._load_compounds()

    def _refresh_experiment_list(self):
        # Preserve current selection where possible
        previous_id = self.current_experiment_id

        self.experiment_list.blockSignals(True)
        self.experiment_list.clear()

        if self.current_project_id is None:
            self.experiment_list.blockSignals(False)
            self.current_experiment_id = None
            self._set_right_enabled(False)
            self.header_label.setText("No experiment selected.")
            return

        rows = self.db.list_experiments(
            self.current_project_id,
            include_deleted=self.show_bin,
            search=self.search_box.text(),
        )

        selected_row = -1
        for row_idx, r in enumerate(rows):
            label = f"{r['title']}"
            if self.show_bin:
                label += "  [Deleted]"
            item = QListWidgetItem(label)
            item.setData(Qt.UserRole, int(r["id"]))
            f = item.font()
            is_completed = int(r["is_completed"]) == 1
            f.setItalic(False)
            f.setBold(not is_completed)
            item.setFont(f)
            self.experiment_list.addItem(item)
            if previous_id is not None and int(r["id"]) == previous_id:
                selected_row = row_idx

        self.experiment_list.blockSignals(False)

        if self.experiment_list.count() == 0:
            self.current_experiment_id = None
            self._set_right_enabled(False)
            self.header_label.setText("No experiment selected.")
            self.status_label.setText(
                "No experiments found." if not self.show_bin else "Bin is empty."
            )
            return

        # Check for pending experiment restoration from saved state
        pending_restore = getattr(self, "_pending_experiment_restore", None)
        if pending_restore is not None:
            self._pending_experiment_restore = None  # Clear it so it only runs once
            for i in range(self.experiment_list.count()):
                item = self.experiment_list.item(i)
                if item and int(item.data(Qt.UserRole)) == pending_restore:
                    selected_row = i
                    break

        # Restore previous selection if still present; otherwise fall back to first row
        if selected_row != -1:
            self.experiment_list.setCurrentRow(selected_row)
        else:
            self.experiment_list.setCurrentRow(0)

    def _on_experiment_selected(
        self, current: QListWidgetItem, previous: QListWidgetItem
    ):
        if not current:
            self.current_experiment_id = None
            self._set_right_enabled(False)
            return
        new_id = int(current.data(Qt.UserRole))
        if new_id == self.current_experiment_id:
            return  # Same experiment re-selected after list refresh; skip reload
        self.current_experiment_id = new_id
        self._load_experiment_to_right(self.current_experiment_id)
        # Ensure right_stack shows the projects/experiments panel
        if hasattr(self, "right_stack"):
            self.right_stack.setCurrentIndex(1)  # Projects panel
        # ensure on experiment tab
        self.tabs.setCurrentWidget(self.tab_exp)

    def _add_experiment(self):
        if self.current_project_id is None or self.show_bin:
            return

        # Popup menu to choose experiment type
        menu = QMenu(self)
        chem_action = menu.addAction("Chemistry Experimental")
        bio_action = menu.addAction("Biology Experimental")

        chosen = menu.exec(
            self.add_exp_btn.mapToGlobal(QPoint(0, self.add_exp_btn.height()))
        )
        if not chosen:
            return

        if chosen == chem_action:
            self._add_experiment_of_type("chemistry")
        elif chosen == bio_action:
            self._add_experiment_of_type("biology")

    def _add_experiment_of_type(self, kind: str):
        """Create a new experiment of the given kind ('chemistry' or 'biology')."""
        if self.current_project_id is None or self.show_bin:
            return

        default_title = "[Title]"
        exp_id = self.db.create_experiment(
            self.current_project_id, default_title, kind=kind
        )

        # For chemistry experiments, initialise default component rows:
        # one 1-equiv compound row and one solvent row.
        if kind == "chemistry":
            first_id = self.db.add_component_row(exp_id)
            solvent_id = self.db.add_component_row(exp_id)
            first_eq = ensure_unit_suffix("1", UNITS["equiv"])
            self.db.update_component_row(first_id, equiv=first_eq)
            self.db.update_component_row(
                solvent_id, compound="[solvent]", mass="–", equiv="–"
            )
        else:
            # For newly created biology experiments, reset the biology dropdowns
            # so they always start from "[Please Select]".
            if hasattr(self, "bio_antibiotic_combo"):
                self._setup_bio_combo(
                    self.bio_antibiotic_combo,
                    [
                        "Ampicillin",
                        "Kanamycin",
                        "Chloramphenicol",
                        "Tetracycline",
                    ],
                )
            if hasattr(self, "bio_expression_media_combo"):
                self._setup_bio_combo(
                    self.bio_expression_media_combo,
                    [
                        "Lysogeny Broth (LB)",
                        "Terrific Broth (TB)",
                        "Yeast Extract-Tryptone",
                        "Defined/Minimal Media (M9)",
                    ],
                )
            if hasattr(self, "bio_induction_combo"):
                self._setup_bio_combo(
                    self.bio_induction_combo,
                    [
                        "IPTG",
                        "Auto-induction",
                    ],
                )

        self._refresh_experiment_list()
        for i in range(self.experiment_list.count()):
            it = self.experiment_list.item(i)
            if int(it.data(Qt.UserRole)) == exp_id:
                self.experiment_list.setCurrentRow(i)
                break
        self.status_label.setText("Added experiment.")

    def _delete_or_bin_experiment(self):
        # Support multi-selection: operate on all selected experiments.
        selected_items = self.experiment_list.selectedItems()
        if not selected_items:
            return

        ids = [
            int(it.data(Qt.UserRole))
            for it in selected_items
            if it.data(Qt.UserRole) is not None
        ]
        if not ids:
            return

        if not self.show_bin:
            prompt = (
                "Move selected experiment to the Bin?"
                if len(ids) == 1
                else "Move selected experiments to the Bin?"
            )
            if QMessageBox.question(self, "Move to Bin", prompt) != QMessageBox.Yes:
                return
            for eid in ids:
                self.db.move_to_bin(eid)
            if self.current_experiment_id in ids:
                self.current_experiment_id = None
            self._refresh_experiment_list()
            self.status_label.setText("Moved to Bin.")
        else:
            prompt = (
                "Permanently delete selected experiment?"
                if len(ids) == 1
                else "Permanently delete selected experiments?"
            )
            if QMessageBox.question(self, "Delete forever", prompt) != QMessageBox.Yes:
                return
            cur = self.db.conn.cursor()
            for eid in ids:
                cur.execute("DELETE FROM experiments WHERE id=?;", (eid,))
            self.db.conn.commit()
            if self.current_experiment_id in ids:
                self.current_experiment_id = None
            self._refresh_experiment_list()
            self.status_label.setText("Deleted permanently.")

    def _restore_experiment(self):
        if self.current_experiment_id is None or not self.show_bin:
            return
        self.db.restore_from_bin(self.current_experiment_id)
        self.current_experiment_id = None
        self._refresh_experiment_list()
        self.status_label.setText("Restored from Bin.")

    def _move_experiment(self, direction: str):
        """Move the selected experiment up or down within the current list order.

        This updates the underlying sort_order column so the order is preserved.
        """
        if self.current_project_id is None or self.show_bin:
            return
        if not hasattr(self, "experiment_list"):
            return
        row = self.experiment_list.currentRow()
        if row < 0:
            QMessageBox.information(self, "No selection", "Select an experiment first.")
            return
        count = self.experiment_list.count()
        if count <= 1:
            return
        if direction == "up" and row == 0:
            return
        if direction == "down" and row == count - 1:
            return

        new_row = row - 1 if direction == "up" else row + 1
        ids = []
        for i in range(count):
            it = self.experiment_list.item(i)
            if it is not None:
                try:
                    ids.append(int(it.data(Qt.UserRole)))
                except Exception:
                    ids.append(None)
            else:
                ids.append(None)
        if ids[row] is None or ids[new_row] is None:
            return
        ids[row], ids[new_row] = ids[new_row], ids[row]

        for idx, exp_id in enumerate(ids):
            if exp_id is None:
                continue
            try:
                self.db.update_experiment(int(exp_id), sort_order=idx + 1)
            except Exception:
                pass

        moved_id = ids[new_row]
        self._refresh_experiment_list()
        # Reselect moved experiment
        for i in range(self.experiment_list.count()):
            it = self.experiment_list.item(i)
            if it and int(it.data(Qt.UserRole)) == moved_id:
                self.experiment_list.setCurrentRow(i)
                break

    def _rename_experiment(self):
        if self.current_experiment_id is None or self.show_bin:
            return
        exp = self.db.get_experiment(self.current_experiment_id)
        if not exp:
            return
        dlg = AddTextDialog("Rename experiment", "New title:", exp["title"])
        if dlg.exec() != QDialog.Accepted:
            return
        self.db.update_experiment(self.current_experiment_id, title=dlg.value)
        self._load_experiment_to_right(self.current_experiment_id)
        self._refresh_experiment_list()
        self.status_label.setText("Renamed experiment.")


    def _open_image_viewer(self, pm: QPixmap | None, title: str):
        """Show a simple viewer window for a stored pixmap, fit to screen."""
        if pm is None or pm.isNull():
            QMessageBox.information(self, "No image", "There is no image to view.")
            return
        dlg = QDialog(self)
        dlg.setWindowTitle(title)
        v = QVBoxLayout(dlg)
        v.setContentsMargins(5, 5, 5, 5)
        
        # Create scrollable label for the image
        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        lbl = QLabel()
        lbl.setAlignment(Qt.AlignCenter)
        scroll.setWidget(lbl)
        v.addWidget(scroll)
        
        # Get screen size and scale image to fit
        screen = QApplication.primaryScreen().availableGeometry()
        max_width = int(screen.width() * 0.9)
        max_height = int(screen.height() * 0.9)
        
        # Scale the pixmap to fit the screen while maintaining aspect ratio
        if pm.width() > max_width or pm.height() > max_height:
            scaled_pm = pm.scaled(
                max_width, max_height,
                Qt.KeepAspectRatio,
                Qt.SmoothTransformation
            )
        else:
            scaled_pm = pm
        
        lbl.setPixmap(scaled_pm)
        
        # Size dialog to fit the image (with some padding)
        dlg_width = min(scaled_pm.width() + 40, max_width)
        dlg_height = min(scaled_pm.height() + 40, max_height)
        dlg.resize(dlg_width, dlg_height)
        
        dlg.exec()
    # ---------- Experiment load/save ----------
    def _render_bio_image_from_path(self, rel_path: str, label: QLabel, pixmap_attr: str):
        """Load a biology image (SDS-PAGE / ÄKTA) from a stored relative path."""
        # Clear state if no path
        if not rel_path:
            setattr(self, pixmap_attr, None)
            label.setPixmap(QPixmap())
            label.setText("No image")
            return
        abs_path = self.paths.app_dir / rel_path
        if not abs_path.exists():
            setattr(self, pixmap_attr, None)
            label.setPixmap(QPixmap())
            label.setText("Image file missing.")
            return
        pm = QPixmap(str(abs_path))
        if pm.isNull():
            setattr(self, pixmap_attr, None)
            label.setPixmap(QPixmap())
            label.setText("Cannot load image.")
            return
        setattr(self, pixmap_attr, pm)
        if isinstance(label, ClickableLabel):
            label.setBasePixmap(pm)
        else:
            label.setPixmap(pm)
        label.setText("")

    def _load_experiment_to_right(self, experiment_id: int):
        exp = self.db.get_experiment(experiment_id)
        if not exp:
            return

        editable = int(exp["is_deleted"]) == 0

        # Remember experiment kind (chemistry/biology); default to chemistry
        try:
            self.current_experiment_kind = exp["kind"]
        except Exception:
            self.current_experiment_kind = "chemistry"

        # Apply kind-specific UI (hide Raw tab + scheme/table for biology)
        self._apply_experiment_kind_ui()

        self._set_right_enabled(True)
        self.header_label.setText(exp["title"])

        self._exp_save_guard = True
        self.title_edit.setText(exp["title"])
        self.completed_chk.setChecked(int(exp["is_completed"]) == 1)
        self.date_edit.setText(exp["date"])
        self.yield_value_edit.setText(exp["yield_value"])
        self.yield_unit_edit.setText(exp["yield_unit"])
        # Load biology yield fields if present
        try:
            self.bio_biomass_yield_edit.setText(exp["bio_biomass_yield"] or "")
        except Exception:
            self.bio_biomass_yield_edit.setText("")
        try:
            self.bio_protein_yield_edit.setText(exp["bio_protein_yield"] or "")
        except Exception:
            self.bio_protein_yield_edit.setText("")
        try:
            self.bio_enzyme_conc_edit.setText(exp["bio_enzyme_concentration"] or "")
        except Exception:
            self.bio_enzyme_conc_edit.setText("")
        try:
            self.bio_specific_activity_edit.setText(exp["bio_specific_activity"] or "")
        except Exception:
            self.bio_specific_activity_edit.setText("")

        # Load biology metadata fields (enzyme, vector, cell line, dropdowns)
        try:
            self.bio_enzyme_edit.setText(exp["bio_enzyme"] or "")
        except Exception:
            self.bio_enzyme_edit.setText("")
        try:
            # Refresh vector and cell line dropdown options and set current values
            self._refresh_bio_vector_dropdown()
            self._refresh_bio_cell_line_dropdown()
            self.bio_vector_edit.setCurrentText(exp["bio_vector"] or "")
        except Exception:
            self.bio_vector_edit.setCurrentText("")
        try:
            self.bio_cell_line_edit.setCurrentText(exp["bio_cell_line"] or "")
        except Exception:
            self.bio_cell_line_edit.setCurrentText("")
        # Dropdown combos: try to select the stored value if present
        try:
            val = exp["bio_antibiotic"] or ""
        except Exception:
            val = ""
        self._bio_restore_combo(self.bio_antibiotic_combo, val)
        try:
            val = exp["bio_expression_media"] or ""
        except Exception:
            val = ""
        self._bio_restore_combo(self.bio_expression_media_combo, val)
        try:
            val = exp["bio_induction"] or ""
        except Exception:
            val = ""
        self._bio_restore_combo(self.bio_induction_combo, val)

        # Load biology images if present
        try:
            sds_rel = exp["bio_sds_image_path"] or ""
        except Exception:
            sds_rel = ""
        try:
            akta_rel = exp["bio_akta_image_path"] or ""
        except Exception:
            akta_rel = ""
        if hasattr(self, "bio_sds_image"):
            self._render_bio_image_from_path(sds_rel, self.bio_sds_image, "_bio_sds_pixmap")
        if hasattr(self, "bio_akta_image"):
            self._render_bio_image_from_path(akta_rel, self.bio_akta_image, "_bio_akta_pixmap")

        # Load ¹H NMR Spectrum image and visibility (chemistry only)
        try:
            nmr_spectrum_rel = exp["nmr_spectrum_image_path"] or ""
        except Exception:
            nmr_spectrum_rel = ""
        try:
            nmr_spectrum_hidden = int(exp["nmr_spectrum_section_hidden"] or 0)
        except Exception:
            nmr_spectrum_hidden = 0
        if hasattr(self, "nmr_spectrum_image"):
            self._load_nmr_spectrum_image(nmr_spectrum_rel)
        if hasattr(self, "nmr_spectrum_box"):
            # Only show if chemistry experiment and not hidden
            is_chem = getattr(self, "current_experiment_kind", "chemistry") == "chemistry"
            self.nmr_spectrum_box.setVisible(is_chem and nmr_spectrum_hidden == 0)

        procedure_text = exp["procedure"] or ""
        # PySide6 does not provide Qt.mightBeRichText (that's a PyQt helper).
        # We support both stored HTML and plain text. Heuristic: treat strings
        # that start with an HTML tag as HTML; otherwise load as plain text.
        if procedure_text.lstrip().startswith("<"):
            self.results_edit.setHtml(procedure_text)
        else:
            self.results_edit.setPlainText(procedure_text)
        # Link/DOI field is independent of the reference rows and is not persisted
        if hasattr(self, "refs_link_edit"):
            # _reload_refs() will populate this from the hidden 'Link' row.
            self.refs_link_edit.clear()
        self._render_scheme_preview(exp["reaction_scheme_path"] or "")
        try:
            chemdraw_rel = exp["reaction_scheme_chemdraw_path"]
        except Exception:
            chemdraw_rel = ""
        self._update_scheme_chemdraw_ui(chemdraw_rel)

        # Load yield calculator fields from database
        def _safe_exp_get(key, default=""):
            try:
                return exp[key] or default
            except (KeyError, IndexError):
                return default

        if hasattr(self, "yield_product_mr_edit"):
            self.yield_product_mr_edit.setText(_safe_exp_get("yield_product_mr"))
        if hasattr(self, "yield_actual_mass_edit"):
            self.yield_actual_mass_edit.setText(_safe_exp_get("yield_actual_mass"))
        if hasattr(self, "yield_percentage_display"):
            self.yield_percentage_display.setText(_safe_exp_get("yield_percentage"))

        # Biology multi-date: populate date combo and load the active session
        if self.current_experiment_kind == "biology":
            self._populate_bio_date_combo(experiment_id, exp)

        self._exp_save_guard = False

        for w in [
            self.title_edit,
            self.completed_chk,
            self.date_edit,
            self.yield_value_edit,
            self.yield_unit_edit,
            self.results_edit,
            self.date_calendar_btn,
            self.scheme_attach_chemdraw_btn,
            self.scheme_paste_btn,
            self.scheme_download_chemdraw_btn,
            self.scheme_clear_btn,
            self.comp_add_btn,
            self.comp_del_btn,
            self.comp_up_btn,
            self.comp_down_btn,
        ]:
            w.setEnabled(editable and (not self.show_bin))
        self.components_table.setEnabled(editable and (not self.show_bin))

        self._reload_components()
        self._reload_refs()
        self._reload_raw_all_categories()
        self._apply_raw_section_visibility()
        self._raw_update_linked_compound_display()

        self.status_label.setText(
            "Viewing a deleted experiment (restore to edit)."
            if not editable
            else "Loaded experiment."
        )

    def _open_date_calendar(self):
        """Open a small calendar dialog to pick a date for the current experiment."""
        dlg = QDialog(self)
        dlg.setWindowTitle("Select date")
        dlg.setModal(True)

        layout = QVBoxLayout(dlg)
        cal = QCalendarWidget(dlg)
        cal.setGridVisible(True)

        is_bio = getattr(self, "current_experiment_kind", "chemistry") == "biology"

        # Preselect current value if valid, otherwise today
        if is_bio and self.bio_date_combo.currentIndex() >= 0:
            current_txt = self.bio_date_combo.currentText().strip()
        else:
            current_txt = (self.date_edit.text() or "").strip()
        qd = QDate.fromString(current_txt, "yyyy-MM-dd")
        if qd.isValid():
            cal.setSelectedDate(qd)
        else:
            cal.setSelectedDate(QDate.currentDate())

        layout.addWidget(cal)
        buttons = QDialogButtonBox(
            QDialogButtonBox.Ok | QDialogButtonBox.Cancel, parent=dlg
        )
        layout.addWidget(buttons)

        def accept():
            sel = cal.selectedDate()
            new_date = sel.toString("yyyy-MM-dd")
            if is_bio and self.current_bio_session_id is not None:
                # Update the current session's date
                self.db.update_bio_session(self.current_bio_session_id, date=new_date)
                idx = self.bio_date_combo.currentIndex()
                if idx >= 0:
                    self._bio_session_loading = True
                    self.bio_date_combo.setItemText(idx, new_date)
                    self._bio_session_loading = False
                self._save_experiment_fields()
            else:
                self.date_edit.setText(new_date)
                self._save_experiment_fields()
            dlg.accept()

        buttons.accepted.connect(accept)
        buttons.rejected.connect(dlg.reject)
        cal.activated.connect(lambda _d: accept())

        dlg.resize(320, 260)
        dlg.exec()

    # ---- Biology multi-date session helpers ----

    def _populate_bio_date_combo(self, experiment_id: int, exp):
        """Load bio sessions for this experiment into the date combo.

        If no sessions exist yet (legacy experiment), migrate data from
        the experiments row into a first bio_sessions row automatically.
        """
        self._bio_session_loading = True
        try:
            sessions = self.db.list_bio_sessions(experiment_id)
            if not sessions:
                # One-time migration: copy biology fields from experiments row
                date_val = exp["date"] or now_iso_date()
                new_id = self.db.add_bio_session(experiment_id, date_val)

                def _safe(key):
                    try:
                        return exp[key] or ""
                    except (KeyError, IndexError):
                        return ""

                self.db.update_bio_session(
                    new_id,
                    procedure=_safe("procedure"),
                    bio_enzyme=_safe("bio_enzyme"),
                    bio_vector=_safe("bio_vector"),
                    bio_cell_line=_safe("bio_cell_line"),
                    bio_antibiotic=_safe("bio_antibiotic"),
                    bio_expression_media=_safe("bio_expression_media"),
                    bio_induction=_safe("bio_induction"),
                    bio_biomass_yield=_safe("bio_biomass_yield"),
                    bio_protein_yield=_safe("bio_protein_yield"),
                    bio_enzyme_concentration=_safe("bio_enzyme_concentration"),
                    bio_specific_activity=_safe("bio_specific_activity"),
                    bio_sds_image_path=_safe("bio_sds_image_path"),
                    bio_akta_image_path=_safe("bio_akta_image_path"),
                )
                sessions = self.db.list_bio_sessions(experiment_id)

            self.bio_date_combo.clear()
            for s in sessions:
                self.bio_date_combo.addItem(s["date"] or "(no date)", s["id"])

            # Select the first session
            if sessions:
                self.bio_date_combo.setCurrentIndex(0)
                self._load_bio_session(sessions[0]["id"])
        finally:
            self._bio_session_loading = False

    def _load_bio_session(self, session_id: int):
        """Load a bio session's fields into the UI widgets."""
        s = self.db.get_bio_session(session_id)
        if not s:
            return
        self.current_bio_session_id = session_id

        self._exp_save_guard = True
        try:
            # Biology metadata fields
            try:
                self.bio_enzyme_edit.setText(s["bio_enzyme"] or "")
            except Exception:
                self.bio_enzyme_edit.setText("")
            try:
                self._refresh_bio_vector_dropdown()
                self._refresh_bio_cell_line_dropdown()
                self.bio_vector_edit.setCurrentText(s["bio_vector"] or "")
            except Exception:
                self.bio_vector_edit.setCurrentText("")
            try:
                self.bio_cell_line_edit.setCurrentText(s["bio_cell_line"] or "")
            except Exception:
                self.bio_cell_line_edit.setCurrentText("")
            # Dropdown combos
            try:
                val = s["bio_antibiotic"] or ""
            except Exception:
                val = ""
            self._bio_restore_combo(self.bio_antibiotic_combo, val)
            try:
                val = s["bio_expression_media"] or ""
            except Exception:
                val = ""
            self._bio_restore_combo(self.bio_expression_media_combo, val)
            try:
                val = s["bio_induction"] or ""
            except Exception:
                val = ""
            self._bio_restore_combo(self.bio_induction_combo, val)

            # Biology yield fields
            try:
                self.bio_biomass_yield_edit.setText(s["bio_biomass_yield"] or "")
            except Exception:
                self.bio_biomass_yield_edit.setText("")
            try:
                self.bio_protein_yield_edit.setText(s["bio_protein_yield"] or "")
            except Exception:
                self.bio_protein_yield_edit.setText("")
            try:
                self.bio_enzyme_conc_edit.setText(s["bio_enzyme_concentration"] or "")
            except Exception:
                self.bio_enzyme_conc_edit.setText("")
            try:
                self.bio_specific_activity_edit.setText(s["bio_specific_activity"] or "")
            except Exception:
                self.bio_specific_activity_edit.setText("")

            # Biology images
            try:
                sds_rel = s["bio_sds_image_path"] or ""
            except Exception:
                sds_rel = ""
            try:
                akta_rel = s["bio_akta_image_path"] or ""
            except Exception:
                akta_rel = ""
            if hasattr(self, "bio_sds_image"):
                self._render_bio_image_from_path(sds_rel, self.bio_sds_image, "_bio_sds_pixmap")
            if hasattr(self, "bio_akta_image"):
                self._render_bio_image_from_path(akta_rel, self.bio_akta_image, "_bio_akta_pixmap")

            # Observations/procedure (per session)
            procedure_text = s["procedure"] or ""
            if procedure_text.lstrip().startswith("<"):
                self.results_edit.setHtml(procedure_text)
            else:
                self.results_edit.setPlainText(procedure_text)
        finally:
            self._exp_save_guard = False

    def _save_bio_session_fields(self):
        """Save biology-specific fields to the current bio_sessions row."""
        if self.current_bio_session_id is None:
            return
        self.db.update_bio_session(
            self.current_bio_session_id,
            procedure=self.results_edit.toHtml(),
            bio_enzyme=self.bio_enzyme_edit.text().strip(),
            bio_vector=self.bio_vector_edit.currentText().strip(),
            bio_cell_line=self.bio_cell_line_edit.currentText().strip(),
            bio_antibiotic=self.bio_antibiotic_combo.currentText().strip()
                if self.bio_antibiotic_combo.currentIndex() >= 0
                and self.bio_antibiotic_combo.currentText() != "[Please Select]"
                else "",
            bio_expression_media=self.bio_expression_media_combo.currentText().strip()
                if self.bio_expression_media_combo.currentIndex() >= 0
                and self.bio_expression_media_combo.currentText() != "[Please Select]"
                else "",
            bio_induction=self.bio_induction_combo.currentText().strip()
                if self.bio_induction_combo.currentIndex() >= 0
                and self.bio_induction_combo.currentText() != "[Please Select]"
                else "",
            bio_biomass_yield=self.bio_biomass_yield_edit.text().strip(),
            bio_protein_yield=self.bio_protein_yield_edit.text().strip(),
            bio_enzyme_concentration=self.bio_enzyme_conc_edit.text().strip(),
            bio_specific_activity=self.bio_specific_activity_edit.text().strip(),
        )

    def _on_bio_date_combo_changed(self, index: int):
        """Handle date combo selection change — save current session, load new one."""
        if self._bio_session_loading or index < 0:
            return
        session_id = self.bio_date_combo.itemData(index)
        if session_id is None or session_id == self.current_bio_session_id:
            return
        # Save current session first
        self._save_bio_session_fields()
        # Load newly selected session
        self._load_bio_session(session_id)
        self.status_label.setText(f"Switched to session: {self.bio_date_combo.currentText()}")

    def _add_bio_date(self):
        """Add a new bio session (date) to the current biology experiment."""
        if self.current_experiment_id is None:
            return
        # Save current session before switching
        if self.current_bio_session_id is not None:
            self._save_bio_session_fields()

        today = now_iso_date()
        new_id = self.db.add_bio_session(self.current_experiment_id, today)

        # Add to combo and select
        self._bio_session_loading = True
        try:
            self.bio_date_combo.addItem(today, new_id)
            self.bio_date_combo.setCurrentIndex(self.bio_date_combo.count() - 1)
        finally:
            self._bio_session_loading = False

        # Load the new (empty) session
        self._load_bio_session(new_id)
        self.status_label.setText(f"Added new date session: {today}")

    def _remove_bio_date(self):
        """Remove the currently selected bio session after confirmation."""
        if self.current_experiment_id is None or self.current_bio_session_id is None:
            return
        count = self.bio_date_combo.count()
        if count <= 1:
            QMessageBox.information(
                self,
                "Cannot remove",
                "Cannot remove the last date session. "
                "An experiment must have at least one.",
            )
            return
        date_text = self.bio_date_combo.currentText()
        if (
            QMessageBox.question(
                self,
                "Remove date session",
                f"Remove the session for '{date_text}' and all its data?",
            )
            != QMessageBox.Yes
        ):
            return
        self.db.delete_bio_session(self.current_bio_session_id)
        self.current_bio_session_id = None
        # Remove from combo and select the next available session
        self._bio_session_loading = True
        try:
            idx = self.bio_date_combo.currentIndex()
            self.bio_date_combo.removeItem(idx)
        finally:
            self._bio_session_loading = False
        new_idx = min(idx, self.bio_date_combo.count() - 1)
        if new_idx >= 0:
            self.bio_date_combo.setCurrentIndex(new_idx)
            sid = self.bio_date_combo.itemData(new_idx)
            if sid is not None:
                self._load_bio_session(sid)
        self.status_label.setText(f"Removed date session: {date_text}")

    def _set_todays_date(self):
        self.date_edit.setText(now_iso_date())
        self._save_experiment_fields()

    def _save_completed(self):
        if self._exp_save_guard or self.current_experiment_id is None or self.show_bin:
            return
        exp = self.db.get_experiment(self.current_experiment_id)
        if exp and int(exp["is_deleted"]) == 1:
            return
        self.db.update_experiment(
            self.current_experiment_id,
            is_completed=1 if self.completed_chk.isChecked() else 0,
        )
        self._refresh_experiment_list()
        self.status_label.setText("Updated completed status.")

    def _save_experiment_fields(self):
        if self._exp_save_guard or self.current_experiment_id is None or self.show_bin:
            return
        exp = self.db.get_experiment(self.current_experiment_id)
        if exp and int(exp["is_deleted"]) == 1:
            return
        title = self.title_edit.text().strip() or "Untitled"
        is_bio = getattr(self, "current_experiment_kind", "chemistry") == "biology"

        if is_bio and self.current_bio_session_id is not None:
            # Biology: save shared fields to experiments, bio data to bio_sessions
            self.db.update_experiment(
                self.current_experiment_id,
                title=title,
                yield_value=normalize_decimal_text(self.yield_value_edit.text().strip()),
                yield_unit=self.yield_unit_edit.text().strip(),
            )
            # Save session-specific data (and update session date)
            self._save_bio_session_fields()
            # Keep the experiments.date in sync with the active session date
            idx = self.bio_date_combo.currentIndex()
            if idx >= 0:
                self.db.update_experiment(
                    self.current_experiment_id,
                    date=self.bio_date_combo.itemText(idx) or now_iso_date(),
                )
        else:
            # Chemistry (or biology without session): save everything to experiments
            self.db.update_experiment(
                self.current_experiment_id,
                title=title,
                date=self.date_edit.text().strip() or now_iso_date(),
                procedure=self.results_edit.toHtml(),
                yield_value=normalize_decimal_text(self.yield_value_edit.text().strip()),
                yield_unit=self.yield_unit_edit.text().strip(),
                bio_enzyme=self.bio_enzyme_edit.text().strip(),
                bio_vector=self.bio_vector_edit.currentText().strip(),
                bio_cell_line=self.bio_cell_line_edit.currentText().strip(),
                bio_antibiotic=self.bio_antibiotic_combo.currentText().strip()
                    if self.bio_antibiotic_combo.currentIndex() >= 0
                    and self.bio_antibiotic_combo.currentText() != "[Please Select]"
                    else "",
                bio_expression_media=self.bio_expression_media_combo.currentText().strip()
                    if self.bio_expression_media_combo.currentIndex() >= 0
                    and self.bio_expression_media_combo.currentText() != "[Please Select]"
                    else "",
                bio_induction=self.bio_induction_combo.currentText().strip()
                    if self.bio_induction_combo.currentIndex() >= 0
                    and self.bio_induction_combo.currentText() != "[Please Select]"
                    else "",
                bio_biomass_yield=self.bio_biomass_yield_edit.text().strip(),
                bio_protein_yield=self.bio_protein_yield_edit.text().strip(),
                bio_enzyme_concentration=self.bio_enzyme_conc_edit.text().strip(),
                bio_specific_activity=self.bio_specific_activity_edit.text().strip(),
                yield_product_mr=self.yield_product_mr_edit.text().strip()
                    if hasattr(self, "yield_product_mr_edit") else "",
                yield_actual_mass=self.yield_actual_mass_edit.text().strip()
                    if hasattr(self, "yield_actual_mass_edit") else "",
                yield_percentage=self.yield_percentage_display.text().strip()
                    if hasattr(self, "yield_percentage_display") else "",
            )
        self.header_label.setText(title)
        self._refresh_experiment_list()
        self.status_label.setText("Saved.")

    def _save_results_only(self):
        """Lighter save used while typing in the Results box (no list refresh)."""
        if self._exp_save_guard or self.current_experiment_id is None or self.show_bin:
            return
        exp = self.db.get_experiment(self.current_experiment_id)
        if exp and int(exp["is_deleted"]) == 1:
            return
        is_bio = getattr(self, "current_experiment_kind", "chemistry") == "biology"
        if is_bio and self.current_bio_session_id is not None:
            self.db.update_bio_session(
                self.current_bio_session_id,
                procedure=self.results_edit.toHtml(),
            )
        else:
            self.db.update_experiment(
                self.current_experiment_id,
                procedure=self.results_edit.toHtml(),
            )
        self.status_label.setText("Saved.")

    # ---------- Scheme ----------
    def _scheme_dir_for_experiment(self) -> Path:
        proj = f"project_{self.current_project_id}"
        exp = f"exp_{self.current_experiment_id}"
        d = self.paths.data_dir / proj / SCHEMES_DIRNAME / exp
        d.mkdir(parents=True, exist_ok=True)
        return d

    def _bio_image_dir_for_experiment(self) -> Path:
        """Directory to store biology-related images (SDS-PAGE, ÄKTA).

        When a bio session is active, images are stored per-session to avoid
        filename collisions between dates.
        """
        proj = f"project_{self.current_project_id}"
        exp = f"exp_{self.current_experiment_id}"
        if self.current_bio_session_id is not None:
            session = f"session_{self.current_bio_session_id}"
            d = self.paths.data_dir / proj / BIO_IMAGES_DIRNAME / exp / session
        else:
            d = self.paths.data_dir / proj / BIO_IMAGES_DIRNAME / exp
        d.mkdir(parents=True, exist_ok=True)
        return d

    def _attach_scheme_chemdraw(self):
        if self.current_experiment_id is None or self.show_bin:
            return
        src_path, _ = QFileDialog.getOpenFileName(
            self,
            "Attach ChemDraw scheme",
            "",
            "ChemDraw files (*.cdx *.cdxml);;All Files (*.*)",
        )
        if not src_path:
            return
        src = Path(src_path)
        dst_dir = self._scheme_dir_for_experiment()
        dst_name = f"scheme_chemdraw_{now_stamp()}_{safe_filename(src.name)}"
        dst = dst_dir / dst_name
        shutil.copy2(src, dst)
        # Delete original file after importing into the journal
        self._delete_original_file_after_import(src)
        rel = str(dst.relative_to(self.paths.app_dir))

        # Store path in experiment row
        self.db.update_experiment(
            self.current_experiment_id, reaction_scheme_chemdraw_path=rel
        )
        self._update_scheme_chemdraw_ui(rel)

        # Delete original ChemDraw file (global behaviour)
        self._maybe_delete_original_if_chemdraw(src)

        self.status_label.setText("ChemDraw scheme attached.")

    def _scheme_chemdraw_drag_enter(self, event):
        """Accept drops of ChemDraw files onto the scheme preview."""
        if event.mimeData().hasUrls():
            # Check if any of the files are ChemDraw files
            for url in event.mimeData().urls():
                if url.isLocalFile():
                    path = url.toLocalFile().lower()
                    if path.endswith('.cdx') or path.endswith('.cdxml'):
                        event.acceptProposedAction()
                        return
        event.ignore()

    def _scheme_chemdraw_drop_event(self, event):
        """Handle a ChemDraw file dropped onto the scheme preview."""
        if self.current_experiment_id is None or self.show_bin:
            event.ignore()
            return

        urls = event.mimeData().urls()
        first_path = None
        for url in urls:
            if url.isLocalFile():
                local_path = url.toLocalFile()
                if local_path and (local_path.lower().endswith('.cdx') or local_path.lower().endswith('.cdxml')):
                    first_path = local_path
                    break

        if not first_path:
            event.ignore()
            return

        src = Path(first_path)
        if not src.exists() or not src.is_file():
            event.ignore()
            return

        # Copy the file to the scheme directory
        dst_dir = self._scheme_dir_for_experiment()
        dst_name = f"scheme_chemdraw_{now_stamp()}_{safe_filename(src.name)}"
        dst = dst_dir / dst_name
        try:
            shutil.copy2(src, dst)
        except Exception as e:
            QMessageBox.warning(
                self, "Copy failed", f"Could not copy ChemDraw file into journal:\n{e}"
            )
            event.ignore()
            return

        rel = str(dst.relative_to(self.paths.app_dir))

        # Store path in experiment row
        self.db.update_experiment(
            self.current_experiment_id, reaction_scheme_chemdraw_path=rel
        )
        self._update_scheme_chemdraw_ui(rel)

        # Delete original file after importing into the journal
        self._delete_original_file_after_import(src)

        event.acceptProposedAction()
        self.status_label.setText("ChemDraw scheme attached via drag-and-drop.")

    def _open_scheme_chemdraw(self):
        if self.current_experiment_id is None:
            return
        exp = self.db.get_experiment(self.current_experiment_id)
        rel = (exp["reaction_scheme_chemdraw_path"] or "").strip() if exp else ""
        if not rel:
            QMessageBox.information(
                self,
                "No ChemDraw file",
                "No ChemDraw scheme is attached to this experiment.",
            )
            return
        src = self.paths.app_dir / rel
        if not src.exists():
            QMessageBox.warning(
                self, "Missing file", f"ChemDraw file not found:\n{src}"
            )
            return
        try:
            os.startfile(str(src))
        except Exception as e:
            QMessageBox.warning(self, "Open failed", f"Could not open file:\n{e}")

    def _delete_scheme_chemdraw(self):
        if self.current_experiment_id is None:
            return
        exp = self.db.get_experiment(self.current_experiment_id)
        rel = (exp["reaction_scheme_chemdraw_path"] or "").strip() if exp else ""
        if not rel:
            return
        if (
            QMessageBox.question(
                self,
                "Delete ChemDraw Scheme",
                "Delete the attached ChemDraw scheme file?",
            )
            != QMessageBox.Yes
        ):
            return
        abs_path = self.paths.app_dir / rel
        if abs_path.exists():
            try:
                abs_path.unlink()
            except Exception:
                pass
        self.db.update_experiment(
            self.current_experiment_id, reaction_scheme_chemdraw_path=""
        )
        self._update_scheme_chemdraw_ui("")
        self.status_label.setText("Deleted ChemDraw scheme.")

    def _download_scheme_chemdraw(self):
        if self.current_experiment_id is None:
            return
        exp = self.db.get_experiment(self.current_experiment_id)
        rel = (exp["reaction_scheme_chemdraw_path"] or "").strip() if exp else ""
        if not rel:
            QMessageBox.information(
                self,
                "No ChemDraw file",
                "No ChemDraw scheme is attached to this experiment.",
            )
            return
        src = self.paths.app_dir / rel
        if not src.exists():
            QMessageBox.warning(
                self, "Missing file", f"ChemDraw file not found:\n{src}"
            )
            return

        dst = desktop_dir() / src.name
        if dst.exists():
            dst = desktop_dir() / f"{src.stem}_{now_stamp()}{src.suffix}"
        try:
            shutil.copy2(src, dst)
            self.status_label.setText(
                f"Downloaded ChemDraw scheme to Desktop: {dst.name}"
            )
        except Exception as e:
            QMessageBox.warning(self, "Download failed", f"Could not copy file:\n{e}")

    def _update_scheme_chemdraw_ui(self, rel: str):
        rel = (rel or "").strip()
        if hasattr(self, "scheme_chemdraw_label"):
            if rel:
                self.scheme_chemdraw_label.setText(
                    f"ChemDraw: {shorten_label(Path(rel).name)}"
                )
            else:
                self.scheme_chemdraw_label.setText("ChemDraw: (none)")
        if hasattr(self, "scheme_open_chemdraw_btn"):
            self.scheme_open_chemdraw_btn.setEnabled(bool(rel))
        if hasattr(self, "scheme_download_chemdraw_btn"):
            self.scheme_download_chemdraw_btn.setEnabled(bool(rel))
        if hasattr(self, "scheme_delete_chemdraw_btn"):
            self.scheme_delete_chemdraw_btn.setEnabled(bool(rel))

    def _set_scheme_image(self):
        if self.current_experiment_id is None or self.show_bin:
            return
        src_path, _ = QFileDialog.getOpenFileName(
            self,
            "Select scheme image",
            "",
            "Images (*.png *.jpg *.jpeg *.bmp *.gif);;All Files (*.*)",
        )
        if not src_path:
            return
        src = Path(src_path)
        dst_dir = self._scheme_dir_for_experiment()
        dst_name = f"scheme_{now_stamp()}_{safe_filename(src.name)}"
        dst = dst_dir / dst_name
        shutil.copy2(src, dst)
        rel = dst.relative_to(self.paths.app_dir)
        self.db.update_experiment(
            self.current_experiment_id, reaction_scheme_path=str(rel)
        )
        self._render_scheme_preview(str(rel))
        self.status_label.setText("Scheme image set.")

    def _paste_scheme_image(self):
        if self.current_experiment_id is None or self.show_bin:
            return
        clip = QApplication.clipboard()
        img = clip.image()
        if img.isNull():
            QMessageBox.information(
                self,
                "No image in clipboard",
                "Copy a screenshot first (Win+Shift+S), then click Paste scheme.",
            )
            return
        dst_dir = self._scheme_dir_for_experiment()
        dst_name = f"scheme_paste_{now_stamp()}.png"
        dst = dst_dir / dst_name
        ok = img.save(str(dst), "PNG")
        if not ok:
            QMessageBox.warning(self, "Paste failed", "Could not save clipboard image.")
            return
        rel = dst.relative_to(self.paths.app_dir)
        self.db.update_experiment(
            self.current_experiment_id, reaction_scheme_path=str(rel)
        )
        self._render_scheme_preview(str(rel))
        self.status_label.setText("Scheme pasted from clipboard.")

    def _open_scheme_image(self):
        if self.current_experiment_id is None:
            return
        exp = self.db.get_experiment(self.current_experiment_id)
        rel = (exp["reaction_scheme_path"] or "").strip()
        if not rel:
            QMessageBox.information(self, "No scheme", "No scheme image is set.")
            return
        abs_path = self.paths.app_dir / rel
        if abs_path.exists():
            os.startfile(str(abs_path))
        else:
            QMessageBox.warning(
                self, "Missing file", f"Scheme file not found:\n{abs_path}"
            )

    def _clear_scheme_image(self):
        if self.current_experiment_id is None or self.show_bin:
            return
        self.db.update_experiment(self.current_experiment_id, reaction_scheme_path="")
        self._render_scheme_preview("")
        self.status_label.setText("Cleared scheme image.")

    def _render_scheme_preview(self, rel_path: str):
        if not rel_path:
            self.scheme_preview.setText("No scheme image set.")
            self.scheme_preview.setPixmap(QPixmap())
            return
        abs_path = self.paths.app_dir / rel_path
        if not abs_path.exists():
            self.scheme_preview.setText("Scheme file missing.")
            self.scheme_preview.setPixmap(QPixmap())
            return
        pix = QPixmap(str(abs_path))
        if pix.isNull():
            self.scheme_preview.setText("Cannot preview this file.")
            self.scheme_preview.setPixmap(QPixmap())
            return
        scaled = pix.scaled(
            self.scheme_preview.width(),
            180,
            Qt.KeepAspectRatio,
            Qt.SmoothTransformation,
        )
        self.scheme_preview.setPixmap(scaled)
        self.scheme_preview.setText("")

    # ---------- Components ----------
    def _make_centered_item(self, text: str) -> QTableWidgetItem:
        it = QTableWidgetItem(text if text is not None else "")
        it.setTextAlignment(Qt.AlignCenter)
        return it

    def _components_context_menu(self, pos):
        if self.current_experiment_id is None or self.show_bin:
            return
        index = self.components_table.indexAt(pos)
        if not index.isValid():
            return

        menu = QMenu(self)
        jump_action = menu.addAction("Go to reagent in Reagents tab")
        chosen = menu.exec(self.components_table.viewport().mapToGlobal(pos))
        if chosen != jump_action:
            return

        row = index.row()
        compound = (self._cell(row, COL_COMPOUND) or "").strip()
        if not compound:
            QMessageBox.information(
                self, "No compound name", "Enter a compound name first."
            )
            return

        reagent = self._best_match_reagent_row(compound)
        if not reagent:
            QMessageBox.information(
                self,
                "No matching reagent",
                "No reagent matched this compound in the Reagents tab.",
            )
            return

        self._jump_to_reagent(reagent)

    def _components_goto_selected_reagent(self):
        """Jump from the selected experimental row to the matching reagent in the Reagents tab."""
        if self.current_experiment_id is None or self.show_bin:
            return
        row_id, row = self._selected_component_row_id()
        if row is None:
            QMessageBox.information(
                self, "No selection", "Select a row in the table first."
            )
            return
        compound = (self._cell(row, COL_COMPOUND) or "").strip()
        if not compound:
            QMessageBox.information(
                self, "No compound name", "Enter a compound name first."
            )
            return
        reagent = self._best_match_reagent_row(compound)
        if not reagent:
            QMessageBox.information(
                self,
                "No matching reagent",
                "No reagent matched this compound in the Reagents tab.",
            )
            return
        self._jump_to_reagent(reagent)

    def _reload_components(self):
        if self.current_experiment_id is None:
            return
        rows = self.db.list_components(self.current_experiment_id)

        # Ensure at least a basic reagent + solvent setup for completely empty/legacy experiments.
        # Once rows exist, the last row is always treated as the solvent row, regardless of its label,
        # so renaming "[solvent]" will NOT cause a new solvent row to be created.
        if not rows:
            try:
                first_id = self.db.add_component_row(self.current_experiment_id)
                solvent_id = self.db.add_component_row(self.current_experiment_id)
                first_eq = ensure_unit_suffix("1", UNITS["equiv"])
                self.db.update_component_row(first_id, equiv=first_eq)
                self.db.update_component_row(
                    solvent_id, compound="[solvent]", mass="–", equiv="–"
                )
                rows = self.db.list_components(self.current_experiment_id)
            except Exception:
                pass

        self._components_loading = True
        self.components_table.setRowCount(0)

        for r in rows:
            row = self.components_table.rowCount()
            self.components_table.insertRow(row)

            it_id = QTableWidgetItem(str(r["id"]))
            it_id.setFlags(it_id.flags() & ~Qt.ItemIsEditable)
            it_id.setTextAlignment(Qt.AlignCenter)
            self.components_table.setItem(row, COL_ID, it_id)

            # sqlite3.Row does not support .get(), so guard access to optional
            # columns like "conc" by checking the available keys first.
            conc_val = ""
            try:
                if "conc" in r.keys():
                    conc_val = r["conc"]
            except Exception:
                conc_val = ""

            vals = [
                r["compound"],
                r["mr"],
                r["density"],
                r["volume"],
                r["mass"],
                r["mmol"],
                conc_val,
                r["equiv"],
                r["safety"],
            ]
            for c, v in enumerate(vals, start=1):
                item = self._make_centered_item(v or "")
                if c == COL_CONC:
                    item.setFlags(item.flags() & ~Qt.ItemIsEditable)
                self.components_table.setItem(row, c, item)

        # Ensure the final row (solvent row) uses normal styling regardless of its label
        row_count = self.components_table.rowCount()
        if row_count >= 1:
            last = row_count - 1
            comp_item = self.components_table.item(last, COL_COMPOUND)
            if comp_item is not None:
                comp_font = comp_item.font()
                comp_font.setItalic(False)
                comp_item.setFont(comp_font)

        self._components_loading = False
        self._adjust_components_table_height()

    def _adjust_components_table_height(self):
        header_h = self.components_table.horizontalHeader().height()
        rows = self.components_table.rowCount()
        if rows == 0:
            self.components_table.setFixedHeight(header_h + 40)
            return
        total = header_h + 6
        for r in range(rows):
            total += self.components_table.rowHeight(r)
        total += 12
        self.components_table.setFixedHeight(total)

    def _selected_component_row_id(self):
        sel = self.components_table.selectionModel().selectedRows()
        if not sel:
            return None, None
        row = sel[0].row()
        row_id = int(self.components_table.item(row, COL_ID).text())
        return row_id, row

    def _add_component_row(self):
        if self.current_experiment_id is None or self.show_bin:
            return

        # Remember the current last row (treated as solvent row) so it stays last
        prev_rows = self.db.list_components(self.current_experiment_id)
        last_row_id = int(prev_rows[-1]["id"]) if prev_rows else None

        new_id = self.db.add_component_row(self.current_experiment_id)

        # If there was a last row before insertion, move the new row up once so the
        # previous last row remains at the bottom (solvent row), even if it was renamed.
        if last_row_id is not None:
            try:
                self.db.move_component(self.current_experiment_id, new_id, "up")
            except Exception:
                pass

        self._reload_components()
        self.status_label.setText("Added row.")

    def _remove_component_row(self):
        if self.show_bin:
            return
        row_id, _ = self._selected_component_row_id()
        if row_id is None:
            QMessageBox.information(
                self, "No selection", "Select a row in the table first."
            )
            return
        self.db.delete_component_row(row_id)
        self._reload_components()
        self.status_label.setText("Removed row.")

    def _move_component_row(self, direction: str):
        if self.show_bin:
            return
        row_id, _ = self._selected_component_row_id()
        if row_id is None:
            QMessageBox.information(
                self, "No selection", "Select a row in the table first."
            )
            return
        self.db.move_component(self.current_experiment_id, row_id, direction)
        self._reload_components()
        self.status_label.setText("Moved row.")

    def _cell(self, row: int, col: int) -> str:
        it = self.components_table.item(row, col)
        return it.text() if it else ""

    def _set_cell_text(self, row: int, col: int, text: str):
        it = self.components_table.item(row, col)
        if it is None:
            it = QTableWidgetItem()
            it.setTextAlignment(Qt.AlignCenter)
            self.components_table.setItem(row, col, it)
        it.setText(str(text))
        it.setTextAlignment(Qt.AlignCenter)
        if col == COL_CONC:
            it.setFlags(it.flags() & ~Qt.ItemIsEditable)
        return

    def _infer_mass_unit(self, mass_text: str) -> str:
        """Infer mass unit ('mg' or 'g') from the mass cell text.
        Defaults to 'mg' if no explicit unit is found.
        """
        t = (mass_text or "").lower()
        if "mg" in t:
            return "mg"
        if " g" in t or t.endswith("g"):
            return "g"
        return "mg"

    # ---- Reagent autocomplete ('?' trigger in results_edit) ----

    def _try_show_reagent_popup(self) -> bool:
        """Show reagent autocomplete popup. Returns True if popup was shown."""
        if not hasattr(self, 'components_table'):
            return False
        row_count = self.components_table.rowCount()
        if row_count == 0:
            return False

        reagents = []
        for r in range(row_count):
            name = self._cell(r, COL_COMPOUND).strip()
            if name:
                reagents.append((name, r))
        if not reagents:
            return False

        # Lazy-init the popup widget
        if self._reagent_popup is None:
            from widgets import ReagentAutoCompletePopup
            self._reagent_popup = ReagentAutoCompletePopup(self)
            self._reagent_popup.row_clicked.connect(self._on_reagent_autocomplete_selected)

        self._reagent_popup.populate(reagents)
        self._reagent_filter_text = ""
        self._reagent_popup_active = True

        # Record cursor position before the '+' would be inserted
        cursor = self.results_edit.textCursor()
        self._reagent_trigger_pos = cursor.position()

        # Position popup just below the text cursor
        cursor_rect = self.results_edit.cursorRect()
        global_pos = self.results_edit.mapToGlobal(cursor_rect.bottomLeft())
        global_pos.setY(global_pos.y() + 2)
        self._reagent_popup.show_at(global_pos)

        return True

    def _on_reagent_autocomplete_selected(self, table_row):
        """Handle reagent selection — insert formatted amount string."""
        self._reagent_popup_active = False
        self._reagent_popup.hide()

        formatted = self._format_reagent_amount(table_row)

        # Remove the filter text that was typed into the editor
        cursor = self.results_edit.textCursor()
        chars_to_remove = len(self._reagent_filter_text)
        if chars_to_remove > 0:
            cursor.setPosition(self._reagent_trigger_pos)
            cursor.setPosition(
                self._reagent_trigger_pos + chars_to_remove,
                cursor.MoveMode.KeepAnchor,
            )
            cursor.removeSelectedText()

        # Insert the formatted string at the trigger position
        cursor.setPosition(self._reagent_trigger_pos)
        cursor.insertText(formatted)
        self.results_edit.setTextCursor(cursor)
        self.results_edit.setFocus()

    def _dismiss_reagent_popup(self):
        """Dismiss the reagent popup and remove filter text from editor."""
        self._reagent_popup_active = False
        if self._reagent_popup:
            self._reagent_popup.hide()

        # Remove any filter text that was typed into the editor
        cursor = self.results_edit.textCursor()
        chars_to_remove = len(self._reagent_filter_text)
        if chars_to_remove > 0:
            cursor.setPosition(self._reagent_trigger_pos)
            cursor.setPosition(
                self._reagent_trigger_pos + chars_to_remove,
                cursor.MoveMode.KeepAnchor,
            )
            cursor.removeSelectedText()
            self.results_edit.setTextCursor(cursor)

        self.results_edit.setFocus()

    def _format_reagent_amount(self, row: int) -> str:
        """Build formatted amount string for a reagent row.

        Returns e.g. '(1.5 g, 10.0 mmol)' for solids,
        '(5.0 mL, 12.3 mmol)' for liquids, '(10 mL)' for solvents.
        """
        from utils import extract_first_number, format_float

        density_val = extract_first_number(self._cell(row, COL_DENSITY))
        volume_val = extract_first_number(self._cell(row, COL_VOLUME))
        mass_text = self._cell(row, COL_MASS)
        mass_val = extract_first_number(mass_text)
        mmol_val = extract_first_number(self._cell(row, COL_MMOL))
        mass_unit = self._infer_mass_unit(mass_text)

        parts = []
        if density_val and volume_val:
            # Liquid reagent — report volume
            parts.append(f"{format_float(volume_val)} mL")
            if mmol_val:
                parts.append(f"{format_float(mmol_val)} mmol")
        elif mass_val:
            # Solid reagent — report mass
            parts.append(f"{format_float(mass_val)} {mass_unit}")
            if mmol_val:
                parts.append(f"{format_float(mmol_val)} mmol")
        elif volume_val:
            # Solvent — volume only
            parts.append(f"{format_float(volume_val)} mL")

        compound_name = self._cell(row, COL_COMPOUND).strip()
        if parts:
            return f"{compound_name} (" + ", ".join(parts) + ")"
        # Fallback: just the compound name
        return compound_name

    # ---- End reagent autocomplete ----

    def _get_reagent_mass_mode(self) -> str:
        """Mass mode driven by the 1-equiv (first) reagent row.
        Returns 'mg' or 'g'. Defaults to 'mg' if not determinable.
        """
        try:
            if self.components_table.rowCount() <= 0:
                return "mg"
            mass_text = self._cell(0, COL_MASS) or ""
            return self._infer_mass_unit(mass_text)
        except Exception:
            return "mg"

    def _scale_unit_if_needed(self, value: float, unit: str) -> tuple[float, str]:
        """If value >= 1000 in mg or µL, convert to g or mL respectively."""
        if value is None:
            return value, unit
        if unit == "mg" and value >= 1000.0:
            return value / 1000.0, "g"
        if unit == "µL" and value >= 1000.0:
            return value / 1000.0, "mL"
        return value, unit

    def _format_with_unit_and_scaling(
        self, value: float, unit: str, decimals: int = 2
    ) -> str:
        v, u = self._scale_unit_if_needed(value, unit)
        return ensure_unit_suffix(format_float(v, decimals=decimals), u)

    def _apply_unit_if_needed(self, row: int, col: int):
        if self._unit_append_guard:
            return
        unit_map = {
            COL_MR: UNITS["mr"],
            COL_DENSITY: UNITS["density"],
            # Do not auto-append units for volume or mass; let user and auto-calc logic control them
            COL_MMOL: UNITS["mmol"],
            COL_EQUIV: UNITS["equiv"],
        }
        if col not in unit_map:
            return
        it = self.components_table.item(row, col)
        if not it:
            return
        original = normalize_decimal_text(it.text())
        updated = ensure_unit_suffix(original, unit_map[col])
        if updated != original:
            self._unit_append_guard = True
            try:
                it.setText(updated)
                it.setTextAlignment(Qt.AlignCenter)
            finally:
                self._unit_append_guard = False
        else:
            if original != it.text():
                self._unit_append_guard = True
                try:
                    it.setText(original)
                    it.setTextAlignment(Qt.AlignCenter)
                finally:
                    self._unit_append_guard = False

    def _autofill_from_reagent_bestmatch(self, row: int):
        compound = (self._cell(row, COL_COMPOUND) or "").strip()
        if not compound:
            return

        # Check if this row is marked as manual entry (bypass auto-fill)
        row_id_item = self.components_table.item(row, COL_ID)
        if row_id_item is None:
            return
        row_id = int(row_id_item.text())

        try:
            if self.db.is_component_manual_entry(row_id):
                return
        except Exception:
            pass

        reagent = self._best_match_reagent_row(compound)
        if not reagent:
            return

        tox = (reagent["toxicity"] or "").strip()
        mw = (reagent["mw"] or "").strip()
        dens = (reagent["density"] or "").strip()

        mw = ensure_unit_suffix(mw, UNITS["mr"]) if mw else ""
        dens = ensure_unit_suffix(dens, UNITS["density"]) if dens else ""
        if not dens:
            dens = "–"

        self._components_loading = True
        try:
            # Safety: only fill if blank, so manual notes are preserved
            current_safety = (self._cell(row, COL_SAFETY) or "").strip()
            if tox and not current_safety:
                self._set_cell_text(row, COL_SAFETY, tox)
                self.db.update_component_row(row_id, safety=tox)

            # Always refresh Mᵣ and density from the reagent entry
            if mw:
                self._set_cell_text(row, COL_MR, mw)
                self.db.update_component_row(row_id, mr=mw)

            if dens:
                self._set_cell_text(row, COL_DENSITY, dens)
                self.db.update_component_row(row_id, density=dens)
                # If density is explicitly "–", also set volume to "–" if empty
                if dens == "–":
                    current_vol = (self._cell(row, COL_VOLUME) or "").strip()
                    if not current_vol:
                        self._set_cell_text(row, COL_VOLUME, "–")
                        self.db.update_component_row(row_id, volume="–")
        finally:
            self._components_loading = False

    def _get_reference_mmol(self):
        for r in range(self.components_table.rowCount()):
            eq = extract_first_number(self._cell(r, COL_EQUIV))
            mmol = extract_first_number(self._cell(r, COL_MMOL))
            if (
                eq is not None
                and abs(eq - 1.0) < 1e-9
                and mmol is not None
                and mmol > 0
            ):
                return mmol
        for r in range(self.components_table.rowCount()):
            mmol = extract_first_number(self._cell(r, COL_MMOL))
            if mmol is not None and mmol > 0:
                return mmol
        return None

    def _auto_calc_row_from_equiv(self, row: int):
        ref_mmol = self._get_reference_mmol()
        if ref_mmol is None or ref_mmol <= 0:
            return

        eq = extract_first_number(self._cell(row, COL_EQUIV))
        if eq is None:
            return

        mr = extract_first_number(self._cell(row, COL_MR))
        dens_raw = (self._cell(row, COL_DENSITY) or "").strip()
        dens_is_dash = dens_raw in ("–", "-", "—")
        dens = extract_first_number(dens_raw)

        target_mmol = eq * ref_mmol
        row_id = int(self.components_table.item(row, COL_ID).text())

        # Helper: treat empty strings and dash placeholders as "needs calculation"
        def _is_blank_or_dash(val):
            v = (val or "").strip()
            return v == "" or v in ("–", "-", "—")

        # Always recalculate mmol from equiv
        mmol_txt = ensure_unit_suffix(format_float(target_mmol), UNITS["mmol"])
        self._components_loading = True
        try:
            self._set_cell_text(row, COL_MMOL, mmol_txt)
            self.db.update_component_row(row_id, mmol=mmol_txt)
        finally:
            self._components_loading = False

        if mr is not None and mr > 0:
            # Always recalculate mass from mmol and Mr
            mass_mg = target_mmol * mr  # mg
            mode = self._get_reagent_mass_mode()
            if mode == "g":
                mass_val = mass_mg / 1000.0
                mass_unit = "g"
            else:
                mass_val = mass_mg
                mass_unit = "mg"
            mass_txt = self._format_with_unit_and_scaling(mass_val, mass_unit)
            self._components_loading = True
            try:
                self._set_cell_text(row, COL_MASS, mass_txt)
                self.db.update_component_row(row_id, mass=mass_txt)
            finally:
                self._components_loading = False

        if dens_is_dash:
            if _is_blank_or_dash(self._cell(row, COL_VOLUME)):
                self._components_loading = True
                try:
                    self._set_cell_text(row, COL_VOLUME, "–")
                    self.db.update_component_row(row_id, volume="–")
                finally:
                    self._components_loading = False
            return

        mass_text = self._cell(row, COL_MASS) or ""
        mass_num = extract_first_number(mass_text)
        if dens is not None and dens > 0 and mass_num is not None:
            rows = self.components_table.rowCount()
            is_solvent_row = rows > 0 and row == rows - 1

            # Convert entered mass to grams for computation
            entered_unit = self._infer_mass_unit(mass_text)
            mass_g = (mass_num / 1000.0) if entered_unit == "mg" else mass_num

            if is_solvent_row:
                # Solvent row: always display in mL
                vol_val = mass_g / dens
                vol_unit = "mL"
            else:
                mode = self._get_reagent_mass_mode()
                if mode == "g":
                    vol_val = mass_g / dens
                    vol_unit = "mL"
                else:
                    vol_val = (mass_g / dens) * 1000.0
                    vol_unit = "µL"

            vol_txt = self._format_with_unit_and_scaling(vol_val, vol_unit)
            self._components_loading = True
            try:
                self._set_cell_text(row, COL_VOLUME, vol_txt)
                self.db.update_component_row(row_id, volume=vol_txt)
            finally:
                self._components_loading = False

    def _auto_calculate_table_general(self):
        """Auto-fill the experimental components table.

        # Ensure solvent row mmol shows a dash (visual only) before calculations
        rows = self.components_table.rowCount()
        if rows > 0:
            solvent_row = rows - 1
            item = self.components_table.item(solvent_row, COL_MMOL) if "COL_MMOL" in globals() or True else None
            # Gracefully ignore if table layout changes
            try:
                if item is not None:
                    item.setText("–")
            except Exception:
                pass


        On each click:
        - Reagent lookup runs for ALL reagent rows (fills Mᵣ / density, and safety if blank).
        - The 1st row (index 0) is treated as the reference (1 equiv) row.
          If it has mass + Mᵣ, we (re)calculate its mmol.
        - ALL other reagent rows (excluding the final solvent row) are recalculated
          relative to the 1st row using their equivalents, overwriting mmol/mass/volume.
        - Solvent row (last row) is never altered by this autofill.
        - Display units for autofilled reagent rows are driven by the mass unit typed in row 0:
            * if row 0 mass contains 'g' → masses in g and volumes in mL
            * otherwise → masses in mg and volumes in µL
          Plus: if an autofilled mg/µL value is ≥ 1000, it is shown as g/mL respectively.
        """
        rows = self.components_table.rowCount()
        if rows <= 0:
            return

        solvent_row = rows - 1  # last row is solvent

        # 0) Reagent auto-fill for all reagent rows (before numeric calculations)
        for r in range(0, solvent_row):
            try:
                self._autofill_from_reagent_bestmatch(r)
            except Exception:
                # Do not let a single failing row block the whole autofill
                pass

        # 1) Determine reference mmol from row 0
        mr0 = extract_first_number(self._cell(0, COL_MR))
        mass0_text = self._cell(0, COL_MASS) or ""
        mass0_num = extract_first_number(mass0_text)
        mmol0_num = extract_first_number(self._cell(0, COL_MMOL))

        ref_mmol = None
        # Prefer recalculating mmol from mass + Mr
        if mr0 is not None and mr0 > 0 and mass0_num is not None:
            unit0 = self._infer_mass_unit(mass0_text)
            mass0_mg = (mass0_num * 1000.0) if unit0 == "g" else mass0_num
            ref_mmol = mass0_mg / mr0
        elif mmol0_num is not None and mmol0_num > 0:
            # Fall back to an existing mmol value only if we can't derive it
            # from mass + Mr.
            ref_mmol = mmol0_num

        if ref_mmol is None or ref_mmol <= 0:
            # Nothing to base calculations on yet
            return

        # Always refresh row 0 mmol to keep it consistent with mass + Mr changes
        row0_id = int(self.components_table.item(0, COL_ID).text())
        mmol0_txt = ensure_unit_suffix(format_float(ref_mmol), UNITS["mmol"])
        self._components_loading = True
        try:
            self._set_cell_text(0, COL_MMOL, mmol0_txt)
            self.db.update_component_row(row0_id, mmol=mmol0_txt)
        finally:
            self._components_loading = False

        # Output mode for reagent rows, based on the 1st row's mass unit
        mode = self._get_reagent_mass_mode()  # 'mg' or 'g'

        # 2) Recalculate all OTHER reagent rows based on equivalents
        for r in range(1, solvent_row):
            row_id = int(self.components_table.item(r, COL_ID).text())

            equiv = extract_first_number(self._cell(r, COL_EQUIV))
            if equiv is None:
                continue

            target_mmol = ref_mmol * equiv
            mmol_txt = ensure_unit_suffix(format_float(target_mmol), UNITS["mmol"])

            mr = extract_first_number(self._cell(r, COL_MR))
            dens = extract_first_number((self._cell(r, COL_DENSITY) or "").strip())

            # Mass from mmol + Mr (always computed in mg internally)
            mass_txt = ""
            mass_mg = None
            if mr is not None and mr > 0:
                mass_mg = target_mmol * mr  # mg
                if mode == "g":
                    # Prefer mg for amounts below 1 g; otherwise show in g
                    if mass_mg < 1000.0:
                        mass_val = mass_mg
                        mass_txt = self._format_with_unit_and_scaling(mass_val, "mg")
                    else:
                        mass_val = mass_mg / 1000.0
                        mass_txt = self._format_with_unit_and_scaling(mass_val, "g")
                else:
                    mass_val = mass_mg
                    mass_txt = self._format_with_unit_and_scaling(mass_val, "mg")

            # Volume from mass + density
            vol_txt = ""
            if dens is not None and dens > 0 and mass_mg is not None:
                mass_g = mass_mg / 1000.0
                if mode == "g":
                    vol_val = mass_g / dens
                    vol_txt = self._format_with_unit_and_scaling(vol_val, "mL")
                else:
                    vol_val = (mass_g / dens) * 1000.0
                    vol_txt = self._format_with_unit_and_scaling(vol_val, "µL")

            # Write values (overwrite) and persist
            self._components_loading = True
            try:
                self._set_cell_text(r, COL_MMOL, mmol_txt)
                self.db.update_component_row(row_id, mmol=mmol_txt)

                if mass_txt:
                    self._set_cell_text(r, COL_MASS, mass_txt)
                    self.db.update_component_row(row_id, mass=mass_txt)

                if vol_txt:
                    self._set_cell_text(r, COL_VOLUME, vol_txt)
                    self.db.update_component_row(row_id, volume=vol_txt)
            finally:
                self._components_loading = False

        # 2b) For all reagent rows (excluding solvent row), fill missing numeric cells with '-'
        fields_map = {
            COL_MR: "mr",
            COL_DENSITY: "density",
            COL_VOLUME: "volume",
            COL_MASS: "mass",
            COL_MMOL: "mmol",
            COL_EQUIV: "equiv",
        }
        for r in range(0, solvent_row):
            row_id_item = self.components_table.item(r, COL_ID)
            if row_id_item is None:
                continue
            row_id = int(row_id_item.text())
            for col, field in fields_map.items():
                txt = (self._cell(r, col) or "").strip()
                if not txt:
                    self._components_loading = True
                    try:
                        self._set_cell_text(r, col, "-")
                        self.db.update_component_row(row_id, **{field: "-"})
                    finally:
                        self._components_loading = False

        # 3) Recompute row 0 volume (if possible) based on its current mass + density
        #    (but still do not touch solvent row)
        dens0 = extract_first_number((self._cell(0, COL_DENSITY) or "").strip())
        if dens0 is not None and dens0 > 0 and mass0_num is not None:
            unit0 = self._infer_mass_unit(mass0_text)
            mass0_g = (mass0_num / 1000.0) if unit0 == "mg" else mass0_num
            if mode == "g":
                vol0_val = mass0_g / dens0
                vol0_txt = self._format_with_unit_and_scaling(vol0_val, "mL")
            else:
                vol0_val = (mass0_g / dens0) * 1000.0
                vol0_txt = self._format_with_unit_and_scaling(vol0_val, "µL")

            self._components_loading = True
            try:
                self._set_cell_text(0, COL_VOLUME, vol0_txt)
                self.db.update_component_row(row0_id, volume=vol0_txt)
            finally:
                self._components_loading = False

        # Recompute mM (concentration) column after auto-calculation
        self._recalculate_concentration_column()

    def _on_component_changed(self, item: QTableWidgetItem):
        if self._components_loading or self.show_bin:
            return
        if item.column() == COL_ID:
            return

        row = item.row()
        col = item.column()
        row_id = int(self.components_table.item(row, COL_ID).text())

        item.setTextAlignment(Qt.AlignCenter)

        if col in (COL_MR, COL_DENSITY, COL_VOLUME, COL_MASS, COL_MMOL, COL_EQUIV):
            if item.text():
                t = normalize_decimal_text(item.text())
                if t != item.text():
                    self._components_loading = True
                    try:
                        item.setText(t)
                        item.setTextAlignment(Qt.AlignCenter)
                    finally:
                        self._components_loading = False

        self._apply_unit_if_needed(row, col)

        fields_map = {
            COL_COMPOUND: "compound",
            COL_MR: "mr",
            COL_DENSITY: "density",
            COL_VOLUME: "volume",
            COL_MASS: "mass",
            COL_MMOL: "mmol",
            COL_EQUIV: "equiv",
            COL_SAFETY: "safety",
        }
        field = fields_map.get(col)
        if not field:
            return

        self.db.update_component_row(
            row_id, **{field: self.components_table.item(row, col).text().strip()}
        )
        self.status_label.setText("Saved table row.")

        if col == COL_COMPOUND:
            compound_text = self.components_table.item(row, col).text().strip()
            if compound_text == "!":
                # Close any active cell editor to prevent it from re-committing
                # the "!" text after the dialog closes
                self.components_table.closePersistentEditor(
                    self.components_table.item(row, col)
                )
                self.components_table.setCurrentItem(None)

                # Manual entry mode - show popup for custom compound name
                custom_name, ok = QInputDialog.getText(
                    self, "Manual Compound Entry", "Enter compound name:"
                )
                if ok and custom_name.strip():
                    self._components_loading = True
                    try:
                        # Set manual_entry flag FIRST so any subsequent signal
                        # that re-enters this handler will see it and skip autofill
                        self.db.update_component_row(row_id, manual_entry=1)
                        self._set_cell_text(row, COL_COMPOUND, custom_name.strip())
                        self.db.update_component_row(row_id, compound=custom_name.strip())
                        # Autofill safety with "Assume toxicity"
                        self._set_cell_text(row, COL_SAFETY, "Assume toxicity")
                        self.db.update_component_row(row_id, safety="Assume toxicity")
                    finally:
                        self._components_loading = False

                    # Prompt for molecular mass
                    mw_val, mw_ok = QInputDialog.getText(
                        self, "Manual Compound Entry",
                        f"Insert molecular mass for '{custom_name.strip()}':"
                    )
                    if mw_ok and mw_val.strip():
                        mw_text = ensure_unit_suffix(
                            normalize_decimal_text(mw_val.strip()), UNITS["mr"]
                        )
                        self._components_loading = True
                        try:
                            self._set_cell_text(row, COL_MR, mw_text)
                            self.db.update_component_row(row_id, mr=mw_text)
                        finally:
                            self._components_loading = False

                    # Prompt for density with "No data available" option
                    density_dlg = QDialog(self)
                    density_dlg.setWindowTitle("Manual Compound Entry")
                    density_dlg.setModal(True)
                    d_layout = QVBoxLayout(density_dlg)
                    d_layout.addWidget(QLabel(
                        f"Insert density for '{custom_name.strip()}':"
                    ))
                    density_input = QLineEdit()
                    d_layout.addWidget(density_input)
                    d_btn_row = QHBoxLayout()
                    d_ok_btn = QPushButton("OK")
                    d_no_data_btn = QPushButton("No data available")
                    d_cancel_btn = QPushButton("Cancel")
                    d_btn_row.addWidget(d_ok_btn)
                    d_btn_row.addWidget(d_no_data_btn)
                    d_btn_row.addWidget(d_cancel_btn)
                    d_layout.addLayout(d_btn_row)
                    density_result = {"value": None}

                    def _density_ok():
                        density_result["value"] = density_input.text().strip()
                        density_dlg.accept()

                    def _density_no_data():
                        density_result["value"] = "No data available"
                        density_dlg.accept()

                    d_ok_btn.clicked.connect(_density_ok)
                    d_no_data_btn.clicked.connect(_density_no_data)
                    d_cancel_btn.clicked.connect(density_dlg.reject)
                    density_input.returnPressed.connect(_density_ok)

                    if density_dlg.exec() == QDialog.Accepted and density_result["value"]:
                        dens_text = density_result["value"]
                        if dens_text != "No data available":
                            dens_text = ensure_unit_suffix(
                                normalize_decimal_text(dens_text), UNITS["density"]
                            )
                        self._components_loading = True
                        try:
                            self._set_cell_text(row, COL_DENSITY, dens_text)
                            self.db.update_component_row(row_id, density=dens_text)
                        finally:
                            self._components_loading = False

                    self.status_label.setText("Manual compound entry added.")
                else:
                    # User cancelled - clear the cell
                    self._components_loading = True
                    try:
                        self._set_cell_text(row, COL_COMPOUND, "")
                        self.db.update_component_row(row_id, compound="")
                    finally:
                        self._components_loading = False
                # Don't auto-fill from reagents for manual entry
            else:
                self._autofill_from_reagent_bestmatch(row)
            return  # compound column fully handled; skip further processing

        # Update mM (concentration) column whenever numeric cells change
        self._recalculate_concentration_column()

        # If the first reagent row (row 0) numeric fields are edited,
        # automatically refresh the whole table based on that reference row.
        if row == 0 and col in (
            COL_MR,
            COL_DENSITY,
            COL_VOLUME,
            COL_MASS,
            COL_MMOL,
            COL_EQUIV,
        ):
            self._auto_calculate_table_general()

        # If equiv changes on a non-reference row, recalculate that row
        if row > 0 and col == COL_EQUIV:
            self._auto_calc_row_from_equiv(row)

        self._adjust_components_table_height()

        # Trigger yield calculation when relevant columns change
        if col in (COL_MASS, COL_MMOL, COL_EQUIV, COL_MR):
            self._calculate_yield()

    def _format_yield_product_mr(self):
        """Format product molecular mass field to append g/mol unit."""
        if not hasattr(self, 'yield_product_mr_edit'):
            return

        text = self.yield_product_mr_edit.text().strip()
        if not text:
            return

        # Extract the numeric value
        num = extract_first_number(text)
        if num is None or num <= 0:
            return

        # Check if g/mol is already present
        if "g/mol" in text.lower():
            # Normalize format
            formatted = f"{format_float(num)} g/mol"
        else:
            # Add g/mol unit
            formatted = f"{format_float(num)} g/mol"

        # Update field without triggering signals recursively
        if text != formatted:
            self.yield_product_mr_edit.blockSignals(True)
            self.yield_product_mr_edit.setText(formatted)
            self.yield_product_mr_edit.blockSignals(False)

    def _calculate_yield(self):
        """Calculate and display percentage yield based on limiting reagent and product data."""
        if not hasattr(self, 'yield_product_mr_edit'):
            return  # Yield calculator not initialized yet

        # Get product molecular mass and actual mass from input fields
        product_mr_text = self.yield_product_mr_edit.text().strip()
        actual_mass_text = self.yield_actual_mass_edit.text().strip()

        # Clear display if inputs are incomplete
        if not product_mr_text or not actual_mass_text:
            self.yield_percentage_display.clear()
            return

        # Extract numeric values
        product_mr = extract_first_number(product_mr_text)
        actual_mass = extract_first_number(actual_mass_text)

        if product_mr is None or product_mr <= 0:
            self.yield_percentage_display.setText("Invalid product Mr")
            return

        if actual_mass is None or actual_mass < 0:
            self.yield_percentage_display.setText("Invalid mass")
            return

        # Check if mass is in mg and convert to g
        actual_mass_lower = actual_mass_text.lower()
        if "mg" in actual_mass_lower and "g" not in actual_mass_lower.replace("mg", ""):
            # Mass is in mg, convert to g
            actual_mass = actual_mass / 1000.0
        # Otherwise assume it's in g (or has "g" unit)

        # Find the limiting reagent (row with equiv closest to 1.0)
        rows = self.components_table.rowCount()
        if rows == 0:
            self.yield_percentage_display.setText("No reagents in table")
            return

        limiting_row = None
        closest_to_one = float('inf')

        for r in range(rows):
            equiv_text = self._cell(r, COL_EQUIV).strip()
            if equiv_text:
                equiv = extract_first_number(equiv_text)
                if equiv is not None and equiv > 0:
                    distance = abs(equiv - 1.0)
                    if distance < closest_to_one:
                        closest_to_one = distance
                        limiting_row = r

        # If no equiv values found, use first row as limiting reagent
        if limiting_row is None:
            limiting_row = 0

        # Get mmol of limiting reagent
        mmol_text = self._cell(limiting_row, COL_MMOL).strip()
        if not mmol_text:
            self.yield_percentage_display.setText("No mmol for limiting reagent")
            return

        mmol = extract_first_number(mmol_text)
        if mmol is None or mmol <= 0:
            self.yield_percentage_display.setText("Invalid mmol")
            return

        # Calculate theoretical yield: (mmol / 1000) × product_mr
        theoretical_yield = (mmol / 1000.0) * product_mr

        if theoretical_yield <= 0:
            self.yield_percentage_display.setText("Theoretical yield = 0")
            return

        # Calculate percentage yield
        percentage_yield = (actual_mass / theoretical_yield) * 100.0

        # Display result
        self.yield_percentage_display.setText(f"{percentage_yield:.1f}%")

    def _parse_volume_to_liters(self, vol_text: str):
        """Parse a volume text (with mL/µL/L) into liters.
        Returns None if it cannot be interpreted as a positive number.
        """
        t = (vol_text or "").strip()
        if not t:
            return None
        num = extract_first_number(t)
        if num is None or num <= 0:
            return None
        lower = t.lower()
        if "µl" in lower or "ul" in lower:
            return num / 1_000_000.0
        if "ml" in lower:
            return num / 1000.0
        if "l" in lower:
            return num
        # Fallback: assume mL
        return num / 1000.0

    def _recalculate_concentration_column(self):
        """Recalculate the mM (concentration) column for all reagent rows.

        Assumes the last row is the solvent row whose volume defines the total volume
        of the solution. Uses mmol from each reagent row and solvent volume to compute
        mM = mmol / volume_L.
        """
        if not hasattr(self, "components_table"):
            return
        rows = self.components_table.rowCount()
        if rows <= 1:
            return

        solvent_row = rows - 1
        vol_text = (self._cell(solvent_row, COL_VOLUME) or "").strip()
        total_L = self._parse_volume_to_liters(vol_text) if vol_text else None

        self._components_loading = True
        try:
            for r in range(rows):
                row_id_item = self.components_table.item(r, COL_ID)
                row_id = int(row_id_item.text()) if row_id_item is not None else None

                if r == solvent_row:
                    # Solvent row: always display a dash in the mM column
                    conc_txt = "–"
                elif total_L is None or total_L <= 0:
                    conc_txt = ""
                else:
                    mmol = extract_first_number(self._cell(r, COL_MMOL))
                    if mmol is None or mmol <= 0:
                        conc_txt = ""
                    else:
                        mM_value = mmol / total_L  # mmol/L = mM
                        conc_txt = ensure_unit_suffix(format_float(mM_value), "mM")

                self._set_cell_text(r, COL_CONC, conc_txt)
                if row_id is not None:
                    try:
                        self.db.update_component_row(row_id, conc=conc_txt)
                    except Exception:
                        pass
        finally:
            self._components_loading = False

    # ---------- References ----------
    def _reload_refs(self):
        if self.current_experiment_id is None:
            return
        rows = self.db.list_refs(self.current_experiment_id)
        self.refs_table.blockSignals(True)
        try:
            self.refs_table.setRowCount(0)
            for r in rows:
                # Do not show the special Link/DOI helper row in the references table.
                # The Link/DOI field below the table persists its value as a reference row
                # of attachment_type "Link" so it can be saved per experiment, but users
                # don't want it to appear as a normal table entry.
                try:
                    _rid_tmp = int(r["id"])
                    _att_type = (
                        (self.db.get_ref_attachment_type(_rid_tmp) or "")
                        .strip()
                        .lower()
                    )
                    if _att_type == "link":
                        continue
                except Exception:
                    pass
                row = self.refs_table.rowCount()
                self.refs_table.insertRow(row)
                ref_id = int(r["id"])
                citation = r["citation"] or ""
                file_path = r["file_path"] or ""

                # Hidden ID
                self._set_ro(self.refs_table, row, 0, str(ref_id))
                self.refs_table.setColumnHidden(0, True)

                # Middle column: file label only; actions are handled by the bottom buttons
                w = QWidget()
                v = QVBoxLayout(w)
                v.setContentsMargins(6, 4, 6, 4)
                v.setSpacing(4)

                file_label = QLabel(
                    os.path.basename(file_path) if file_path else "No file attached"
                )
                file_label.setWordWrap(True)
                v.addWidget(file_label)

                self.refs_table.setCellWidget(row, 1, w)

                # Right column: type dropdown
                combo = QComboBox()
                options = ["Article", "Supplementary Material", "Other…"]
                combo.addItems(options)

                saved = (self.db.get_ref_attachment_type(ref_id) or "").strip()
                if saved and saved not in options:
                    combo.insertItem(0, saved)
                    combo.setCurrentIndex(0)
                elif saved in options:
                    combo.setCurrentText(saved)
                else:
                    combo.setCurrentText("Article")

                def on_type_change(_, combo=combo, ref_id=ref_id):
                    # Prevent double-trigger when we programmatically change the combo text
                    if combo.property("_handling_other"):
                        return
                    txt = combo.currentText()
                    if txt == "Other…":
                        combo.setProperty("_handling_other", True)
                        try:
                            custom, ok = QInputDialog.getText(
                                self, "Custom Type", "Enter attachment type:"
                            )
                            if ok and (custom or "").strip():
                                custom = custom.strip()
                                if combo.findText(custom) < 0:
                                    combo.insertItem(0, custom)
                                combo.blockSignals(True)
                                combo.setCurrentText(custom)
                                combo.blockSignals(False)
                                self.db.set_ref_attachment_type(ref_id, custom)
                            else:
                                combo.blockSignals(True)
                                combo.setCurrentText("Article")
                                combo.blockSignals(False)
                                self.db.set_ref_attachment_type(ref_id, "Article")
                        finally:
                            combo.setProperty("_handling_other", False)
                    else:
                        self.db.set_ref_attachment_type(ref_id, txt)

                combo.currentIndexChanged.connect(on_type_change)
                self.refs_table.setCellWidget(row, 2, combo)

            # Keep the Link/DOI line edit in sync with the hidden 'Link' reference row
            if hasattr(self, "refs_link_edit"):
                link_text = ""
                link_row = self._find_link_ref_for_current_experiment()
                if link_row is not None:
                    _, r_link = link_row
                    try:
                        link_text = r_link["citation"] or ""
                    except Exception:
                        link_text = ""
                self.refs_link_edit.blockSignals(True)
                self.refs_link_edit.setText(link_text)
                self.refs_link_edit.blockSignals(False)
        finally:
            self.refs_table.blockSignals(False)

    def _selected_ref_id(self):
        sel = self.refs_table.selectionModel().selectedRows()
        if not sel:
            return None, None
        row = sel[0].row()
        ref_id = int(self.refs_table.item(row, 0).text())
        return ref_id, row

    def _ref_record_by_id(self, ref_id: int):
        """Return the reference record dict/row for the given ref_id in the current experiment."""
        if self.current_experiment_id is None:
            return None
        try:
            for r in self.db.list_refs(self.current_experiment_id):
                if int(r["id"]) == int(ref_id):
                    return r
        except Exception:
            return None
        return None

    def _find_link_ref_for_current_experiment(self):
        """Return (ref_id, row) for the first reference of type 'Link' in the current experiment, or None."""
        if self.current_experiment_id is None:
            return None
        try:
            rows = self.db.list_refs(self.current_experiment_id)
        except Exception:
            return None
        for r in rows:
            try:
                rid = int(r["id"])
            except Exception:
                continue
            att_type = (self.db.get_ref_attachment_type(rid) or "").strip().lower()
            if att_type == "link":
                return rid, r
        return None

    def _save_refs_link(self):
        """Persist the Link/DOI field as a hidden 'Link' reference row.

        We keep a single refs row per experiment whose attachment type is
        'Link'. This row is hidden from the references table but allows the
        Link/DOI field to survive closing and reopening the journal.
        """
        if self.current_experiment_id is None or not hasattr(self, "refs_link_edit"):
            return

        raw = (self.refs_link_edit.text() or "").strip()

        # Locate any existing Link-type reference row for this experiment
        link_row = self._find_link_ref_for_current_experiment()

        if raw:
            try:
                if link_row is None:
                    # Create a new reference row just for this link
                    ref_id = self.db.add_ref(self.current_experiment_id, raw)
                    self.db.set_ref_attachment_type(ref_id, "Link")
                else:
                    ref_id, _ = link_row
                    self.db.update_ref_citation(ref_id, raw)
                    self.db.set_ref_attachment_type(ref_id, "Link")
                self.status_label.setText("Link/DOI saved for this experiment.")
            except Exception as e:
                QMessageBox.warning(
                    self,
                    "Save failed",
                    f"Could not save Link/DOI for this experiment:\n{e}",
                )
                return
        else:
            # Empty field: remove any existing Link-type reference row
            if link_row is not None:
                try:
                    ref_id, _ = link_row
                    self.db.delete_ref(int(ref_id))
                except Exception:
                    pass
            self.status_label.setText("Link/DOI field cleared.")

        # Refresh the table (the Link row remains hidden there) and keep
        # everything in sync with the database.
        self._reload_refs()

    def _open_refs_link(self):
        if not hasattr(self, "refs_link_edit"):
            return
        raw = (self.refs_link_edit.text() or "").strip()
        if not raw:
            QMessageBox.information(self, "No link", "Enter a link or DOI first.")
            return
        url = raw
        if not re.match(r"^[a-zA-Z]+://", url):
            # Treat bare DOI like 10.xxxx/... specially
            if raw.startswith("10."):
                url = f"https://doi.org/{raw}"
            else:
                url = "https://" + raw
        try:
            webbrowser.open(url)
        except Exception as e:
            QMessageBox.warning(self, "Open failed", f"Could not open link:\n{e}")

    
    def _on_refs_cell_double_clicked(self, row: int, column: int):
        """Open a reference attachment when its table cell is double-clicked."""
        if not hasattr(self, "refs_table") or self.refs_table is None:
            return
        item = self.refs_table.item(row, 0)  # hidden ID column with the reference ID
        if item is None:
            return
        try:
            ref_id = int(item.text())
        except Exception:
            return
        self._open_ref_file_for_id(ref_id)

    def _open_ref_file_for_id(self, ref_id: int):
        rec = self._ref_record_by_id(ref_id)
        if not rec:
            QMessageBox.warning(self, "Not found", "Could not find that reference.")
            return
        fp = (rec["file_path"] or "").strip()
        if not fp:
            QMessageBox.information(
                self, "No attachment", "That reference has no attached file."
            )
            return
        abs_path = (
            (Path(self.paths.app_dir) / fp) if not os.path.isabs(fp) else Path(fp)
        )
        if abs_path.exists():
            os.startfile(str(abs_path))
        else:
            QMessageBox.warning(self, "Missing file", f"File not found:\n{abs_path}")

    def _download_ref_file_for_id(self, ref_id: int):
        rec = self._ref_record_by_id(ref_id)
        if not rec:
            QMessageBox.warning(self, "Not found", "Could not find that reference.")
            return
        fp = (rec["file_path"] or "").strip()
        if not fp:
            QMessageBox.information(
                self, "No attachment", "That reference has no attached file."
            )
            return
        src = (Path(self.paths.app_dir) / fp) if not os.path.isabs(fp) else Path(fp)
        if not src.exists():
            QMessageBox.warning(self, "Missing file", f"File not found:\n{src}")
            return
        dst = desktop_dir() / src.name
        if dst.exists():
            base = dst.stem
            ext = dst.suffix
            i = 1
            while True:
                cand = desktop_dir() / f"{base}_{i}{ext}"
                if not cand.exists():
                    dst = cand
                    break
                i += 1
        try:
            shutil.copy2(src, dst)
            QMessageBox.information(self, "Downloaded", f"Saved to Desktop:\n{dst}")
        except Exception as e:
            QMessageBox.warning(
                self, "Download failed", f"Could not download file:\n{e}"
            )

    def _delete_ref_file_for_id(self, ref_id: int):
        rec = self._ref_record_by_id(ref_id)
        if not rec:
            QMessageBox.warning(self, "Not found", "Could not find that reference.")
            return
        fp = (rec["file_path"] or "").strip()
        attachment_type = (
            (self.db.get_ref_attachment_type(ref_id) or "").strip().lower()
        )
        if attachment_type != "link" and fp:
            abs_path = (
                (Path(self.paths.app_dir) / fp) if not os.path.isabs(fp) else Path(fp)
            )
            if abs_path.exists():
                try:
                    abs_path.unlink()
                except Exception:
                    pass
        try:
            self.db.update_ref_file_path(int(ref_id), "")
        except Exception:
            pass
        self._reload_refs()

    def _attach_ref_file_for_id(self, ref_id: int):
        if self.current_experiment_id is None:
            return
        path, _ = QFileDialog.getOpenFileName(
            self, "Attach file to reference", "", "All Files (*.*)"
        )
        if not path:
            return
        src = Path(path)
        dst_dir = self._ref_files_dir_for_experiment()
        dst_name = (
            f"ref_{self.current_experiment_id}_{now_stamp()}_{safe_filename(src.name)}"
        )
        dst = dst_dir / dst_name
        try:
            shutil.copy2(src, dst)
        except Exception as e:
            QMessageBox.warning(
                self, "Copy failed", f"Could not copy file into journal:\n{e}"
            )
            return
        # delete original after successful copy
        self._delete_original_file_after_import(src)

        rel = str(dst.relative_to(self.paths.app_dir))
        try:
            self.db.update_ref_file_path(int(ref_id), rel)
        except Exception:
            pass
        self._reload_refs()

    def _add_ref(self):
        if self.current_experiment_id is None or self.show_bin:
            return
        dlg = AddTextDialog(
            "Add citation", "Citation text:", "e.g., J. Org. Chem. 2020, 85, 1234–1245"
        )
        if dlg.exec() != QDialog.Accepted:
            return
        self.db.add_ref(self.current_experiment_id, dlg.value)
        self._reload_refs()
        self.status_label.setText("Added citation.")

    def _ref_files_dir_for_experiment(self) -> Path:
        proj = f"project_{self.current_project_id}"
        exp = f"exp_{self.current_experiment_id}"
        d = self.paths.data_dir / proj / REFS_FILES_DIRNAME / exp
        d.mkdir(parents=True, exist_ok=True)
        return d

    def _copy_into_ref_folder(self, src_path: str, prefix: str) -> str:
        src = Path(src_path)
        dst_dir = self._ref_files_dir_for_experiment()
        dst_name = f"{prefix}_{now_stamp()}_{safe_filename(src.name)}"
        dst = dst_dir / dst_name
        shutil.copy2(src, dst)
        # Delete original file after importing into the journal
        self._delete_original_file_after_import(src)
        return str(dst.relative_to(self.paths.app_dir))

    def _refs_files_dropped(self, paths: list[str]):
        """Handle files dropped onto the references table.

        If a reference row is selected, the files are attached to that reference.
        If no row is selected, attachment-only references are created.
        """
        self._refs_import_files_from_paths(paths)

    def _refs_import_files_from_paths(self, paths: list[str]):
        if self.current_experiment_id is None or self.show_bin:
            return
        if not paths:
            return

        # Normalise and filter paths
        from pathlib import Path as _Path
        file_paths = []
        for p in paths:
            try:
                sp = _Path(p)
            except Exception:
                continue
            if sp.exists() and sp.is_file():
                file_paths.append(sp)
        if not file_paths:
            return

        ref_id, _ = self._selected_ref_id()
        # Attach to existing reference if selected
        if ref_id is not None:
            attached = 0
            for src in file_paths:
                if self._attach_ref_file_for_id_from_path(int(ref_id), src):
                    attached += 1
            if attached:
                self.status_label.setText(
                    f"Attached {attached} file(s) to selected reference via drag-and-drop."
                )
        else:
            # Otherwise create attachment-only references
            created = 0
            for src in file_paths:
                if self._add_ref_attachment_only_from_path(src):
                    created += 1
            if created:
                self.status_label.setText(
                    f"Added {created} attachment-only reference(s) via drag-and-drop."
                )

        self._reload_refs()

    def _add_ref_attachment_only_from_path(self, src: Path) -> bool:
        """Create an attachment-only reference using a concrete file path."""
        if self.current_experiment_id is None or self.show_bin:
            return False
        try:
            rel = self._copy_into_ref_folder(str(src), "ref_attach")
            self.db.add_ref_attachment_only(self.current_experiment_id, rel)
            return True
        except Exception:
            return False

    def _attach_ref_file_for_id_from_path(self, ref_id: int, src: Path) -> bool:
        """Attach a file to an existing reference using a concrete file path."""
        if self.current_experiment_id is None:
            return False
        dst_dir = self._ref_files_dir_for_experiment()
        dst_name = (
            f"ref_{self.current_experiment_id}_{now_stamp()}_{safe_filename(src.name)}"
        )
        dst = dst_dir / dst_name
        try:
            shutil.copy2(src, dst)
        except Exception as e:
            try:
                QMessageBox.warning(
                    self, "Copy failed", f"Could not copy file into journal:\n{e}"
                )
            except Exception:
                pass
            return False

        # Delete original after importing into the journal
        self._delete_original_file_after_import(src)

        rel = str(dst.relative_to(self.paths.app_dir))
        try:
            self.db.update_ref_file_path(int(ref_id), rel)
        except Exception:
            return False
        return True

    def _add_or_attach_ref_attachment(self):
        """Bottom 'Add Attachment' button:
        - If a reference row is selected, attach a file to that reference.
        - If no row is selected, create a new attachment-only reference.
        """
        if self.current_experiment_id is None or self.show_bin:
            return
        ref_id, _ = self._selected_ref_id()
        if ref_id is not None:
            self._attach_ref_file_for_id(int(ref_id))
        else:
            self._add_ref_attachment_only()

    def _delete_selected_ref_attachment(self):
        """Bottom 'Remove Selected' button: remove the attached file from the selected reference."""
        if self.current_experiment_id is None or self.show_bin:
            return
        ref_id, _ = self._selected_ref_id()
        if ref_id is None:
            QMessageBox.information(
                self, "No selection", "Select a reference row first."
            )
            return
        # Confirm with the user
        if (
            QMessageBox.question(
                self,
                "Remove attachment",
                "Remove the attached file from this reference?",
            )
            != QMessageBox.Yes
        ):
            return
        self._delete_ref_file_for_id(int(ref_id))

    def _add_ref_attachment_only(self):
        if self.current_experiment_id is None or self.show_bin:
            return
        path, _ = QFileDialog.getOpenFileName(
            self,
            "Add attachment only",
            "",
            "Documents (*.pdf *.docx *.doc);;All Files (*.*)",
        )
        if not path:
            return
        rel = self._copy_into_ref_folder(path, "ref_attach")
        self.db.add_ref_attachment_only(self.current_experiment_id, rel)
        self._reload_refs()
        self.status_label.setText("Added attachment-only reference.")

    def _add_ref_link(self):
        """Create a reference row that stores a hyperlink (URL or local path)."""
        if self.current_experiment_id is None or self.show_bin:
            return
        text, ok = QInputDialog.getText(
            self, "Add link", "Enter URL or local file path:"
        )
        if not ok:
            return
        link = (text or "").strip()
        if not link:
            return
        try:
            ref_id = self.db.add_ref_attachment_only(self.current_experiment_id, link)
            self.db.set_ref_attachment_type(ref_id, "Link")
        except Exception:
            return
        self._reload_refs()
        self.status_label.setText("Added link reference.")

    def _attach_ref_file(self):
        if self.current_experiment_id is None or self.show_bin:
            return
        ref_id, _ = self._selected_ref_id()
        if ref_id is None:
            QMessageBox.information(
                self, "No selection", "Select a reference row first."
            )
            return
        path, _ = QFileDialog.getOpenFileName(
            self,
            "Attach reference file",
            "",
            "Documents (*.pdf *.docx *.doc);;All Files (*.*)",
        )
        if not path:
            return
        rel = self._copy_into_ref_folder(path, f"ref_{ref_id}")
        self.db.update_ref(ref_id, file_path=rel)
        self._reload_refs()
        self.status_label.setText("Attached file copied into journal (portable).")

    def _open_ref_file(self):
        ref_id, _row = self._selected_ref_id()
        if ref_id is None:
            QMessageBox.information(
                self, "No selection", "Select a reference row first."
            )
            return
        self._open_ref_file_for_id(int(ref_id))

    def _delete_ref(self):
        if self.show_bin:
            return
        ref_id, _row = self._selected_ref_id()
        if ref_id is None:
            QMessageBox.information(self, "No selection", "Select a reference first.")
            return
        if (
            QMessageBox.question(
                self, "Remove reference", "Remove selected reference row?"
            )
            != QMessageBox.Yes
        ):
            return

        # Try to remove the attached file (if any) based on the database record
        rec = self._ref_record_by_id(ref_id)
        if rec:
            try:
                fp = (rec["file_path"] or "").strip()
            except Exception:
                fp = ""
            attachment_type = (
                (self.db.get_ref_attachment_type(ref_id) or "").strip().lower()
            )
            if attachment_type != "link" and fp:
                abs_path = (
                    (Path(self.paths.app_dir) / fp)
                    if not os.path.isabs(fp)
                    else Path(fp)
                )
                if abs_path.exists():
                    try:
                        abs_path.unlink()
                    except Exception:
                        pass

        self.db.delete_ref(ref_id)
        self._reload_refs()
        self.status_label.setText("Removed reference.")

    # ---------- Raw data ----------
    def _raw_dir_for_experiment_category(self, category: str) -> Path:
        proj = f"project_{self.current_project_id}"
        exp = f"exp_{self.current_experiment_id}"
        folder = safe_filename(category).replace("__", "_")
        d = self.paths.data_dir / proj / RAW_FILES_DIRNAME / exp / folder
        d.mkdir(parents=True, exist_ok=True)
        return d

    def _reload_raw_all_categories(self):
        if self.current_experiment_id is None:
            for _, lst in getattr(self, "raw_lists", {}).items():
                lst.clear()
            return
        for cat in RAW_CATEGORIES:
            self._reload_raw_category(cat)
        self._apply_raw_section_visibility()

    def _reload_raw_category(self, category: str):
        table = getattr(self, "raw_tables", {}).get(category)
        if table is None:
            # fallback to old list widgets if any
            lst = getattr(self, "raw_lists", {}).get(category)
            if not lst:
                return
            lst.clear()
            rows = self.db.list_raw_files(self.current_experiment_id, category)
            for r in rows:
                item = QListWidgetItem(shorten_label(r["label"]))
                item.setData(
                    Qt.UserRole,
                    (
                        int(r["id"]),
                        r["file_path"],
                        r["label"],
                        (r["file_kind"] if "file_kind" in r.keys() else ""),
                    ),
                )
                lst.addItem(item)
            return

        table.blockSignals(True)
        table.setRowCount(0)
        rows = self.db.list_raw_files(self.current_experiment_id, category)
        for r in rows:
            row = table.rowCount()
            table.insertRow(row)

            full_label = r["label"]
            it_file = QTableWidgetItem(shorten_label(full_label))
            raw_id = int(r["id"])
            it_file.setData(Qt.UserRole, raw_id)
            it_file.setData(Qt.UserRole + 1, r["file_path"])
            it_file.setData(Qt.UserRole + 2, full_label)
            it_file.setFlags(it_file.flags() & ~Qt.ItemIsEditable)
            table.setItem(row, 0, it_file)

            saved_kind = (r["file_kind"] if "file_kind" in r.keys() else "") or ""

            # For NMR Data category, use a dropdown instead of plain text
            if category == "NMR Data":
                combo = QComboBox()
                options = ["Raw NMR Data", "Processed NMR Data", "Other"]
                combo.addItems(options)
                
                # Set the saved value or default
                if saved_kind and saved_kind not in options:
                    # Custom value from "Other" - insert it
                    combo.insertItem(0, saved_kind)
                    combo.setCurrentIndex(0)
                elif saved_kind in options:
                    combo.setCurrentText(saved_kind)
                else:
                    combo.setCurrentText("Raw NMR Data")
                
                def on_nmr_kind_change(_, combo=combo, raw_id=raw_id):
                    if combo.property("_handling_other"):
                        return
                    txt = combo.currentText()
                    if txt == "Other":
                        combo.setProperty("_handling_other", True)
                        try:
                            custom, ok = QInputDialog.getText(
                                self, "Other description", "Enter description:"
                            )
                            if ok and (custom or "").strip():
                                custom = custom.strip()
                                if combo.findText(custom) < 0:
                                    combo.insertItem(0, custom)
                                combo.blockSignals(True)
                                combo.setCurrentText(custom)
                                combo.blockSignals(False)
                                self.db.update_raw_file_kind(raw_id, custom)
                            else:
                                combo.blockSignals(True)
                                combo.setCurrentText("Raw NMR Data")
                                combo.blockSignals(False)
                                self.db.update_raw_file_kind(raw_id, "Raw NMR Data")
                        finally:
                            combo.setProperty("_handling_other", False)
                    else:
                        self.db.update_raw_file_kind(raw_id, txt)
                
                combo.currentIndexChanged.connect(on_nmr_kind_change)
                table.setCellWidget(row, 1, combo)
            else:
                it_desc = QTableWidgetItem(saved_kind)
                table.setItem(row, 1, it_desc)

        table.blockSignals(False)

    def _raw_selected_item(self, category: str):
        lst = self.raw_lists.get(category)
        if not lst:
            return None
        it = lst.currentItem()
        if not it:
            return None
        raw_id, rel_path, label = it.data(Qt.UserRole)
        return raw_id, rel_path, label

    def _raw_hidden_sections(self):
        if self.current_experiment_id is None:
            return set()
        try:
            return set(self.db.get_hidden_raw_sections(self.current_experiment_id))
        except Exception:
            return set()

    def _apply_raw_section_visibility(self):
        hidden = self._raw_hidden_sections()
        for cat, box in getattr(self, "raw_boxes", {}).items():
            if box:
                box.setVisible(cat not in hidden)

    def _raw_hide_section(self, category: str):
        if self.current_experiment_id is None:
            return
        self.db.hide_raw_section(self.current_experiment_id, category)
        self._apply_raw_section_visibility()

    def _raw_show_all_sections(self):
        if self.current_experiment_id is None:
            return
        self.db.show_all_raw_sections(self.current_experiment_id)
        self._apply_raw_section_visibility()

    def _raw_show_link_compound_panel(self):
        """Show the Link to Compound panel and hide the raw data sections."""
        if not hasattr(self, "raw_link_panel"):
            return
        self.raw_scroll.hide()
        self.raw_show_all_sections_btn.hide()
        self.raw_link_compound_btn.hide()
        self._raw_link_refresh_compound_list()
        self.raw_link_panel.show()
        self.raw_link_search.setFocus()

    def _raw_hide_link_compound_panel(self):
        """Hide the Link to Compound panel and restore section visibility based on linked state."""
        if not hasattr(self, "raw_link_panel"):
            return
        self.raw_link_panel.hide()
        self.raw_link_search.clear()
        # Let _raw_update_linked_compound_display determine section visibility
        self._raw_update_linked_compound_display()

    def _raw_link_refresh_compound_list(self):
        """Refresh the compound list in the Link to Compound panel."""
        if not hasattr(self, "raw_link_compound_list"):
            return
        self.raw_link_compound_list.clear()
        search = self.raw_link_search.text() if hasattr(self, "raw_link_search") else ""
        rows = self.db.list_compounds(search)
        for r in rows:
            label = f"{r['name']}"
            if (r["formula"] or "").strip():
                label += f"   [{r['formula']}]"
            it = QListWidgetItem(label)
            it.setData(Qt.UserRole, int(r["id"]))
            self.raw_link_compound_list.addItem(it)

    def _raw_link_to_compound(self):
        """Link the current experiment to a compound for quick navigation."""
        if self.current_experiment_id is None:
            QMessageBox.warning(self, "No Experiment", "No experiment is currently selected.")
            return

        item = self.raw_link_compound_list.currentItem()
        if not item:
            QMessageBox.warning(self, "No Selection", "Please select a compound to link to.")
            return

        compound_id = int(item.data(Qt.UserRole))

        # Save the link in the database
        self.db.update_experiment(self.current_experiment_id, linked_compound_id=compound_id)

        # Hide the panel (this will also update display and section visibility)
        self._raw_hide_link_compound_panel()

    def _raw_unlink_compound(self):
        """Remove the link between this experiment and its compound."""
        if self.current_experiment_id is None:
            return

        self.db.update_experiment(self.current_experiment_id, linked_compound_id=None)
        self._raw_update_linked_compound_display()

    def _raw_update_linked_compound_display(self):
        """Update the linked compound label and section visibility based on linked compound."""
        if not hasattr(self, "raw_linked_compound_label"):
            return

        def show_sections():
            """Show raw data sections and related buttons."""
            if hasattr(self, "raw_scroll"):
                self.raw_scroll.show()
            if hasattr(self, "raw_show_all_sections_btn"):
                self.raw_show_all_sections_btn.show()
            if hasattr(self, "raw_link_compound_btn"):
                self.raw_link_compound_btn.show()

        def hide_sections():
            """Hide raw data sections and related buttons when compound is linked."""
            if hasattr(self, "raw_scroll"):
                self.raw_scroll.hide()
            if hasattr(self, "raw_show_all_sections_btn"):
                self.raw_show_all_sections_btn.hide()
            if hasattr(self, "raw_link_compound_btn"):
                self.raw_link_compound_btn.hide()

        if self.current_experiment_id is None:
            self.raw_linked_compound_label.setText("None")
            self.raw_linked_compound_label.setStyleSheet("color: gray;")
            self.raw_unlink_btn.hide()
            show_sections()
            return

        exp = self.db.get_experiment(self.current_experiment_id)
        if not exp:
            self.raw_linked_compound_label.setText("None")
            self.raw_linked_compound_label.setStyleSheet("color: gray;")
            self.raw_unlink_btn.hide()
            show_sections()
            return

        # Get compound_id from sqlite3.Row
        try:
            compound_id = exp["linked_compound_id"]
        except (KeyError, TypeError):
            compound_id = None

        if not compound_id:
            self.raw_linked_compound_label.setText("None")
            self.raw_linked_compound_label.setStyleSheet("color: gray;")
            self.raw_unlink_btn.hide()
            show_sections()
            return

        # Get compound info
        compound = self.db.get_compound(compound_id)
        if not compound:
            self.raw_linked_compound_label.setText("None (compound deleted)")
            self.raw_linked_compound_label.setStyleSheet("color: gray;")
            self.raw_unlink_btn.hide()
            show_sections()
            return

        # Access compound data (sqlite3.Row allows dict-like access)
        try:
            name = compound["name"]
            formula = compound["formula"] or ""
        except (KeyError, TypeError):
            name = "Unknown"
            formula = ""

        label = name
        if formula and formula.strip():
            label += f"  [{formula}]"

        self.raw_linked_compound_label.setText(label)
        self.raw_linked_compound_label.setStyleSheet(
            "color: blue; text-decoration: underline;"
        )
        self.raw_unlink_btn.show()
        # Hide sections when a compound is linked - data lives with the compound
        hide_sections()

    def _raw_navigate_to_linked_compound(self):
        """Navigate to the linked compound in the Compounds tab."""
        if self.current_experiment_id is None:
            return

        exp = self.db.get_experiment(self.current_experiment_id)
        if not exp:
            return

        # Get compound_id from sqlite3.Row
        try:
            compound_id = exp["linked_compound_id"]
        except (KeyError, TypeError):
            compound_id = None

        if not compound_id:
            return

        # Switch to Compounds tab
        if hasattr(self, "left_tabs"):
            self._select_left_tab(self.left_compounds_tab)
        if hasattr(self, "right_stack"):
            self.right_stack.setCurrentIndex(3)

        # Select the compound in the list
        for i in range(self.compound_list.count()):
            item = self.compound_list.item(i)
            if item and int(item.data(Qt.UserRole)) == compound_id:
                self.compound_list.setCurrentRow(i)
                break

    def _exp_show_all_sections(self):
        """Show all hidden sections in the Experimental tab (e.g., NMR Spectrum, TLC)."""
        if self.current_experiment_id is None:
            return
        # Show NMR spectrum and TLC sections if it's a chemistry experiment
        is_chem = getattr(self, "current_experiment_kind", "chemistry") == "chemistry"
        if is_chem:
            self._show_nmr_spectrum_section()
            self.status_label.setText("All sections restored.")

    def _raw_on_selected_changed(self, category: str):
        lst = getattr(self, "raw_lists", {}).get(category)
        edit = getattr(self, "raw_kind_edits", {}).get(category)
        if not lst or not edit:
            return
        it = lst.currentItem()
        if not it:
            edit.blockSignals(True)
            edit.setPlainText("")
            edit.blockSignals(False)
            return
        raw_id, rel, label, file_kind = it.data(Qt.UserRole)
        edit.blockSignals(True)
        edit.setPlainText(file_kind or "")
        edit.blockSignals(False)

    def _raw_kind_text_changed(self, category: str):
        if self.current_experiment_id is None:
            return
        lst = getattr(self, "raw_lists", {}).get(category)
        edit = getattr(self, "raw_kind_edits", {}).get(category)
        if not lst or not edit:
            return
        it = lst.currentItem()
        if not it:
            return
        raw_id, rel, label, _old_kind = it.data(Qt.UserRole)
        new_kind = edit.toPlainText()
        try:
            self.db.update_raw_file_kind(int(raw_id), new_kind)
        except Exception:
            return
        it.setData(Qt.UserRole, (int(raw_id), rel, label, new_kind))

    def _raw_selected_file(self, category: str):
        table = getattr(self, "raw_tables", {}).get(category)
        if table is None:
            return None
        row = table.currentRow()
        if row < 0:
            return None
        item = table.item(row, 0)
        if not item:
            return None
        raw_id = item.data(Qt.UserRole)
        rel = item.data(Qt.UserRole + 1)
        label = item.data(Qt.UserRole + 2)
        if raw_id is None or rel is None:
            return None
        return int(raw_id), rel, label

    def _raw_table_cell_changed(self, category: str, row: int, column: int):
        if column != 1:
            return
        table = getattr(self, "raw_tables", {}).get(category)
        if table is None:
            return
        item_file = table.item(row, 0)
        item_desc = table.item(row, 1)
        if not item_file or not item_desc:
            return
        raw_id = item_file.data(Qt.UserRole)
        if raw_id is None:
            return
        new_kind = item_desc.text()
        try:
            self.db.update_raw_file_kind(int(raw_id), new_kind)
        except Exception:
            pass


    def _raw_import_files_from_paths(self, category: str, paths):
        """
        Core helper to import one or more files into the raw-data area for an experiment.

        Used both by the file dialog-based "Add File" button and by drag-and-drop.
        """
        if self.current_experiment_id is None:
            QMessageBox.information(
                self, "No experiment", "Select an experiment first."
            )
            return

        if not paths:
            return

        dst_dir = self._raw_dir_for_experiment_category(category)
        dst_dir.mkdir(parents=True, exist_ok=True)

        added = 0
        for path in paths:
            src = Path(path)
            # Ignore non-existent or non-file paths (e.g. folders)
            if not src.exists() or not src.is_file():
                continue
            dst_name = (
                f"{now_stamp_ms()}_{uuid.uuid4().hex[:6]}_{safe_filename(src.name)}"
            )
            dst = dst_dir / dst_name
            try:
                shutil.copy2(src, dst)
                self._delete_original_file_after_import(src)
                rel = str(dst.relative_to(self.paths.app_dir))
                self.db.add_raw_file(
                    self.current_experiment_id,
                    category=category,
                    label=src.name,
                    file_path=rel,
                )
                added += 1
            except Exception as e:
                QMessageBox.warning(
                    self, "Add file failed", f"Could not add file:\n{src.name}\n\n{e}"
                )

        if added:
            self._reload_raw_category(category)
            self.status_label.setText(f"Added {added} file(s) to {category}.")

    def _raw_add_file(self, category: str):
        if self.current_experiment_id is None:
            QMessageBox.information(
                self, "No experiment", "Select an experiment first."
            )
            return

        paths, _ = QFileDialog.getOpenFileNames(
            self, f"Add file to {category}", "", "All Files (*.*)"
        )
        if not paths:
            return

        self._raw_import_files_from_paths(category, paths)

    def _raw_open_selected(self, category: str):
        if self.current_experiment_id is None:
            return
        sel = self._raw_selected_file(category)
        if not sel:
            QMessageBox.information(self, "No selection", "Select a file first.")
            return
        _raw_id, rel, _label = sel
        abs_path = self.paths.app_dir / rel
        if abs_path.exists():
            os.startfile(str(abs_path))
        else:
            QMessageBox.warning(self, "Missing file", f"File not found:\n{abs_path}")

    def _raw_download_selected(self, category: str):
        if self.current_experiment_id is None:
            return
        sel = self._raw_selected_file(category)
        if not sel:
            QMessageBox.information(self, "No selection", "Select a file first.")
            return
        _raw_id, rel, label = sel
        abs_path = self.paths.app_dir / rel
        if not abs_path.exists():
            QMessageBox.warning(self, "Missing file", f"File not found:\n{abs_path}")
            return
        dst = desktop_dir() / Path(label).name
        if dst.exists():
            dst = (
                desktop_dir() / f"{Path(label).stem}_{now_stamp()}{Path(label).suffix}"
            )
        try:
            shutil.copy2(abs_path, dst)
            self.status_label.setText(f"Downloaded to Desktop: {dst.name}")
        except Exception as e:
            QMessageBox.warning(self, "Download failed", f"Could not copy file:\n{e}")

    def _raw_remove_selected(self, category: str):
        if self.current_experiment_id is None:
            return
        sel = self._raw_selected_file(category)
        if not sel:
            QMessageBox.information(self, "No selection", "Select a file first.")
            return
        raw_id, rel, _label = sel
        if (
            QMessageBox.question(
                self, "Remove file", "Remove selected file from this experiment?"
            )
            != QMessageBox.Yes
        ):
            return
        abs_path = self.paths.app_dir / rel
        if abs_path.exists():
            try:
                abs_path.unlink()
            except Exception:
                pass
        self.db.delete_raw_file(int(raw_id))
        self._reload_raw_category(category)

    def _set_reagent_editor_enabled(self, enabled: bool):
        for w in [
            self.reagent_name,
            self.reagent_aliases,
            self.reagent_mw,
            self.reagent_density,
            self.reagent_cas,
            self.reagent_toxicity,
            self.msds_attach_btn,
            self.msds_open_btn,
            self.msds_remove_btn,
        ]:
            w.setEnabled(enabled)
        if hasattr(self, "reagent_copy_name_btn"):
            self.reagent_copy_name_btn.setEnabled(enabled)
        if hasattr(self, "reagent_copy_cas_btn"):
            self.reagent_copy_cas_btn.setEnabled(enabled)

    def _reagent_units_mw(self):
        if self._reagent_save_guard:
            return
        txt = normalize_decimal_text(self.reagent_mw.text().strip())
        new_txt = ensure_unit_suffix(txt, UNITS["mr"]) if txt else ""
        if new_txt != self.reagent_mw.text().strip():
            self._reagent_save_guard = True
            try:
                self.reagent_mw.setText(new_txt)
            finally:
                self._reagent_save_guard = False

    def _reagent_units_density(self):
        if self._reagent_save_guard:
            return
        txt = normalize_decimal_text(self.reagent_density.text().strip())
        new_txt = ensure_unit_suffix(txt, UNITS["density"]) if txt else ""
        if new_txt != self.reagent_density.text().strip():
            self._reagent_save_guard = True
            try:
                self.reagent_density.setText(new_txt)
            finally:
                self._reagent_save_guard = False

    def _reagent_normalize_cas(self):
        if self._reagent_save_guard:
            return
        cas = normalize_cas(self.reagent_cas.text())
        if cas and cas != self.reagent_cas.text().strip():
            self._reagent_save_guard = True
            try:
                self.reagent_cas.setText(cas)
            finally:
                self._reagent_save_guard = False

    def _load_reagents(self):
        self.reagent_list.blockSignals(True)
        self.reagent_list.clear()
        rows = self.db.list_reagents(
            self.reagent_search.text() if hasattr(self, "reagent_search") else ""
        )
        self._reagent_names_cache = [r["name"] for r in rows]
        for r in rows:
            it = QListWidgetItem(r["name"])
            it.setData(Qt.UserRole, int(r["id"]))
            self.reagent_list.addItem(it)
        self.reagent_list.blockSignals(False)

        if self.reagent_list.count() == 0:
            self.current_reagent_id = None
            self._clear_reagent_editor()
            self._set_reagent_editor_enabled(False)
            return

        # Check for pending reagent restoration from saved state
        pending_restore = getattr(self, "_pending_reagent_restore", None)
        if pending_restore is not None:
            self._pending_reagent_restore = None  # Clear it so it only runs once
            for i in range(self.reagent_list.count()):
                item = self.reagent_list.item(i)
                if item and int(item.data(Qt.UserRole)) == pending_restore:
                    self.reagent_list.setCurrentRow(i)
                    break
        elif self.reagent_list.currentRow() < 0 and self.reagent_list.count() > 0:
            # Default: select first item if nothing selected
            self.reagent_list.setCurrentRow(0)

    def _clear_reagent_editor(self):
        self._reagent_save_guard = True
        try:
            self.reagent_name.setText("")
            self.reagent_aliases.setText("")
            self.reagent_mw.setText("")
            self.reagent_density.setText("")
            self.reagent_cas.setText("")
            self.reagent_toxicity.setPlainText("")
            self.msds_label.setText("MSDS: (none)")
        finally:
            self._reagent_save_guard = False

    def _update_msds_ui(self, msds_rel: str):
        if msds_rel:
            self.msds_label.setText(f"MSDS: {shorten_label(Path(msds_rel).name)}")
        else:
            self.msds_label.setText("MSDS: (none)")
        self.msds_open_btn.setEnabled(bool(msds_rel))
        self.msds_remove_btn.setEnabled(bool(msds_rel))
        self._update_msds_viewer_for_current_reagent()

    def _on_reagent_selected(self, current: QListWidgetItem, previous: QListWidgetItem):
        if not current:
            self.current_reagent_id = None
            self._clear_reagent_editor()
            self._set_reagent_editor_enabled(False)
            return
        self.current_reagent_id = int(current.data(Qt.UserRole))
        r = self.db.get_reagent(self.current_reagent_id)
        if not r:
            return

        self._reagent_save_guard = True
        try:
            self.reagent_name.setText(r["name"] or "")
            self.reagent_aliases.setText(
                (r["aliases"] or "") if "aliases" in r.keys() else ""
            )
            self.reagent_mw.setText(r["mw"] or "")
            self.reagent_density.setText(r["density"] or "")
            self.reagent_cas.setText(r["cas"] or "")
            self.reagent_toxicity.setPlainText(r["toxicity"] or "")
            self._update_msds_ui((r["msds_path"] or "").strip())
        finally:
            self._reagent_save_guard = False

        self._set_reagent_editor_enabled(True)
        self._update_msds_viewer_for_current_reagent()

    def _add_reagent(self):
        dlg = AddTextDialog("Add reagent", "Reagent name:", "e.g., Acetone")
        if dlg.exec() != QDialog.Accepted:
            return
        try:
            new_id = self.db.create_reagent(dlg.value)
        except sqlite3.IntegrityError:
            QMessageBox.warning(self, "Duplicate", "That reagent name already exists.")
            return
        self._load_reagents()
        for i in range(self.reagent_list.count()):
            it = self.reagent_list.item(i)
            if int(it.data(Qt.UserRole)) == new_id:
                self.reagent_list.setCurrentRow(i)
                break

    def _delete_reagent(self):
        if self.current_reagent_id is None:
            return
        name = self.reagent_name.text().strip() or "this reagent"
        if (
            QMessageBox.question(self, "Delete reagent", f"Delete '{name}'?")
            != QMessageBox.Yes
        ):
            return
        self.db.delete_reagent(self.current_reagent_id)
        self.current_reagent_id = None
        self._load_reagents()
        self._clear_reagent_editor()
        self._set_reagent_editor_enabled(False)

    def _save_reagent_fields(self):
        if self._reagent_save_guard or self.current_reagent_id is None:
            return

        name = self.reagent_name.text().strip()
        if not name:
            return

        old = self.db.get_reagent(self.current_reagent_id)
        old_name = (old["name"] or "") if old else ""

        mw = (
            ensure_unit_suffix(
                normalize_decimal_text(self.reagent_mw.text().strip()), UNITS["mr"]
            )
            if self.reagent_mw.text().strip()
            else ""
        )
        dens = (
            ensure_unit_suffix(
                normalize_decimal_text(self.reagent_density.text().strip()),
                UNITS["density"],
            )
            if self.reagent_density.text().strip()
            else ""
        )
        cas = normalize_cas(self.reagent_cas.text().strip())

        try:
            self.db.update_reagent(
                self.current_reagent_id,
                name=name,
                aliases=self.reagent_aliases.text().strip(),
                mw=mw,
                density=dens,
                cas=cas,
                toxicity=self.reagent_toxicity.toPlainText(),
            )
        except sqlite3.IntegrityError:
            QMessageBox.warning(self, "Duplicate", "That reagent name already exists.")
            self._reagent_save_guard = True
            try:
                self.reagent_name.setText(old_name)
            finally:
                self._reagent_save_guard = False
            return

        if norm_name(name) != norm_name(old_name):
            current_id = self.current_reagent_id
            self._load_reagents()
            for i in range(self.reagent_list.count()):
                it = self.reagent_list.item(i)
                if int(it.data(Qt.UserRole)) == current_id:
                    self.reagent_list.setCurrentRow(i)
                    break
        else:
            self._reagent_names_cache = self.db.get_reagent_names()

    def _save_reagent_fields_no_reload(self):
        if self._reagent_save_guard or self.current_reagent_id is None:
            return

        name = self.reagent_name.text().strip()
        if not name:
            return

        mw = (
            ensure_unit_suffix(
                normalize_decimal_text(self.reagent_mw.text().strip()), UNITS["mr"]
            )
            if self.reagent_mw.text().strip()
            else ""
        )
        dens = (
            ensure_unit_suffix(
                normalize_decimal_text(self.reagent_density.text().strip()),
                UNITS["density"],
            )
            if self.reagent_density.text().strip()
            else ""
        )
        cas = normalize_cas(self.reagent_cas.text().strip())

        try:
            self.db.update_reagent(
                self.current_reagent_id,
                name=name,
                mw=mw,
                density=dens,
                cas=cas,
                toxicity=self.reagent_toxicity.toPlainText(),
            )
            self._reagent_names_cache = self.db.get_reagent_names()
        except sqlite3.IntegrityError:
            return

    # ---------- MSDS attach/open/remove ----------
    def _reagents_files_dir(self) -> Path:
        d = self.paths.data_dir / REAGENTS_FILES_DIRNAME
        d.mkdir(parents=True, exist_ok=True)
        return d

    def _delete_original_file_after_import(self, src: Path):
        """
        Delete original file after import.

        Safety rules:
        - Only delete if the source exists AND is NOT already inside the journal folder.
        - Prefer recycle bin when possible; otherwise remove directly.
        """
        try:
            if src is None:
                return
            src = Path(src)
            if not src.exists():
                return

            # Never delete files that are already inside the journal folder.
            try:
                app_root = Path(self.paths.app_dir).resolve()
                if src.resolve().is_relative_to(app_root):
                    return
            except Exception:
                # If we cannot resolve paths safely, do not delete.
                return

            if send2trash is not None:
                send2trash(str(src))
            else:
                src.unlink(missing_ok=True)
        except Exception:
            # If we fail, we silently keep the original (safer than risking crashing).
            pass

    def _maybe_delete_original_if_chemdraw(self, src: Path):
        """
        Delete the original file after import if it is a ChemDraw file.
        """
        try:
            if src.suffix.lower() in (".cdx", ".cdxml"):
                self._delete_original_file_after_import(src)
        except Exception:
            pass

    def _import_msds_as_reagent(self):
        """
        Direct MSDS import:
        - user selects MSDS PDF
        - extract fields
        - create reagent if missing (or optionally attach to existing)
        - copy MSDS into journal
        - autofill fields
        - delete original MSDS automatically after successful copy
        """
        path, _ = QFileDialog.getOpenFileName(
            self, "Select MSDS PDF", "", "PDF files (*.pdf)"
        )
        if not path:
            return

        src = Path(path)

        try:
            fields = self._extract_msds_fields(src)
        except Exception as e:
            QMessageBox.warning(self, "MSDS extraction failed", str(e))
            return

        base_name = (fields.get("name") or src.stem or "").strip() or "New reagent"
        name = base_name

        existing = self.db.get_reagent_by_name_exact(name)
        if existing:
            reply = QMessageBox.question(
                self,
                "Reagent already exists",
                f"A reagent named '{name}' already exists.\n\nAttach this MSDS and autofill the existing reagent?",
            )
            if reply == QMessageBox.Yes:
                reagent_id = int(existing["id"])
            else:
                dlg = AddTextDialog(
                    "New reagent name", "Reagent name:", f"{base_name} (MSDS)"
                )
                if dlg.exec() != QDialog.Accepted or not dlg.value.strip():
                    return
                name = dlg.value.strip()
                try:
                    reagent_id = self.db.create_reagent(name)
                except sqlite3.IntegrityError:
                    QMessageBox.warning(
                        self, "Duplicate", "That reagent name already exists."
                    )
                    return
        else:
            try:
                reagent_id = self.db.create_reagent(name)
            except sqlite3.IntegrityError:
                QMessageBox.warning(
                    self, "Duplicate", "That reagent name already exists."
                )
                return

        # Copy into journal
        dst_dir = self._reagents_files_dir()
        dst_name = f"msds_{reagent_id}_{now_stamp()}_{safe_filename(src.name)}"
        dst = dst_dir / dst_name
        try:
            shutil.copy2(src, dst)
        except Exception as e:
            QMessageBox.warning(
                self, "Copy failed", f"Could not copy MSDS into journal:\n{e}"
            )
            return

        # Delete original file after importing into the journal
        self._delete_original_file_after_import(src)

        rel = str(dst.relative_to(self.paths.app_dir))

        # Merge toxicity labels
        row = self.db.get_reagent(reagent_id)
        existing_tox = (row["toxicity"] or "").strip() if row else ""
        tokens = set(
            t.strip().lower() for t in re.split(r"[,;\n]+", existing_tox) if t.strip()
        )

        for lab in fields.get("tox_labels") or []:
            if lab.lower() not in tokens:
                tokens.add(lab.lower())

        merged_tox = existing_tox
        if tokens:
            preferred = [
                "flammable",
                "toxic",
                "irritant",
                "corrosive",
                "chronic effects",
            ]
            out = [p for p in preferred if p in tokens]
            extras = sorted([x for x in tokens if x not in preferred])
            out.extend(extras)
            merged_tox = ", ".join(out)

        mw_val = (fields.get("mw") or (row["mw"] if row else "") or "").strip()
        dens_val = (
            fields.get("density") or (row["density"] if row else "") or ""
        ).strip()
        cas_val = (fields.get("cas") or (row["cas"] if row else "") or "").strip()

        try:
            self.db.update_reagent(
                reagent_id,
                name=name,
                mw=mw_val,
                density=dens_val,
                cas=normalize_cas(cas_val),
                toxicity=merged_tox,
                msds_path=rel,
            )
        except sqlite3.IntegrityError:
            QMessageBox.warning(
                self, "Duplicate", "Autofill set a reagent name that already exists."
            )
            return

        # Delete original
        self._delete_original_file_after_import(src)

        self._load_reagents()
        for i in range(self.reagent_list.count()):
            it = self.reagent_list.item(i)
            if int(it.data(Qt.UserRole)) == reagent_id:
                self.reagent_list.setCurrentRow(i)
                break

        self.status_label.setText("MSDS imported and reagent updated.")

    def _attach_and_autofill_msds(self):
        """
        Attach MSDS PDF (copied into journal) and autofill:
          - name, MW, density, CAS
          - toxicity labels from Section 2 (adds without duplicates)
        Also deletes original file after import.
        """
        if self.current_reagent_id is None:
            return

        path, _ = QFileDialog.getOpenFileName(
            self, "Select MSDS PDF", "", "PDF files (*.pdf)"
        )
        if not path:
            return

        src = Path(path)
        dst_dir = self._reagents_files_dir()
        dst_name = (
            f"msds_{self.current_reagent_id}_{now_stamp()}_{safe_filename(src.name)}"
        )
        dst = dst_dir / dst_name
        shutil.copy2(src, dst)
        # Delete original file after importing into the journal
        self._delete_original_file_after_import(src)
        rel = str(dst.relative_to(self.paths.app_dir))

        # Delete original after copy
        self._delete_original_file_after_import(src)

        self.db.update_reagent(self.current_reagent_id, msds_path=rel)
        self._update_msds_ui(rel)

        try:
            fields = self._extract_msds_fields(dst)
        except Exception as e:
            QMessageBox.warning(self, "MSDS extraction failed", str(e))
            self.status_label.setText("MSDS attached, but autofill failed.")
            return

        existing_tox = (self.reagent_toxicity.toPlainText() or "").strip()
        existing_tokens = set(
            [t.strip().lower() for t in re.split(r"[,;\n]+", existing_tox) if t.strip()]
        )

        new_labels = fields.get("tox_labels", [])
        for lab in new_labels:
            if lab.lower() not in existing_tokens:
                existing_tokens.add(lab.lower())

        merged = ""
        if existing_tokens:
            preferred = [
                "flammable",
                "toxic",
                "irritant",
                "corrosive",
                "chronic effects",
            ]
            out = []
            for p in preferred:
                if p in existing_tokens:
                    out.append(p)
            extras = sorted([x for x in existing_tokens if x not in preferred])
            out.extend(extras)
            merged = ", ".join(out)

        self._reagent_save_guard = True
        try:
            if fields.get("name"):
                self.reagent_name.setText(fields["name"])
            if fields.get("mw"):
                self.reagent_mw.setText(fields["mw"])
            if fields.get("density"):
                self.reagent_density.setText(fields["density"])
            if fields.get("cas"):
                self.reagent_cas.setText(fields["cas"])
            if merged:
                self.reagent_toxicity.setPlainText(merged)
        finally:
            self._reagent_save_guard = False

        try:
            self.db.update_reagent(
                self.current_reagent_id,
                name=self.reagent_name.text().strip() or (fields.get("name") or ""),
                mw=self.reagent_mw.text().strip(),
                density=self.reagent_density.text().strip(),
                cas=normalize_cas(self.reagent_cas.text().strip()),
                toxicity=self.reagent_toxicity.toPlainText(),
                msds_path=rel,
            )
        except sqlite3.IntegrityError:
            QMessageBox.warning(
                self, "Duplicate", "Autofill set a reagent name that already exists."
            )
            return

        self._load_reagents()
        for i in range(self.reagent_list.count()):
            it = self.reagent_list.item(i)
            if int(it.data(Qt.UserRole)) == self.current_reagent_id:
                self.reagent_list.setCurrentRow(i)
                break

        self.status_label.setText("MSDS attached and reagent autofilled.")

    def _open_msds(self):
        if self.current_reagent_id is None:
            return
        r = self.db.get_reagent(self.current_reagent_id)
        if not r:
            return
        rel = (r["msds_path"] or "").strip()
        if not rel:
            QMessageBox.information(
                self, "No MSDS", "No MSDS attached to this reagent."
            )
            return
        abs_path = self.paths.app_dir / rel
        if abs_path.exists():
            os.startfile(str(abs_path))
        else:
            QMessageBox.warning(
                self, "Missing file", f"MSDS file not found:\n{abs_path}"
            )

    def _remove_msds(self):
        if self.current_reagent_id is None:
            return
        r = self.db.get_reagent(self.current_reagent_id)
        rel = (r["msds_path"] or "").strip() if r else ""
        if not rel:
            return
        if (
            QMessageBox.question(self, "Remove MSDS", "Remove MSDS attachment?")
            != QMessageBox.Yes
        ):
            return
        abs_path = self.paths.app_dir / rel
        if abs_path.exists():
            try:
                abs_path.unlink()
            except Exception:
                pass
        self.db.update_reagent(self.current_reagent_id, msds_path="")
        self._update_msds_ui("")
        self.status_label.setText("MSDS removed.")

    def _update_msds_viewer_for_current_reagent(self):
        if not hasattr(self, "msds_view_label"):
            return

        doc = getattr(self, "msds_document", None)

        if self.current_reagent_id is None:
            self.msds_view_label.setText(
                "Select a reagent on the left to preview its MSDS."
            )
            if doc is not None:
                doc.close()
            self._msds_reset_page_controls()
            # Show background image when no reagent selected
            if hasattr(self, 'reagents_stack'):
                self._crossfade_internal_stack(
                    self.reagents_stack, 0,
                    '_reagents_crossfade', '_reagents_overlay'
                )
            return

        r = self.db.get_reagent(self.current_reagent_id)
        if not r:
            self._msds_reset_page_controls()
            if hasattr(self, 'reagents_stack'):
                self._crossfade_internal_stack(
                    self.reagents_stack, 0,
                    '_reagents_crossfade', '_reagents_overlay'
                )
            return

        rel = (r["msds_path"] or "").strip()
        if not rel:
            self.msds_view_label.setText(
                "This reagent has no MSDS attached. Use the MSDS buttons on the left to attach one."
            )
            if doc is not None:
                doc.close()
            self._msds_reset_page_controls()
            # Show MSDS content widget with message (reagent selected but no MSDS)
            if hasattr(self, 'reagents_stack'):
                self._crossfade_internal_stack(
                    self.reagents_stack, 1,
                    '_reagents_crossfade', '_reagents_overlay'
                )
            return

        abs_path = self.paths.app_dir / rel
        if not abs_path.exists():
            self.msds_view_label.setText("MSDS file not found on disk.")
            if doc is not None:
                doc.close()
            self._msds_reset_page_controls()
            if hasattr(self, 'reagents_stack'):
                self._crossfade_internal_stack(
                    self.reagents_stack, 1,
                    '_reagents_crossfade', '_reagents_overlay'
                )
            return

        if doc is None or getattr(self, "msds_view", None) is None:
            self.msds_view_label.setText(
                "PDF preview is not available (Qt PDF module missing).\n"
                "Click 'Open MSDS' on the left to open it in your PDF viewer."
            )
            self._msds_reset_page_controls()
            if hasattr(self, 'reagents_stack'):
                self._crossfade_internal_stack(
                    self.reagents_stack, 1,
                    '_reagents_crossfade', '_reagents_overlay'
                )
            return

        doc.load(str(abs_path))
        self.msds_view_label.setText("")

        # Show MSDS viewer
        if hasattr(self, 'reagents_stack'):
            self._crossfade_internal_stack(
                self.reagents_stack, 1,
                '_reagents_crossfade', '_reagents_overlay'
            )

        # Update page info and jump to first page
        try:
            self.msds_page_count = max(0, doc.pageCount())
        except Exception:
            self.msds_page_count = 0
        self.msds_current_page = 0
        self._msds_set_page(0)

    def _msds_reset_page_controls(self):
        if not hasattr(self, "msds_page_spin") or self.msds_page_spin is None:
            return
        self.msds_current_page = 0
        self.msds_page_count = 0
        self.msds_page_spin.blockSignals(True)
        self.msds_page_spin.setMinimum(1)
        self.msds_page_spin.setMaximum(1)
        self.msds_page_spin.setValue(1)
        self.msds_page_spin.blockSignals(False)
        self.msds_page_spin.setEnabled(False)
        if getattr(self, "msds_prev_btn", None) is not None:
            self.msds_prev_btn.setEnabled(False)
        if getattr(self, "msds_next_btn", None) is not None:
            self.msds_next_btn.setEnabled(False)
        if getattr(self, "msds_page_label", None) is not None:
            self.msds_page_label.setText("/ 0")

    def _msds_update_page_controls(self):
        if not hasattr(self, "msds_page_spin") or self.msds_page_spin is None:
            return
        count = max(0, int(self.msds_page_count or 0))
        current = max(0, int(self.msds_current_page or 0))
        if count <= 0:
            self._msds_reset_page_controls()
            return
        # Update spin and label
        self.msds_page_spin.blockSignals(True)
        self.msds_page_spin.setEnabled(True)
        self.msds_page_spin.setMinimum(1)
        self.msds_page_spin.setMaximum(count)
        self.msds_page_spin.setValue(current + 1)
        self.msds_page_spin.blockSignals(False)
        if getattr(self, "msds_page_label", None) is not None:
            self.msds_page_label.setText(f"/ {count}")
        if getattr(self, "msds_prev_btn", None) is not None:
            self.msds_prev_btn.setEnabled(current > 0)
        if getattr(self, "msds_next_btn", None) is not None:
            self.msds_next_btn.setEnabled(current < count - 1)

    def _msds_set_page(self, index: int):
        """Set the current page in the MSDS PDF viewer, with Qt6-friendly fallbacks."""
        doc = getattr(self, "msds_document", None)
        view = getattr(self, "msds_view", None)
        if doc is None or view is None:
            return
        try:
            count = doc.pageCount()
        except Exception:
            count = 0
        if count <= 0:
            self._msds_reset_page_controls()
            return

        index = max(0, min(index, count - 1))

        try:
            # Preferred: use page navigator on the view if available
            if hasattr(view, "pageNavigator"):
                try:
                    nav = view.pageNavigator()
                    if hasattr(nav, "setCurrentPage"):
                        nav.setCurrentPage(index)
                    elif hasattr(nav, "jump"):
                        nav.jump(index, QPointF(0, 0))
                except Exception:
                    pass
            # Fallback: set the current page on the document
            elif hasattr(doc, "setCurrentPage"):
                doc.setCurrentPage(index)
            # Last resort: older-style API on the view itself
            elif hasattr(view, "setPage"):
                view.setPage(index)
        except Exception:
            # If anything goes wrong, just ignore and keep controls in sync
            pass

        self.msds_current_page = index
        self.msds_page_count = count
        if hasattr(view, "update"):
            view.update()
        self._msds_update_page_controls()

    def _msds_prev_page(self):
        if self.msds_current_page <= 0:
            return
        self._msds_set_page(self.msds_current_page - 1)

    def _msds_next_page(self):
        if self.msds_current_page >= (self.msds_page_count - 1):
            return
        self._msds_set_page(self.msds_current_page + 1)

    def _msds_page_spin_changed(self, value: int):
        # Spin box is 1-based; internal page index is 0-based
        self._msds_set_page(int(value) - 1)

    # ---------- Compounds ----------
    def _compounds_dir(self) -> Path:
        d = self.paths.data_dir / COMPOUNDS_DIRNAME
        d.mkdir(parents=True, exist_ok=True)
        return d

    def _compound_dir(self, compound_id: int) -> Path:
        d = self._compounds_dir() / f"compound_{compound_id}"
        d.mkdir(parents=True, exist_ok=True)
        return d

    def _compound_attachment_dir(self, compound_id: int, category: str) -> Path:
        folder = safe_filename(category).replace("__", "_")
        d = self._compound_dir(compound_id) / COMPOUND_ATTACHMENTS_DIRNAME / folder
        d.mkdir(parents=True, exist_ok=True)
        return d

    def _load_compounds(self):
        self.compound_list.blockSignals(True)
        self.compound_list.clear()
        rows = self.db.list_compounds(
            self.compound_search.text() if hasattr(self, "compound_search") else ""
        )

        try:
            rows = sorted(
                rows,
                key=lambda r: (r["name"] or "").lower(),
                reverse=not getattr(self, "comp_sort_ascending", True),
            )
        except Exception:
            pass

        for r in rows:
            label = f"{r['name']}"
            if (r["formula"] or "").strip():
                label += f"   [{r['formula']}]"
            it = QListWidgetItem(label)
            it.setData(Qt.UserRole, int(r["id"]))
            self.compound_list.addItem(it)
        self.compound_list.blockSignals(False)

        if self.compound_list.count() == 0:
            self.current_compound_id = None
            self._clear_compound_editor()
            self._set_compound_editor_enabled(False)
            return

        # Check for pending compound restoration from saved state
        pending_restore = getattr(self, "_pending_compound_restore", None)
        if pending_restore is not None:
            self._pending_compound_restore = None  # Clear it so it only runs once
            for i in range(self.compound_list.count()):
                item = self.compound_list.item(i)
                if item and int(item.data(Qt.UserRole)) == pending_restore:
                    self.compound_list.setCurrentRow(i)
                    break
        elif self.compound_list.currentRow() < 0 and self.compound_list.count() > 0:
            # Default: select first item if nothing selected
            self.compound_list.setCurrentRow(0)

    def _clear_compound_editor(self):
        self._compound_save_guard = True
        try:
            self.comp_header.setText("No compound selected.")
            self.comp_name_edit.setText("")
            self.comp_formula_edit.setText("")
            self.comp_molmass_edit.setText("")
            if hasattr(self, "comp_inchi_edit"):
                self.comp_inchi_edit.setText("")
            if hasattr(self, "comp_smiles_edit"):
                self.comp_smiles_edit.setText("")
            if hasattr(self, "deltaH_edit"):
                self.deltaH_edit.clear()
            if hasattr(self, "deltaC_edit"):
                self.deltaC_edit.clear()
            self.comp_experimental_edit.clear()
            self._render_compound_structure_preview("")
            self._update_compound_chemdraw_ui("")
            if hasattr(self, "comp_made_in_combo"):
                self.comp_made_in_combo.blockSignals(True)
                self.comp_made_in_combo.clear()
                self.comp_made_in_combo.addItem("(none)", userData=None)
                self.comp_made_in_combo.blockSignals(False)
            for lst in getattr(self, "comp_attachment_lists", {}).values():
                lst.clear()
        finally:
            self._compound_save_guard = False

    def _on_compound_selected(
        self, current: QListWidgetItem, previous: QListWidgetItem
    ):
        if not current:
            self.current_compound_id = None
            self._clear_compound_editor()
            self._set_compound_editor_enabled(False)
            # Return to background view
            if hasattr(self, 'compounds_stack'):
                self._crossfade_internal_stack(
                    self.compounds_stack, 0,
                    '_compounds_crossfade', '_compounds_overlay'
                )
            return
        cid = int(current.data(Qt.UserRole))
        self.current_compound_id = cid
        self._load_compound_to_right(cid)
        if hasattr(self, "right_stack"):
            self.right_stack.setCurrentIndex(3)  # Compounds panel
        # Crossfade from background to compound content
        if hasattr(self, 'compounds_stack'):
            self._crossfade_internal_stack(
                self.compounds_stack, 1,
                '_compounds_crossfade', '_compounds_overlay'
            )

    def _add_compound(self):
        cid = self.db.create_compound()
        self._load_compounds()
        for i in range(self.compound_list.count()):
            it = self.compound_list.item(i)
            if int(it.data(Qt.UserRole)) == cid:
                self.compound_list.setCurrentRow(i)
                break
        self.status_label.setText("Added compound.")

    def _delete_compound(self):
        if self.current_compound_id is None:
            return
        if (
            QMessageBox.question(self, "Delete compound", "Delete selected compound?")
            != QMessageBox.Yes
        ):
            return
        cid = self.current_compound_id
        # try delete compound folder
        try:
            shutil.rmtree(self._compound_dir(cid), ignore_errors=True)
        except Exception:
            pass
        self.db.delete_compound(cid)
        self.current_compound_id = None
        self._load_compounds()
        self._clear_compound_editor()
        self._set_compound_editor_enabled(False)
        # Return to background view
        if hasattr(self, 'compounds_stack'):
            self._crossfade_internal_stack(
                self.compounds_stack, 0,
                '_compounds_crossfade', '_compounds_overlay'
            )
        self.status_label.setText("Deleted compound.")

    def _load_compound_to_right(self, compound_id: int):
        c = self.db.get_compound(compound_id)
        if not c:
            return
        self._compound_save_guard = True
        try:
            self.comp_header.setText(c["name"] or f"Compound {compound_id}")
            self.comp_name_edit.setText(c["name"] or "")
            self.comp_formula_edit.setText(c["formula"] or "")
            self.comp_molmass_edit.setText(c["mol_mass"] or "")
            if hasattr(self, "comp_inchi_edit"):
                self.comp_inchi_edit.setText(c["inchi"] or "")
            if hasattr(self, "comp_smiles_edit"):
                self.comp_smiles_edit.setText(c["smiles"] or "")
            if hasattr(self, "deltaH_edit"):
                self.deltaH_edit.setHtml(c["delta_h"] or "")
            if hasattr(self, "deltaC_edit"):
                self.deltaC_edit.setHtml(c["delta_c"] or "")
            # Load NMR and MS images (use try/except since columns may not exist in older DBs)
            if hasattr(self, "h1_nmr_thumbnail"):
                try:
                    h1_img = c["h1_nmr_image"]
                except (KeyError, IndexError):
                    h1_img = None
                self._render_nmr_thumbnail("h1", h1_img)
            if hasattr(self, "c13_nmr_thumbnail"):
                try:
                    c13_img = c["c13_nmr_image"]
                except (KeyError, IndexError):
                    c13_img = None
                self._render_nmr_thumbnail("c13", c13_img)
            if hasattr(self, "ms_thumbnail"):
                try:
                    ms_img = c["ms_image"]
                except (KeyError, IndexError):
                    ms_img = None
                self._render_ms_thumbnail(ms_img)
            if hasattr(self, "exp_vs_obs_edit"):
                try:
                    exp_obs_val = c["exp_vs_obs"] or ""
                except (KeyError, IndexError):
                    exp_obs_val = ""
                # Check if value is effectively empty (strip HTML tags for comparison)
                import re as _re
                text_only = _re.sub(r'<[^>]*>', '', exp_obs_val).strip()
                if not text_only:
                    # Provide default starter text for new/empty entries
                    self.exp_vs_obs_edit.setPlainText("HRMS (ESI) Calcd. for ")
                else:
                    self.exp_vs_obs_edit.setHtml(exp_obs_val)
            self.comp_experimental_edit.setHtml(c["experimental"] or "")
            # The compound Link/DOI field is independent of attachments and is not
            # The Link/DOI text is stored via a hidden 'Link' attachment row;
            # _reload_compound_refs_table() will populate the line edit.
            if hasattr(self, "comp_link_edit"):
                self.comp_link_edit.clear()
            self._render_compound_structure_preview((c["structure_path"] or "").strip())
            try:
                chemdraw_rel = c["chemdraw_path"]
            except Exception:
                chemdraw_rel = ""
            self._update_compound_chemdraw_ui(chemdraw_rel)
            made_in = None
            project_for_made_in = None
            try:
                made_in = c["made_in_experiment_id"]
            except Exception:
                made_in = None
            if made_in is not None:
                try:
                    exp_row = self.db.get_experiment(int(made_in))
                except Exception:
                    exp_row = None
                if exp_row is not None:
                    try:
                        project_for_made_in = int(exp_row["project_id"])
                    except Exception:
                        project_for_made_in = None
            # Keep combos in sync: set project first, then experiments
            try:
                self._refresh_comp_made_in_project_combo(project_for_made_in)
                self._refresh_comp_made_in_combo(made_in)
            except Exception:
                # Fall back to original behaviour if anything goes wrong
                self._refresh_comp_made_in_combo(made_in)
        except Exception as e:
            # Log error but don't prevent editor from being enabled
            print(f"Error loading compound data: {e}")
        finally:
            self._compound_save_guard = False
            self._set_compound_editor_enabled(True)
            if hasattr(self, 'comp_generate_report_btn'):
                self.comp_generate_report_btn.setEnabled(True)
        self._reload_compound_attachments_all()
        self._reload_compound_raw_all()
        self._apply_compound_raw_section_visibility()
        self._reload_compound_refs_table()

    # ---------- Compound report generation ----------

    def _html_to_plain_text(self, html: str) -> str:
        """Convert HTML content from QTextEdit to plain text."""
        if not html:
            return ""
        from PySide6.QtGui import QTextDocument as _QTD
        doc = _QTD()
        doc.setHtml(html)
        return doc.toPlainText()

    def _generate_compound_report(self):
        """Generate a .docx report for the current compound and save to Desktop."""
        if self.current_compound_id is None:
            QMessageBox.information(self, "No Compound", "Select a compound first.")
            return
        if not _HAS_DOCX:
            QMessageBox.warning(
                self, "Missing Dependency",
                "python-docx is not installed.\n\nInstall it with:  pip install python-docx"
            )
            return

        c = self.db.get_compound(self.current_compound_id)
        if not c:
            QMessageBox.warning(self, "Error", "Could not load compound data.")
            return

        try:
            doc = DocxDocument()

            # 1. Bold title: "{name} {number}"
            compound_name = (c["name"] or "").strip()
            compound_number = str(c["number"]) if c["number"] else ""
            title_text = f"{compound_name} {compound_number}".strip() or "Untitled Compound"
            title_para = doc.add_paragraph()
            title_run = title_para.add_run(title_text)
            title_run.bold = True
            title_run.font.size = Pt(14)

            # 2. Structure image (centered)
            structure_path = (c["structure_path"] or "").strip()
            if structure_path:
                abs_structure = self.paths.app_dir / structure_path
                if abs_structure.exists():
                    img_para = doc.add_paragraph()
                    img_para.alignment = WD_ALIGN_PARAGRAPH.CENTER
                    run = img_para.add_run()
                    run.add_picture(str(abs_structure), width=Inches(3.5))

            # 3. Experimental procedure
            experimental_html = c["experimental"] or ""
            experimental_text = self._html_to_plain_text(experimental_html).strip()
            if experimental_text:
                doc.add_paragraph(experimental_text)

            # 4. Characterisation data
            parts = []

            delta_h_text = self._html_to_plain_text(c["delta_h"] or "").strip()
            if delta_h_text:
                parts.append(f"\u03B4H {delta_h_text}")

            delta_c_text = self._html_to_plain_text(c["delta_c"] or "").strip()
            if delta_c_text:
                parts.append(f"\u03B4C {delta_c_text}")

            exp_obs_text = self._html_to_plain_text(c["exp_vs_obs"] or "").strip()
            if exp_obs_text:
                parts.append(exp_obs_text)

            if parts:
                for part in parts:
                    doc.add_paragraph(part)

            # Save to Desktop
            safe_name = safe_filename(compound_name) if compound_name else "compound_report"
            if not safe_name:
                safe_name = "compound_report"
            desktop = desktop_dir()
            output_path = desktop / f"{safe_name}.docx"

            counter = 1
            while output_path.exists():
                output_path = desktop / f"{safe_name}_{counter}.docx"
                counter += 1

            doc.save(str(output_path))

            QMessageBox.information(
                self, "Report Generated",
                f"Report saved to:\n{output_path}"
            )
        except Exception as e:
            QMessageBox.warning(
                self, "Report Generation Failed",
                f"An error occurred while generating the report:\n\n{e}"
            )

    def _save_compound_fields(self):
        if self._compound_save_guard or self.current_compound_id is None:
            return

        name = self.comp_name_edit.text().strip()
        if not name:
            name = f"Compound {self.current_compound_id:03d}"

        formula = self.comp_formula_edit.text().strip()
        mol_mass = normalize_decimal_text(self.comp_molmass_edit.text().strip())
        if mol_mass:
            # If user entered a plain number, automatically append g/mol and round to 2 decimals
            num = extract_first_number(mol_mass)
            if num is not None:
                mol_mass = f"{format_float(num)} g/mol"
            elif "g/mol" not in mol_mass.lower():
                mol_mass = f"{mol_mass} g/mol"

        inchi = (
            self.comp_inchi_edit.text().strip()
            if hasattr(self, "comp_inchi_edit")
            else ""
        )
        smiles = (
            self.comp_smiles_edit.text().strip()
            if hasattr(self, "comp_smiles_edit")
            else ""
        )
        delta_h = (
            self.deltaH_edit.toHtml()
            if hasattr(self, "deltaH_edit")
            else ""
        )
        delta_c = (
            self.deltaC_edit.toHtml()
            if hasattr(self, "deltaC_edit")
            else ""
        )
        exp_vs_obs = (
            self.exp_vs_obs_edit.toHtml()
            if hasattr(self, "exp_vs_obs_edit")
            else ""
        )

        self.db.update_compound(
            self.current_compound_id,
            name=name,
            formula=formula,
            mol_mass=mol_mass,
            inchi=inchi,
            smiles=smiles,
            delta_h=delta_h,
            delta_c=delta_c,
            exp_vs_obs=exp_vs_obs,
            experimental=self.comp_experimental_edit.toHtml(),
        )
        # Mirror name/formula in left list
        current_id = self.current_compound_id
        self._load_compounds()
        for i in range(self.compound_list.count()):
            it = self.compound_list.item(i)
            if int(it.data(Qt.UserRole)) == current_id:
                self.compound_list.setCurrentRow(i)
                break
        self.comp_header.setText(name)
        self.status_label.setText("Saved compound.")

    def _save_compound_experimental_only(self):
        """Lighter save used while typing in the compound experimental box (no list refresh)."""
        if self._compound_save_guard or self.current_compound_id is None:
            return
        self.db.update_compound(
            self.current_compound_id,
            experimental=self.comp_experimental_edit.toHtml(),
        )
        self.status_label.setText("Saved compound.")

    # ---------- Compound Experimental Formatting Methods ----------
    def _comp_exp_toggle_bold(self):
        """Toggle bold formatting on selected text in compound experimental box."""
        cursor = self.comp_experimental_edit.textCursor()
        fmt = cursor.charFormat()
        if fmt.fontWeight() == QFont.Bold:
            fmt.setFontWeight(QFont.Normal)
        else:
            fmt.setFontWeight(QFont.Bold)
        cursor.mergeCharFormat(fmt)
        self.comp_experimental_edit.setTextCursor(cursor)
        self.comp_experimental_edit.setFocus()

    def _comp_exp_toggle_italic(self):
        """Toggle italic formatting on selected text in compound experimental box."""
        cursor = self.comp_experimental_edit.textCursor()
        fmt = cursor.charFormat()
        fmt.setFontItalic(not fmt.fontItalic())
        cursor.mergeCharFormat(fmt)
        self.comp_experimental_edit.setTextCursor(cursor)
        self.comp_experimental_edit.setFocus()

    def _comp_exp_toggle_underline(self):
        """Toggle underline formatting on selected text in compound experimental box."""
        cursor = self.comp_experimental_edit.textCursor()
        fmt = cursor.charFormat()
        fmt.setFontUnderline(not fmt.fontUnderline())
        cursor.mergeCharFormat(fmt)
        self.comp_experimental_edit.setTextCursor(cursor)
        self.comp_experimental_edit.setFocus()

    def _comp_exp_toggle_subscript(self):
        """Toggle subscript formatting on selected text in compound experimental box."""
        cursor = self.comp_experimental_edit.textCursor()
        fmt = cursor.charFormat()
        if fmt.verticalAlignment() == QTextCharFormat.AlignSubScript:
            fmt.setVerticalAlignment(QTextCharFormat.AlignNormal)
        else:
            fmt.setVerticalAlignment(QTextCharFormat.AlignSubScript)
        cursor.mergeCharFormat(fmt)
        self.comp_experimental_edit.setTextCursor(cursor)
        self.comp_experimental_edit.setFocus()

    def _comp_exp_toggle_superscript(self):
        """Toggle superscript formatting on selected text in compound experimental box."""
        cursor = self.comp_experimental_edit.textCursor()
        fmt = cursor.charFormat()
        if fmt.verticalAlignment() == QTextCharFormat.AlignSuperScript:
            fmt.setVerticalAlignment(QTextCharFormat.AlignNormal)
        else:
            fmt.setVerticalAlignment(QTextCharFormat.AlignSuperScript)
        cursor.mergeCharFormat(fmt)
        self.comp_experimental_edit.setTextCursor(cursor)
        self.comp_experimental_edit.setFocus()

    def _comp_exp_toggle_bullet(self):
        """Toggle bullet list formatting on current paragraph in compound experimental box."""
        cursor = self.comp_experimental_edit.textCursor()
        current_list = cursor.currentList()
        if current_list:
            # Remove from list
            block_fmt = cursor.blockFormat()
            block_fmt.setIndent(0)
            cursor.setBlockFormat(block_fmt)
            # Remove the list formatting
            list_fmt = current_list.format()
            list_fmt.setStyle(QTextListFormat.ListStyleUndefined)
            cursor.createList(list_fmt)
            # Actually just remove the block from the list
            cursor.setBlockFormat(QTextCursor().blockFormat())
        else:
            # Add bullet list
            list_fmt = QTextListFormat()
            list_fmt.setStyle(QTextListFormat.ListDisc)
            list_fmt.setIndent(1)

            # Add spacing between bullet and text (6 character widths)
            font_metrics = self.comp_experimental_edit.fontMetrics()
            char_width = font_metrics.averageCharWidth()
            text_indent = char_width * 6

            # Set text indent to create space after the bullet
            block_fmt = cursor.blockFormat()
            block_fmt.setTextIndent(text_indent)
            cursor.setBlockFormat(block_fmt)

            cursor.createList(list_fmt)
        self.comp_experimental_edit.setTextCursor(cursor)
        self.comp_experimental_edit.setFocus()

    def _comp_exp_change_font_size(self):
        """Change font size for selected text in compound experimental box."""
        size = self.comp_exp_font_size_combo.currentData()
        if size is None:
            return
        cursor = self.comp_experimental_edit.textCursor()
        if not cursor.hasSelection():
            # Apply to future typing
            char_fmt = cursor.charFormat()
            char_fmt.setFontPointSize(size)
            cursor.setCharFormat(char_fmt)
        else:
            # Apply to selection
            char_fmt = cursor.charFormat()
            char_fmt.setFontPointSize(size)
            cursor.mergeCharFormat(char_fmt)
        self.comp_experimental_edit.setTextCursor(cursor)
        self.comp_experimental_edit.setFocus()

    def _delta_toggle_subscript(self):
        """Toggle subscript on the last focused deltaH or deltaC text box."""
        # Use the last focused delta box
        focused = getattr(self, '_last_focused_delta', None)
        
        if focused is None:
            # Default to deltaH if no tracking
            if hasattr(self, "deltaH_edit"):
                focused = self.deltaH_edit
            else:
                return
        
        cursor = focused.textCursor()
        fmt = cursor.charFormat()
        current = fmt.verticalAlignment()
        if current == QTextCharFormat.AlignSubScript:
            fmt.setVerticalAlignment(QTextCharFormat.AlignNormal)
        else:
            fmt.setVerticalAlignment(QTextCharFormat.AlignSubScript)
        cursor.mergeCharFormat(fmt)
        # Move cursor to end of selection to deselect
        cursor.clearSelection()
        focused.setTextCursor(cursor)
        focused.setFocus()

    def _delta_toggle_superscript(self):
        """Toggle superscript on the last focused deltaH or deltaC text box."""
        # Use the last focused delta box
        focused = getattr(self, '_last_focused_delta', None)
        
        if focused is None:
            # Default to deltaH if no tracking
            if hasattr(self, "deltaH_edit"):
                focused = self.deltaH_edit
            else:
                return
        
        cursor = focused.textCursor()
        fmt = cursor.charFormat()
        current = fmt.verticalAlignment()
        if current == QTextCharFormat.AlignSuperScript:
            fmt.setVerticalAlignment(QTextCharFormat.AlignNormal)
        else:
            fmt.setVerticalAlignment(QTextCharFormat.AlignSuperScript)
        cursor.mergeCharFormat(fmt)
        # Move cursor to end of selection to deselect
        cursor.clearSelection()
        focused.setTextCursor(cursor)
        focused.setFocus()


    def _refresh_comp_made_in_project_combo(self, selected_project_id):
        """
        Populate the "Made in" project combo with all non-archived projects.
        """
        if not hasattr(self, "comp_made_in_project_combo"):
            return

        self.comp_made_in_project_combo.blockSignals(True)
        self.comp_made_in_project_combo.clear()
        # Neutral first entry so the user can see all projects if desired.
        self.comp_made_in_project_combo.addItem("(all projects)", userData=None)

        try:
            projects = self.db.list_projects()
        except Exception:
            projects = []

        selected_index = 0
        for p in projects:
            try:
                pid = int(p["id"])
            except Exception:
                continue
            name = (p["name"] or "").strip() or f"Project {pid}"
            self.comp_made_in_project_combo.addItem(name, userData=pid)
            if selected_project_id is not None and pid == selected_project_id:
                selected_index = self.comp_made_in_project_combo.count() - 1

        self.comp_made_in_project_combo.setCurrentIndex(selected_index)
        self.comp_made_in_project_combo.blockSignals(False)

    def _refresh_comp_made_in_combo(self, selected_experiment_id):
        """
        Populate the "Made in" experiment combo, optionally filtered by project.
        """
        if not hasattr(self, "comp_made_in_combo"):
            return

        self.comp_made_in_combo.blockSignals(True)
        self.comp_made_in_combo.clear()
        self.comp_made_in_combo.addItem("(none)", userData=None)

        # Determine active project filter (if any)
        project_id = None
        if hasattr(self, "comp_made_in_project_combo"):
            try:
                project_id = self.comp_made_in_project_combo.currentData()
                if project_id is not None:
                    project_id = int(project_id)
            except Exception:
                project_id = None

        try:
            rows = self.db.list_all_experiments()
        except Exception:
            rows = []

        selected_index = 0
        for r in rows:
            try:
                exp_id = int(r["id"])
            except Exception:
                continue
            try:
                proj_id = int(r["project_id"])
            except Exception:
                proj_id = None

            # Apply project filter if one is selected
            if project_id is not None and proj_id is not None and proj_id != project_id:
                continue

            proj_name = (r["project_name"] or "").strip() or "Project"
            title = (r["title"] or "").strip() or f"Experiment {exp_id}"
            # Only show the experiment title in the combo; the project is chosen separately
            label = title
            self.comp_made_in_combo.addItem(label, userData=exp_id)
            if selected_experiment_id is not None:
                try:
                    if exp_id == int(selected_experiment_id):
                        selected_index = self.comp_made_in_combo.count() - 1
                except Exception:
                    pass

        self.comp_made_in_combo.setCurrentIndex(selected_index)
        self.comp_made_in_combo.blockSignals(False)


    def _on_comp_made_in_project_changed(self, index: int):
        """
        When the project in the 'Made in' section changes, refresh the experiments combo.

        This does not immediately change any database linkage; it just filters the
        available experiments. The actual link is updated when the experiment combo
        changes.
        """
        if not hasattr(self, "comp_made_in_project_combo") or not hasattr(
            self, "comp_made_in_combo"
        ):
            return
        # Simply rebuild the experiments list for the newly selected project.
        self._refresh_comp_made_in_combo(None)

    def _on_comp_made_in_changed(self, index: int):
        if self._compound_save_guard or self.current_compound_id is None:
            return
        if not hasattr(self, "comp_made_in_combo"):
            return
        exp_id = self.comp_made_in_combo.currentData()
        if exp_id is None:
            self.db.update_compound(
                self.current_compound_id, made_in_experiment_id=None
            )
        else:
            try:
                exp_id_int = int(exp_id)
            except Exception:
                exp_id_int = None
            self.db.update_compound(
                self.current_compound_id, made_in_experiment_id=exp_id_int
            )
        self.status_label.setText("Linked compound to experiment.")

    def _comp_goto_made_in_experiment(self):
        if self.current_compound_id is None or not hasattr(self, "comp_made_in_combo"):
            return
        exp_id = self.comp_made_in_combo.currentData()
        if exp_id is None:
            return
        try:
            exp_id_int = int(exp_id)
        except Exception:
            return
        self._jump_to_experiment(exp_id_int)

    def _jump_to_experiment(self, experiment_id: int):
        exp = None
        try:
            exp = self.db.get_experiment(experiment_id)
        except Exception:
            exp = None
        if not exp:
            QMessageBox.warning(
                self,
                "Experiment not found",
                "The linked experiment could not be found.",
            )
            return

        proj_id = int(exp["project_id"])
        # Switch to Projects tab
        if hasattr(self, "left_tabs"):
            self._select_left_tab(self.left_projects_tab)
        if hasattr(self, "right_stack"):
            self.right_stack.setCurrentIndex(1)  # Projects panel

        # Ensure we're in normal view (not Bin view)
        self.show_bin = False
        self._update_bin_ui()

        # Select the correct project
        for i in range(self.project_dropdown.count()):
            data = self.project_dropdown.itemData(i)
            if data is None:
                continue
            pid = int(data)
            if pid == proj_id:
                self.project_dropdown.setCurrentIndex(i)
                break

        # Refresh experiment list and select the experiment
        self._refresh_experiment_list()
        for i in range(self.experiment_list.count()):
            it = self.experiment_list.item(i)
            try:
                eid = int(it.data(Qt.UserRole))
            except Exception:
                continue
            if eid == experiment_id:
                self.experiment_list.setCurrentRow(i)
                break

    def _jump_to_reagent(self, reagent_row):
        if not reagent_row:
            return
        try:
            reagent_id = int(reagent_row["id"])
        except Exception:
            reagent_id = None
        name = (reagent_row["name"] or "").strip()

        # Switch to Reagents tab
        if hasattr(self, "left_tabs"):
            self._select_left_tab(self.left_reagents_tab)
        if hasattr(self, "right_stack"):
            self.right_stack.setCurrentIndex(2)  # Reagents panel

        # Clear search and reload so the reagent is visible
        if hasattr(self, "reagent_search"):
            self.reagent_search.blockSignals(True)
            self.reagent_search.setText("")
            self.reagent_search.blockSignals(False)

        self._load_reagents()

        # Select by id if possible, otherwise by name
        for i in range(self.reagent_list.count()):
            it = self.reagent_list.item(i)
            try:
                rid = int(it.data(Qt.UserRole))
            except Exception:
                rid = None
            label = it.text().split(" (")[0].strip()
            if reagent_id is not None and rid == reagent_id:
                self.reagent_list.setCurrentRow(i)
                break
            if reagent_id is None and label == name:
                self.reagent_list.setCurrentRow(i)
                break

    # ---- Compound structure image ----

    def _compound_attach_chemdraw_file(self):
        if self.current_compound_id is None:
            return
        src_path, _ = QFileDialog.getOpenFileName(
            self,
            "Attach ChemDraw file",
            "",
            "ChemDraw files (*.cdx *.cdxml);;All Files (*.*)",
        )
        if not src_path:
            return
        src = Path(src_path)
        dst_dir = self._compound_dir(self.current_compound_id)
        dst_name = f"chemdraw_{now_stamp()}_{safe_filename(src.name)}"
        dst = dst_dir / dst_name
        shutil.copy2(src, dst)
        # Delete original file after importing into the journal
        self._delete_original_file_after_import(src)
        rel = str(dst.relative_to(self.paths.app_dir))

        self.db.update_compound(self.current_compound_id, chemdraw_path=rel)
        self._update_compound_chemdraw_ui(rel)

        # Delete original file after importing into the journal
        self._delete_original_file_after_import(src)

        self.status_label.setText("ChemDraw file attached to compound.")



    def _comp_chemdraw_drag_enter(self, event):
        """Accept drops of files onto the compound structure preview."""
        if event.mimeData().hasUrls():
            event.acceptProposedAction()
        else:
            event.ignore()

    def _comp_chemdraw_drop_event(self, event):
        """Handle a file dropped onto the compound structure preview as a ChemDraw attachment."""
        if self.current_compound_id is None:
            event.ignore()
            return

        urls = event.mimeData().urls()
        first_path = None
        for url in urls:
            if url.isLocalFile():
                local_path = url.toLocalFile()
                if local_path:
                    first_path = local_path
                    break

        if not first_path:
            event.ignore()
            return

        src = Path(first_path)
        if not src.exists() or not src.is_file():
            event.ignore()
            return

        # Reuse the same behaviour as the 'Attach ChemDraw file' button
        dst_dir = self._compound_dir(self.current_compound_id)
        dst_name = f"chemdraw_{now_stamp()}_{safe_filename(src.name)}"
        dst = dst_dir / dst_name
        try:
            shutil.copy2(src, dst)
        except Exception as e:
            try:
                QMessageBox.warning(
                    self, "Copy failed", f"Could not copy ChemDraw file into journal:\n{e}"
                )
            except Exception:
                pass
            event.ignore()
            return

        # Delete original file after importing into the journal
        self._delete_original_file_after_import(src)

        rel = str(dst.relative_to(self.paths.app_dir))
        self.db.update_compound(self.current_compound_id, chemdraw_path=rel)
        self._update_compound_chemdraw_ui(rel)
        self.status_label.setText("ChemDraw file attached to compound via drag-and-drop.")

        event.acceptProposedAction()

    def _compound_open_chemdraw_file(self):
        if self.current_compound_id is None:
            return
        c = self.db.get_compound(self.current_compound_id)
        rel = (c["chemdraw_path"] or "").strip() if c else ""
        if not rel:
            QMessageBox.information(
                self,
                "No ChemDraw file",
                "No ChemDraw scheme is attached to this compound.",
            )
            return
        src = self.paths.app_dir / rel
        if not src.exists():
            QMessageBox.warning(
                self, "Missing file", f"ChemDraw file not found:\n{src}"
            )
            return
        try:
            os.startfile(str(src))
        except Exception as e:
            QMessageBox.warning(self, "Open failed", f"Could not open file:\n{e}")

    def _compound_download_chemdraw_file(self):
        if self.current_compound_id is None:
            return
        c = self.db.get_compound(self.current_compound_id)
        rel = (c["chemdraw_path"] or "").strip() if c else ""
        if not rel:
            QMessageBox.information(
                self,
                "No ChemDraw file",
                "No ChemDraw file is attached to this compound.",
            )
            return
        src = self.paths.app_dir / rel
        if not src.exists():
            QMessageBox.warning(
                self, "Missing file", f"ChemDraw file not found:\n{src}"
            )
            return

        dst = desktop_dir() / src.name
        if dst.exists():
            dst = desktop_dir() / f"{src.stem}_{now_stamp()}{src.suffix}"
        try:
            shutil.copy2(src, dst)
            self.status_label.setText(
                f"Downloaded ChemDraw file to Desktop: {dst.name}"
            )
        except Exception as e:
            QMessageBox.warning(self, "Download failed", f"Could not copy file:\n{e}")

    def _compound_delete_chemdraw_file(self):
        if self.current_compound_id is None:
            return
        c = self.db.get_compound(self.current_compound_id)
        rel = (c["chemdraw_path"] or "").strip() if c else ""
        if not rel:
            return
        if (
            QMessageBox.question(
                self,
                "Delete ChemDraw Scheme",
                "Delete the attached ChemDraw scheme file?",
            )
            != QMessageBox.Yes
        ):
            return
        abs_path = self.paths.app_dir / rel
        if abs_path.exists():
            try:
                abs_path.unlink()
            except Exception:
                pass
        self.db.update_compound(self.current_compound_id, chemdraw_path="")
        self._update_compound_chemdraw_ui("")
        self.status_label.setText("Deleted ChemDraw scheme from compound.")

    def _update_compound_chemdraw_ui(self, rel: str):
        rel = (rel or "").strip()
        if hasattr(self, "comp_chemdraw_label"):
            if rel:
                self.comp_chemdraw_label.setText(
                    f"ChemDraw: {shorten_label(Path(rel).name)}"
                )
            else:
                self.comp_chemdraw_label.setText("ChemDraw: (none)")
        if hasattr(self, "comp_chemdraw_open_btn"):
            self.comp_chemdraw_open_btn.setEnabled(bool(rel))
        if hasattr(self, "comp_chemdraw_download_btn"):
            self.comp_chemdraw_download_btn.setEnabled(bool(rel))
        if hasattr(self, "comp_chemdraw_delete_btn"):
            self.comp_chemdraw_delete_btn.setEnabled(bool(rel))

    def _compound_set_structure_image(self):
        if self.current_compound_id is None:
            return
        src_path, _ = QFileDialog.getOpenFileName(
            self,
            "Select structure image",
            "",
            "Images (*.png *.jpg *.jpeg *.bmp *.gif);;All Files (*.*)",
        )
        if not src_path:
            return
        src = Path(src_path)
        dst_dir = self._compound_dir(self.current_compound_id)
        dst_name = f"structure_{now_stamp()}_{safe_filename(src.name)}"
        dst = dst_dir / dst_name
        shutil.copy2(src, dst)
        # Delete original file after importing into the journal
        self._delete_original_file_after_import(src)
        rel = str(dst.relative_to(self.paths.app_dir))
        self.db.update_compound(self.current_compound_id, structure_path=rel)
        self._render_compound_structure_preview(rel)
        self.status_label.setText("Structure image set.")

    def _compound_paste_structure_image(self):
        if self.current_compound_id is None:
            return
        clip = QApplication.clipboard()
        img = clip.image()
        if img.isNull():
            QMessageBox.information(
                self,
                "No image in clipboard",
                "Copy a screenshot first (Win+Shift+S), then click Paste structure image.",
            )
            return
        dst_dir = self._compound_dir(self.current_compound_id)
        dst_name = f"structure_paste_{now_stamp()}.png"
        dst = dst_dir / dst_name
        ok = img.save(str(dst), "PNG")
        if not ok:
            QMessageBox.warning(self, "Paste failed", "Could not save clipboard image.")
            return
        rel = str(dst.relative_to(self.paths.app_dir))
        self.db.update_compound(self.current_compound_id, structure_path=rel)
        self._render_compound_structure_preview(rel)
        self.status_label.setText("Structure pasted from clipboard.")

    def _compound_open_structure_image(self):
        if self.current_compound_id is None:
            return
        c = self.db.get_compound(self.current_compound_id)
        rel = (c["structure_path"] or "").strip() if c else ""
        if not rel:
            QMessageBox.information(self, "No structure", "No structure image is set.")
            return
        abs_path = self.paths.app_dir / rel
        if abs_path.exists():
            os.startfile(str(abs_path))
        else:
            QMessageBox.warning(
                self, "Missing file", f"Structure file not found:\n{abs_path}"
            )

    def _compound_clear_structure_image(self):
        if self.current_compound_id is None:
            return
        self.db.update_compound(self.current_compound_id, structure_path="")
        self._render_compound_structure_preview("")
        self.status_label.setText("Cleared structure image.")

    def _render_compound_structure_preview(self, rel_path: str):
        if not rel_path:
            self._comp_structure_pixmap = None
            self.comp_structure_preview.setBasePixmap(None)
            self.comp_structure_preview.setText("No structure image set.")
            return
        abs_path = self.paths.app_dir / rel_path
        if not abs_path.exists():
            self._comp_structure_pixmap = None
            self.comp_structure_preview.setBasePixmap(None)
            self.comp_structure_preview.setText("Structure file missing.")
            return
        pix = QPixmap(str(abs_path))
        if pix.isNull():
            self._comp_structure_pixmap = None
            self.comp_structure_preview.setBasePixmap(None)
            self.comp_structure_preview.setText("Cannot preview this file.")
            return
        self._comp_structure_pixmap = pix
        self.comp_structure_preview.setBasePixmap(pix)
        self.comp_structure_preview.setText("")

    # ---- NMR and MS Image Handling ----
    def _paste_nmr_image(self, nmr_type: str):
        """Paste NMR image from clipboard. nmr_type is 'h1' or 'c13'."""
        if self.current_compound_id is None:
            QMessageBox.information(self, "No compound", "Select a compound first.")
            return
        clip = QApplication.clipboard()
        img = clip.image()
        if img.isNull():
            QMessageBox.information(
                self, "No image in clipboard",
                "Copy a screenshot first (Win+Shift+S), then click Paste."
            )
            return
        # Convert QImage to bytes
        from PySide6.QtCore import QBuffer, QIODevice
        buffer = QBuffer()
        buffer.open(QIODevice.WriteOnly)
        img.save(buffer, "PNG")
        image_data = bytes(buffer.data())
        buffer.close()

        # Save to database
        if nmr_type == "h1":
            self.db.update_compound(self.current_compound_id, h1_nmr_image=image_data)
            self._render_nmr_thumbnail("h1", image_data)
        else:
            self.db.update_compound(self.current_compound_id, c13_nmr_image=image_data)
            self._render_nmr_thumbnail("c13", image_data)
        self.status_label.setText(f"{'¹H' if nmr_type == 'h1' else '¹³C'} NMR spectrum pasted.")

    def _clear_nmr_image(self, nmr_type: str):
        """Clear NMR image. nmr_type is 'h1' or 'c13'."""
        if self.current_compound_id is None:
            return
        if nmr_type == "h1":
            self.db.update_compound(self.current_compound_id, h1_nmr_image=None)
            self._render_nmr_thumbnail("h1", None)
        else:
            self.db.update_compound(self.current_compound_id, c13_nmr_image=None)
            self._render_nmr_thumbnail("c13", None)
        self.status_label.setText(f"{'¹H' if nmr_type == 'h1' else '¹³C'} NMR spectrum cleared.")

    def _render_nmr_thumbnail(self, nmr_type: str, image_data: bytes):
        """Render NMR thumbnail from image data."""
        label = self.h1_nmr_thumbnail if nmr_type == "h1" else self.c13_nmr_thumbnail
        attr = f"_{nmr_type}_nmr_pixmap"

        if not image_data:
            setattr(self, attr, None)
            label.setBasePixmap(None)
            label.setText(f"Click to paste {'¹H' if nmr_type == 'h1' else '¹³C'} NMR spectrum")
            return

        pix = QPixmap()
        pix.loadFromData(image_data)
        if pix.isNull():
            setattr(self, attr, None)
            label.setBasePixmap(None)
            label.setText("Cannot display image")
            return

        setattr(self, attr, pix)
        label.setBasePixmap(pix)
        label.setText("")

    def _view_nmr_image(self, nmr_type: str):
        """Open enlarged view of NMR image."""
        attr = f"_{nmr_type}_nmr_pixmap"
        pix = getattr(self, attr, None)
        if pix and not pix.isNull():
            title = f"{'¹H' if nmr_type == 'h1' else '¹³C'} NMR Spectrum"
            self._open_image_viewer(pix, title)

    def _nmr_context_menu(self, nmr_type: str, pos):
        """Show context menu for NMR thumbnail."""
        menu = QMenu(self)
        paste_action = menu.addAction("Paste from clipboard")
        clear_action = menu.addAction("Clear image")
        action = menu.exec(self.h1_nmr_thumbnail.mapToGlobal(pos) if nmr_type == "h1"
                          else self.c13_nmr_thumbnail.mapToGlobal(pos))
        if action == paste_action:
            self._paste_nmr_image(nmr_type)
        elif action == clear_action:
            self._clear_nmr_image(nmr_type)

    def _paste_ms_image(self):
        """Paste Mass Spectrum image from clipboard."""
        if self.current_compound_id is None:
            QMessageBox.information(self, "No compound", "Select a compound first.")
            return
        clip = QApplication.clipboard()
        img = clip.image()
        if img.isNull():
            QMessageBox.information(
                self, "No image in clipboard",
                "Copy a screenshot first (Win+Shift+S), then click Paste."
            )
            return
        # Convert QImage to bytes
        from PySide6.QtCore import QBuffer, QIODevice
        buffer = QBuffer()
        buffer.open(QIODevice.WriteOnly)
        img.save(buffer, "PNG")
        image_data = bytes(buffer.data())
        buffer.close()

        self.db.update_compound(self.current_compound_id, ms_image=image_data)
        self._render_ms_thumbnail(image_data)
        self.status_label.setText("Mass spectrum pasted.")

    def _clear_ms_image(self):
        """Clear Mass Spectrum image."""
        if self.current_compound_id is None:
            return
        self.db.update_compound(self.current_compound_id, ms_image=None)
        self._render_ms_thumbnail(None)
        self.status_label.setText("Mass spectrum cleared.")

    def _render_ms_thumbnail(self, image_data: bytes):
        """Render MS thumbnail from image data."""
        if not image_data:
            self._ms_pixmap = None
            self.ms_thumbnail.setBasePixmap(None)
            self.ms_thumbnail.setText("Click to paste Mass Spectrum")
            return

        pix = QPixmap()
        pix.loadFromData(image_data)
        if pix.isNull():
            self._ms_pixmap = None
            self.ms_thumbnail.setBasePixmap(None)
            self.ms_thumbnail.setText("Cannot display image")
            return

        self._ms_pixmap = pix
        self.ms_thumbnail.setBasePixmap(pix)
        self.ms_thumbnail.setText("")

    def _view_ms_image(self):
        """Open enlarged view of MS image."""
        pix = getattr(self, "_ms_pixmap", None)
        if pix and not pix.isNull():
            self._open_image_viewer(pix, "Mass Spectrum")

    def _ms_context_menu(self, pos):
        """Show context menu for MS thumbnail."""
        menu = QMenu(self)
        paste_action = menu.addAction("Paste from clipboard")
        clear_action = menu.addAction("Clear image")
        action = menu.exec(self.ms_thumbnail.mapToGlobal(pos))
        if action == paste_action:
            self._paste_ms_image()
        elif action == clear_action:
            self._clear_ms_image()

    def _exp_obs_toggle_subscript(self):
        """Toggle subscript in Exp. vs. Obs. text box."""
        if not hasattr(self, "exp_vs_obs_edit"):
            return
        cursor = self.exp_vs_obs_edit.textCursor()
        fmt = cursor.charFormat()
        current = fmt.verticalAlignment()
        if current == QTextCharFormat.AlignSubScript:
            fmt.setVerticalAlignment(QTextCharFormat.AlignNormal)
        else:
            fmt.setVerticalAlignment(QTextCharFormat.AlignSubScript)
        cursor.mergeCharFormat(fmt)
        cursor.clearSelection()
        self.exp_vs_obs_edit.setTextCursor(cursor)
        self.exp_vs_obs_edit.setFocus()

    def _exp_obs_toggle_superscript(self):
        """Toggle superscript in Exp. vs. Obs. text box."""
        if not hasattr(self, "exp_vs_obs_edit"):
            return
        cursor = self.exp_vs_obs_edit.textCursor()
        fmt = cursor.charFormat()
        current = fmt.verticalAlignment()
        if current == QTextCharFormat.AlignSuperScript:
            fmt.setVerticalAlignment(QTextCharFormat.AlignNormal)
        else:
            fmt.setVerticalAlignment(QTextCharFormat.AlignSuperScript)
        cursor.mergeCharFormat(fmt)
        cursor.clearSelection()
        self.exp_vs_obs_edit.setTextCursor(cursor)
        self.exp_vs_obs_edit.setFocus()

    # ---- Compound attachments ----
    def _reload_compound_attachments_all(self):
        if self.current_compound_id is None:
            for _, lst in getattr(self, "comp_attachment_lists", {}).items():
                lst.clear()
            return
        for cat in COMPOUND_ATTACHMENT_CATEGORIES:
            self._reload_compound_attachments_category(cat)

    def _compound_info_hide_section(self, category: str):
        box = getattr(self, "comp_attachment_boxes", {}).get(category)
        if box is not None:
            box.setVisible(False)
            box.setChecked(False)
        self.status_label.setText(
            f"Hid '{category}' section for this compound. Use 'Show all sections' to restore."
        )

    def _compound_info_show_all_sections(self):
        for box in getattr(self, "comp_attachment_boxes", {}).values():
            box.setVisible(True)
            box.setChecked(True)
        # Show NMR and MS boxes
        if hasattr(self, "comp_nmr_box"):
            self.comp_nmr_box.setVisible(True)
        if hasattr(self, "comp_ms_box"):
            self.comp_ms_box.setVisible(True)
        self.status_label.setText("Restored all compound info sections.")

    def _reload_compound_attachments_category(self, category: str):
        lst = self.comp_attachment_lists.get(category)
        if not lst:
            return
        lst.clear()
        rows = self.db.list_compound_attachments(self.current_compound_id, category)
        for r in rows:
            it = QListWidgetItem(shorten_label(r["label"]))
            it.setData(Qt.UserRole, (int(r["id"]), r["file_path"], r["label"]))
            lst.addItem(it)

    def _reload_compound_raw_all(self):
        if self.current_compound_id is None:
            for _, lst in getattr(self, "comp_raw_lists", {}).items():
                lst.clear()
            return
        for cat in COMPOUND_RAW_CATEGORIES:
            self._reload_compound_raw_category(cat)
        self._apply_compound_raw_section_visibility()

    def _reload_compound_raw_category(self, category: str):
        table = getattr(self, "comp_raw_tables", {}).get(category)
        if table is None:
            lst = getattr(self, "comp_raw_lists", {}).get(category)
            if not lst:
                return
            lst.clear()
            rows = self.db.list_compound_attachments(self.current_compound_id, category)
            for r in rows:
                it = QListWidgetItem(shorten_label(r["label"]))
                it.setData(
                    Qt.UserRole,
                    (
                        int(r["id"]),
                        r["file_path"],
                        r["label"],
                        (r["attachment_type"] if "attachment_type" in r.keys() else ""),
                    ),
                )
                lst.addItem(it)
            return

        table.blockSignals(True)
        table.setRowCount(0)
        rows = self.db.list_compound_attachments(self.current_compound_id, category)
        for r in rows:
            row = table.rowCount()
            table.insertRow(row)

            full_label = r["label"]
            it_file = QTableWidgetItem(shorten_label(full_label))
            it_file.setData(Qt.UserRole, int(r["id"]))
            it_file.setData(Qt.UserRole + 1, r["file_path"])
            it_file.setData(Qt.UserRole + 2, full_label)
            it_file.setFlags(it_file.flags() & ~Qt.ItemIsEditable)
            table.setItem(row, 0, it_file)

            it_desc = QTableWidgetItem(
                (r["attachment_type"] if "attachment_type" in r.keys() else "") or ""
            )
            table.setItem(row, 1, it_desc)

        table.blockSignals(False)

    def _compound_raw_hidden_sections(self):
        if self.current_compound_id is None:
            return set()
        try:
            return set(
                self.db.get_hidden_compound_raw_sections(self.current_compound_id)
            )
        except Exception:
            return set()

    def _apply_compound_raw_section_visibility(self):
        hidden = self._compound_raw_hidden_sections()
        for cat, box in getattr(self, "comp_raw_boxes", {}).items():
            if box:
                box.setVisible(cat not in hidden)

    def _compound_raw_hide_section(self, category: str):
        if self.current_compound_id is None:
            return
        self.db.hide_compound_raw_section(self.current_compound_id, category)
        self._apply_compound_raw_section_visibility()

    def _compound_raw_show_all_sections(self):
        if self.current_compound_id is None:
            return
        self.db.show_all_compound_raw_sections(self.current_compound_id)
        self._apply_compound_raw_section_visibility()

    def _compound_raw_on_selected_changed(self, category: str):
        lst = getattr(self, "comp_raw_lists", {}).get(category)
        edit = getattr(self, "comp_raw_kind_edits", {}).get(category)
        if not lst or not edit:
            return
        it = lst.currentItem()
        if not it:
            edit.blockSignals(True)
            edit.setPlainText("")
            edit.blockSignals(False)
            return
        att_id, rel, label, file_kind = it.data(Qt.UserRole)
        edit.blockSignals(True)
        edit.setPlainText(file_kind or "")
        edit.blockSignals(False)

    def _compound_raw_kind_text_changed(self, category: str):
        if self.current_compound_id is None:
            return
        lst = getattr(self, "comp_raw_lists", {}).get(category)
        edit = getattr(self, "comp_raw_kind_edits", {}).get(category)
        if not lst or not edit:
            return
        it = lst.currentItem()
        if not it:
            return
        att_id, rel, label, _old_kind = it.data(Qt.UserRole)
        new_kind = edit.toPlainText()
        try:
            self.db.update_compound_attachment_type(int(att_id), new_kind)
        except Exception:
            return
        it.setData(Qt.UserRole, (int(att_id), rel, label, new_kind))

    def _compound_raw_selected_file(self, category: str):
        table = getattr(self, "comp_raw_tables", {}).get(category)
        if table is None:
            return None
        row = table.currentRow()
        if row < 0:
            return None
        item = table.item(row, 0)
        if not item:
            return None
        att_id = item.data(Qt.UserRole)
        rel = item.data(Qt.UserRole + 1)
        label = item.data(Qt.UserRole + 2)
        if att_id is None or rel is None:
            return None
        return int(att_id), rel, label

    def _compound_raw_table_cell_changed(self, category: str, row: int, column: int):
        if column != 1:
            return
        table = getattr(self, "comp_raw_tables", {}).get(category)
        if table is None:
            return
        item_file = table.item(row, 0)
        item_desc = table.item(row, 1)
        if not item_file or not item_desc:
            return
        att_id = item_file.data(Qt.UserRole)
        if att_id is None:
            return
        new_desc = item_desc.text()
        try:
            self.db.update_compound_attachment_type(int(att_id), new_desc)
        except Exception:
            pass


    def _compound_raw_import_files_from_paths(self, category: str, paths):
        """
        Core helper to import one or more files into the compound raw-data area.

        Used both by the file dialog-based "Add File" button and by drag-and-drop.
        """
        if self.current_compound_id is None:
            QMessageBox.information(self, "No compound", "Select a compound first.")
            return

        if not paths:
            return

        dst_dir = self._compound_attachment_dir(self.current_compound_id, category)
        dst_dir.mkdir(parents=True, exist_ok=True)

        added = 0
        for path in paths:
            src = Path(path)
            # Ignore non-existent paths and folders
            if not src.exists() or not src.is_file():
                continue
            dst_name = (
                f"{now_stamp_ms()}_{uuid.uuid4().hex[:6]}_{safe_filename(src.name)}"
            )
            dst = dst_dir / dst_name
            try:
                shutil.copy2(src, dst)
                self._delete_original_file_after_import(src)
                rel = str(dst.relative_to(self.paths.app_dir))
                self.db.add_compound_attachment(
                    self.current_compound_id,
                    category=category,
                    label=src.name,
                    file_path=rel,
                )
                added += 1
            except Exception as e:
                QMessageBox.warning(
                    self, "Add file failed", f"Could not add file:\n{src.name}\n\n{e}"
                )

        if added:
            self._reload_compound_raw_category(category)
            self.status_label.setText(f"Added {added} file(s) to {category}.")

    def _compound_raw_add_file(self, category: str):
        if self.current_compound_id is None:
            QMessageBox.information(self, "No compound", "Select a compound first.")
            return

        paths, _ = QFileDialog.getOpenFileNames(
            self, f"Add file to {category}", "", "All Files (*.*)"
        )
        if not paths:
            return

        self._compound_raw_import_files_from_paths(category, paths)

    def _compound_raw_open_selected(self, category: str):
        sel = self._compound_raw_selected_file(category)
        if not sel:
            QMessageBox.information(self, "No selection", "Select a file first.")
            return
        _att_id, rel, _label = sel
        abs_path = self.paths.app_dir / rel
        if abs_path.exists():
            os.startfile(str(abs_path))
        else:
            QMessageBox.warning(self, "Missing file", f"File not found:\n{abs_path}")

    def _compound_raw_download_selected(self, category: str):
        sel = self._compound_raw_selected_file(category)
        if not sel:
            QMessageBox.information(self, "No selection", "Select a file first.")
            return
        _att_id, rel, label = sel
        abs_path = self.paths.app_dir / rel
        if not abs_path.exists():
            QMessageBox.warning(self, "Missing file", f"File not found:\n{abs_path}")
            return
        dst = desktop_dir() / Path(label).name
        if dst.exists():
            dst = (
                desktop_dir() / f"{Path(label).stem}_{now_stamp()}{Path(label).suffix}"
            )
        try:
            shutil.copy2(abs_path, dst)
            self.status_label.setText(f"Downloaded to Desktop: {dst.name}")
        except Exception as e:
            QMessageBox.warning(self, "Download failed", f"Could not copy file:\n{e}")

    def _compound_raw_remove_selected(self, category: str):
        sel = self._compound_raw_selected_file(category)
        if not sel:
            QMessageBox.information(self, "No selection", "Select a file first.")
            return
        att_id, rel, _label = sel
        if (
            QMessageBox.question(
                self, "Remove file", "Remove selected file from this compound?"
            )
            != QMessageBox.Yes
        ):
            return
        abs_path = self.paths.app_dir / rel
        if abs_path.exists():
            try:
                abs_path.unlink()
            except Exception:
                pass
        self.db.delete_compound_attachment(int(att_id))
        self._reload_compound_raw_category(category)

    def _reload_compound_refs_table(self):
        if self.current_compound_id is None:
            self.comp_attach_table.setRowCount(0)
            return

        rows = self.db.list_compound_attachments(self.current_compound_id)
        self.comp_attach_table.blockSignals(True)
        try:
            self.comp_attach_table.setRowCount(0)
            for r in rows:
                attach_id = int(r["id"])
                # Skip attachments that belong to specific category sections (NMR spectra, Raw Data, etc.)
                att_category = (r["category"] or "").strip()
                if att_category in COMPOUND_ATTACHMENT_CATEGORIES or att_category in COMPOUND_RAW_CATEGORIES:
                    continue
                saved = (self.db.get_compound_attachment_type(attach_id) or "").strip()
                if saved.lower() == "link":
                    # Hide special Link/DOI helper attachments from the table entirely
                    continue
                row = self.comp_attach_table.rowCount()
                self.comp_attach_table.insertRow(row)
                file_path = r["file_path"] or ""
                file_name = os.path.basename(file_path)

                # Left: simple file name item; actions are handled by the bottom buttons
                item = QTableWidgetItem(file_name)
                # Make it read-only but selectable
                item.setFlags(Qt.ItemIsSelectable | Qt.ItemIsEnabled)
                # Store metadata used by the helper methods
                item.setData(Qt.UserRole, attach_id)
                item.setData(Qt.UserRole + 1, file_path)
                item.setData(Qt.UserRole + 2, file_name)
                self.comp_attach_table.setItem(row, 0, item)

                # Right: type dropdown
                combo = QComboBox()
                options = [
                    "Article",
                    "Supporting Information",
                    "Article incl. Supporting Information",
                    "Other",
                ]
                combo.addItems(options)

                if saved and saved not in options:
                    combo.insertItem(0, saved)
                    combo.setCurrentIndex(0)
                elif saved in options:
                    combo.setCurrentText(saved)
                else:
                    combo.setCurrentText("Article")

                def on_change(_, combo=combo, attach_id=attach_id):
                    # Prevent double-trigger when we programmatically change the combo text
                    if combo.property("_handling_other"):
                        return
                    txt = combo.currentText()
                    if txt == "Other":
                        combo.setProperty("_handling_other", True)
                        try:
                            custom, ok = QInputDialog.getText(
                                self, "Custom Type", "Enter attachment type:"
                            )
                            if ok and (custom or "").strip():
                                custom = custom.strip()
                                if combo.findText(custom) < 0:
                                    combo.insertItem(0, custom)
                                combo.blockSignals(True)
                                combo.setCurrentText(custom)
                                combo.blockSignals(False)
                                self.db.set_compound_attachment_type(attach_id, custom)
                            else:
                                combo.blockSignals(True)
                                combo.setCurrentText("Article")
                                combo.blockSignals(False)
                                self.db.set_compound_attachment_type(
                                    attach_id, "Article"
                                )
                        finally:
                            combo.setProperty("_handling_other", False)
                    else:
                        self.db.set_compound_attachment_type(attach_id, txt)

                combo.currentIndexChanged.connect(on_change)
                self.comp_attach_table.setCellWidget(row, 1, combo)
        finally:
            # Keep the compound Link/DOI line edit in sync with the hidden 'Link' attachment row
            if hasattr(self, "comp_link_edit"):
                link_text = ""
                link_att = self._find_compound_link_attachment()
                if link_att is not None:
                    _, r_att = link_att
                    try:
                        link_text = r_att["label"] or ""
                    except Exception:
                        link_text = ""
                self.comp_link_edit.blockSignals(True)
                self.comp_link_edit.setText(link_text)
                self.comp_link_edit.blockSignals(False)
            self.comp_attach_table.blockSignals(False)

    def _compound_attachment_type_changed(self, row: int, column: int):
        if column != 1:
            return
        table = getattr(self, "comp_attach_table", None)
        if table is None:
            return
        item_file = table.item(row, 0)
        if not item_file:
            return
        att_id = item_file.data(Qt.UserRole)
        type_item = table.item(row, 1)
        new_type = type_item.text().strip() if type_item else ""
        if att_id is None:
            return
        try:
            self.db.update_compound_attachment_type(int(att_id), new_type)
        except Exception:
            pass

    def _compound_refs_selected_item(self):
        table = getattr(self, "comp_attach_table", None)
        if table is None:
            return None
        row = table.currentRow()
        if row < 0:
            return None
        item_file = table.item(row, 0)
        if not item_file:
            return None
        att_id = item_file.data(Qt.UserRole)
        rel = item_file.data(Qt.UserRole + 1)
        label = item_file.data(Qt.UserRole + 2)
        if att_id is None or rel is None:
            return None
        att_type = (
            self.db.get_compound_attachment_type(int(att_id))
            if hasattr(self, "db")
            else ""
        )
        return int(att_id), rel, label, att_type

    def _find_compound_link_attachment(self):
        """Return (att_id, row) for the first attachment of type 'Link' for the current compound.

        This looks only at the 'Attachments' category used in the Compounds tab.
        sqlite3.Row does not implement .get(), so we must access columns via
        indexing and guard optional fields via r.keys().
        """
        if self.current_compound_id is None:
            return None
        try:
            # Search in the "Link" category where link attachments are stored
            rows = self.db.list_compound_attachments(
                self.current_compound_id, "Link"
            )
        except Exception:
            return None
        for r in rows:
            try:
                keys = set(r.keys())
            except Exception:
                keys = set()
            att_type_val = ""
            if "attachment_type" in keys:
                try:
                    att_type_val = r["attachment_type"] or ""
                except Exception:
                    att_type_val = ""
            att_type = att_type_val.strip().lower()
            if att_type == "link":
                try:
                    return int(r["id"]), r
                except Exception:
                    return None
        return None

    def _save_compound_link(self):
        """Persist the compound Link/DOI field as a hidden 'Link' attachment.

        We keep at most one compound_attachments row whose attachment type is
        'Link' for the current compound. This row is hidden from the attachments
        table but allows the Link/DOI field to survive closing and reopening
        the journal.
        """
        if self.current_compound_id is None or not hasattr(self, "comp_link_edit"):
            return

        raw = (self.comp_link_edit.text() or "").strip()

        # Locate any existing Link-type attachment row for this compound
        link_att = self._find_compound_link_attachment()

        if raw:
            try:
                if link_att is None:
                    # Create a new attachment row just for this link
                    att_id = self.db.add_compound_attachment(
                        self.current_compound_id,
                        "Link",
                        raw,
                        "",
                    )
                    self.db.set_compound_attachment_type(att_id, "Link")
                else:
                    att_id, row = link_att
                    # Store the link text in the label field
                    if hasattr(self.db, "update_compound_attachment_label"):
                        self.db.update_compound_attachment_label(att_id, raw)
                    else:
                        cur = self.db.conn.cursor()
                        cur.execute(
                            "UPDATE compound_attachments SET label=? WHERE id=?;",
                            (raw, int(att_id)),
                        )
                        self.db.conn.commit()
                    self.db.set_compound_attachment_type(att_id, "Link")
                self.status_label.setText("Compound Link/DOI saved for this compound.")
            except Exception as e:
                QMessageBox.warning(
                    self,
                    "Save failed",
                    f"Could not save compound Link/DOI:\n{e}",
                )
                return
        else:
            # Empty field: remove any existing Link-type attachment row
            if link_att is not None:
                try:
                    att_id, _ = link_att
                    self.db.delete_compound_attachment(int(att_id))
                except Exception:
                    pass
            self.status_label.setText("Compound Link/DOI field cleared.")

        # Refresh attachments/UI, but the Link row remains hidden from the table
        self._reload_compound_refs_table()


    def _open_compound_link(self):
        if not hasattr(self, "comp_link_edit"):
            return
        raw = (self.comp_link_edit.text() or "").strip()
        if not raw:
            QMessageBox.information(self, "No link", "Enter a link or DOI first.")
            return
        url = raw
        if not re.match(r"^[a-zA-Z]+://", url):
            if raw.startswith("10."):
                url = f"https://doi.org/{raw}"
            else:
                url = "https://" + raw
        try:
            webbrowser.open(url)
        except Exception as e:
            QMessageBox.warning(self, "Open failed", f"Could not open link:\n{e}")

    
    def _compound_refs_add(self):
        if self.current_compound_id is None:
            QMessageBox.information(self, "No compound", "Select a compound first.")
            return
        path, _ = QFileDialog.getOpenFileName(
            self, "Add attachment", "", "All Files (*.*)"
        )
        if not path:
            return

        self._compound_import_attachments_from_paths(COMPOUND_REF_CATEGORY, [path])
        self.status_label.setText("Added attachment.")
    def _compound_refs_open(self):
        sel = self._compound_refs_selected_item()
        if not sel:
            QMessageBox.information(self, "No selection", "Select an attachment first.")
            return
        _att_id, rel, label, att_type = sel
        att_type = (att_type or "").strip().lower()
        if att_type == "link":
            # Treat stored value as a URL or DOI
            target = (rel or label or "").strip()
            if not target:
                QMessageBox.information(
                    self, "No link", "No link stored for this attachment."
                )
                return
            url = target
            if not re.match(r"^[a-zA-Z]+://", url):
                if target.startswith("10."):
                    url = f"https://doi.org/{target}"
                else:
                    url = "https://" + target
            try:
                webbrowser.open(url)
            except Exception as e:
                QMessageBox.warning(self, "Open failed", f"Could not open link:\n{e}")
            return
        abs_path = self.paths.app_dir / rel
        if abs_path.exists():
            os.startfile(str(abs_path))
        else:
            QMessageBox.warning(self, "Missing file", f"File not found:\n{abs_path}")

    def _compound_refs_download(self):
        sel = self._compound_refs_selected_item()
        if not sel:
            QMessageBox.information(self, "No selection", "Select an attachment first.")
            return
        _att_id, rel, label, att_type = sel
        att_type = (att_type or "").strip().lower()
        if att_type == "link":
            QMessageBox.information(
                self,
                "Link attachment",
                "This attachment is a link, not a file, so there is nothing to download.",
            )
            return
        abs_path = self.paths.app_dir / rel
        if not abs_path.exists():
            QMessageBox.warning(self, "Missing file", f"File not found:\n{abs_path}")
            return
        dst = desktop_dir() / Path(label).name
        if dst.exists():
            dst = (
                desktop_dir() / f"{Path(label).stem}_{now_stamp()}{Path(label).suffix}"
            )
        shutil.copy2(abs_path, dst)

    def _compound_refs_remove(self):
        sel = self._compound_refs_selected_item()
        if not sel:
            QMessageBox.information(self, "No selection", "Select an attachment first.")
            return
        att_id, rel, _label, att_type = sel
        if (
            QMessageBox.question(
                self,
                "Remove attachment",
                "Remove selected attachment and delete the copied file?",
            )
            != QMessageBox.Yes
        ):
            return
        rel = rel or ""
        if (att_type or "").strip().lower() != "link" and rel:
            abs_path = self.paths.app_dir / rel
            if abs_path.exists():
                try:
                    abs_path.unlink()
                except Exception:
                    pass
        self.db.delete_compound_attachment(int(att_id))
        self._reload_compound_refs_table()

    def _compound_paste_screenshot(self, category: str):
        if self.current_compound_id is None:
            return
        clip = QApplication.clipboard()
        img = clip.image()
        if img.isNull():
            QMessageBox.information(
                self,
                "No image in clipboard",
                "Copy a screenshot first (Win+Shift+S), then click Paste screenshot.",
            )
            return
        dst_dir = self._compound_attachment_dir(self.current_compound_id, category)
        dst_name = f"{safe_filename(category)}_{now_stamp()}.png"
        dst = dst_dir / dst_name
        ok = img.save(str(dst), "PNG")
        if not ok:
            QMessageBox.warning(self, "Paste failed", "Could not save clipboard image.")
            return
        rel = str(dst.relative_to(self.paths.app_dir))
        label = dst.name
        self.db.add_compound_attachment(self.current_compound_id, category, label, rel)
        self._reload_compound_attachments_category(category)
        self.status_label.setText(f"Added {category} screenshot.")

    def _compound_selected_item(self, category: str):
        lst = getattr(self, "comp_attachment_lists", {}).get(category)
        if not lst:
            return None
        item = lst.currentItem()
        if not item:
            return None
        data = item.data(Qt.UserRole)
        if not data:
            return None
        att_id, rel, label = data
        if att_id is None or rel is None:
            return None
        return int(att_id), rel, label

    def _compound_open_selected(self, category: str):
        sel = self._compound_selected_item(category)
        if not sel:
            QMessageBox.information(self, "No selection", "Select an attachment first.")
            return
        _id, rel, _label = sel
        abs_path = self.paths.app_dir / rel
        if abs_path.exists():
            os.startfile(str(abs_path))
        else:
            QMessageBox.warning(self, "Missing file", f"File not found:\n{abs_path}")

    def _compound_remove_selected(self, category: str):
        sel = self._compound_selected_item(category)
        if not sel:
            QMessageBox.information(self, "No selection", "Select an attachment first.")
            return
        att_id, rel, _label = sel
        if (
            QMessageBox.question(
                self,
                "Remove attachment",
                "Remove selected attachment and delete the copied file?",
            )
            != QMessageBox.Yes
        ):
            return
        abs_path = self.paths.app_dir / rel
        if abs_path.exists():
            try:
                abs_path.unlink()
            except Exception:
                pass
        self.db.delete_compound_attachment(att_id)
        self._reload_compound_attachments_category(category)
        self.status_label.setText("Removed attachment.")

    def _save_compound_delta_only(self):
        """Lighter save for δH/δC text boxes (no list refresh)."""
        if self._compound_save_guard or self.current_compound_id is None:
            return
        delta_h = (
            self.deltaH_edit.toHtml()
            if hasattr(self, "deltaH_edit")
            else ""
        )
        delta_c = (
            self.deltaC_edit.toHtml()
            if hasattr(self, "deltaC_edit")
            else ""
        )
        self.db.update_compound(
            self.current_compound_id,
            delta_h=delta_h,
            delta_c=delta_c,
        )
        self.status_label.setText("Saved NMR shift text.")

    def _save_compound_exp_vs_obs_only(self):
        """Lighter save for Exp. vs. Obs. text box (no list refresh)."""
        if self._compound_save_guard or self.current_compound_id is None:
            return
        exp_vs_obs = (
            self.exp_vs_obs_edit.toHtml()
            if hasattr(self, "exp_vs_obs_edit")
            else ""
        )
        self.db.update_compound(
            self.current_compound_id,
            exp_vs_obs=exp_vs_obs,
        )
        self.status_label.setText("Saved Exp. vs. Obs. text.")

    def _copy_inchi_to_clipboard(self):
        if not hasattr(self, "comp_inchi_edit"):
            return
        text = self.comp_inchi_edit.text().strip()
        if not text:
            return
        QApplication.clipboard().setText(text)
        self.status_label.setText("InChI copied to clipboard.")

    def _copy_smiles_to_clipboard(self):
        if not hasattr(self, "comp_smiles_edit"):
            return
        text = self.comp_smiles_edit.text().strip()
        if not text:
            return
        QApplication.clipboard().setText(text)
        self.status_label.setText("SMILES copied to clipboard.")

    def _copy_formula_to_clipboard(self):
        if not hasattr(self, "comp_formula_edit"):
            return
        text = self.comp_formula_edit.text().strip()
        if not text:
            return
        QApplication.clipboard().setText(text)
        self.status_label.setText("Formula copied to clipboard.")

    def _copy_compound_name_to_clipboard(self):
        if not hasattr(self, "comp_name_edit"):
            return
        text = self.comp_name_edit.text().strip()
        if not text:
            return
        QApplication.clipboard().setText(text)
        self.status_label.setText("Compound name copied to clipboard.")

    def _copy_reagent_name_to_clipboard(self):
        if not hasattr(self, "reagent_name"):
            return
        text = self.reagent_name.text().strip()
        if not text:
            return
        QApplication.clipboard().setText(text)
        self.status_label.setText("Reagent name copied to clipboard.")

    def _copy_reagent_cas_to_clipboard(self):
        if not hasattr(self, "reagent_cas"):
            return
        text = self.reagent_cas.text().strip()
        if not text:
            return
        QApplication.clipboard().setText(text)
        self.status_label.setText("Reagent CAS copied to clipboard.")

    def _copy_deltaH_to_clipboard(self):
        if not hasattr(self, "deltaH_edit"):
            return
        text = self.deltaH_edit.toPlainText().strip()
        if not text:
            return
        QApplication.clipboard().setText(text)
        self.status_label.setText("δH text copied to clipboard.")

    def _copy_deltaC_to_clipboard(self):
        if not hasattr(self, "deltaC_edit"):
            return
        text = self.deltaC_edit.toPlainText().strip()
        if not text:
            return
        QApplication.clipboard().setText(text)
        self.status_label.setText("δC text copied to clipboard.")


    def _compound_import_attachments_from_paths(self, category: str, paths):
        """
        Core helper to import one or more attachments for the given compound/category.

        Used by:
        - The compound attachments area (e.g. NMR spectra "Add File" button)
        - The compound-level "Attachments" tab
        - Drag-and-drop file import.
        """
        if self.current_compound_id is None:
            QMessageBox.information(self, "No compound", "Select a compound first.")
            return

        if not paths:
            return

        dst_dir = self._compound_attachment_dir(self.current_compound_id, category)

        for path in paths:
            src_path = Path(path)
            # Ignore non-existent paths and folders
            if not src_path.exists() or not src_path.is_file():
                continue

            dst_name = (
                f"{safe_filename(category)}_{now_stamp()}_{safe_filename(src_path.name)}"
            )
            dst = dst_dir / dst_name
            try:
                shutil.copy2(src_path, dst)
                # Delete original after importing to keep behaviour consistent
                self._delete_original_file_after_import(src_path)
            except Exception as e:
                QMessageBox.warning(
                    self, "Add file failed", f"Could not add file:\n{src_path.name}\n\n{e}"
                )
                continue

            rel = str(dst.relative_to(self.paths.app_dir))
            label = dst.name
            self.db.add_compound_attachment(self.current_compound_id, category, label, rel)

        # Refresh the relevant UI
        if category == COMPOUND_REF_CATEGORY:
            self._reload_compound_refs_table()
        else:
            self._reload_compound_attachments_category(category)

    def _compound_add_file_attachment(self, category: str):
        """Attach a file (e.g. zipped NMR data) for the given compound/category."""
        if self.current_compound_id is None:
            QMessageBox.information(self, "No compound", "Select a compound first.")
            return
        path, _ = QFileDialog.getOpenFileName(
            self, f"Add file to {category}", "", "All Files (*.*)"
        )
        if not path:
            return

        self._compound_import_attachments_from_paths(category, [path])
        self.status_label.setText(f"Added {category} file attachment.")

    # ---------- Minimal helpers used by refs table ----------
    def _set_ro(self, table: QTableWidget, row: int, col: int, text: str):
        it = QTableWidgetItem(text if text else "")
        it.setFlags(it.flags() & ~Qt.ItemIsEditable)
        table.setItem(row, col, it)

    def _selected_row(self, table: QTableWidget):
        """Return the currently-selected row index for a QTableWidget or None.

        This helper centralises selection logic so that future internal
        refactors don't break call sites that expect a safe "no selection"
        behaviour.
        """
        if table is None:
            return None
        row = table.currentRow()
        if row is None or row < 0:
            # Fall back to any selected items
            items = table.selectedItems()
            if not items:
                return None
            row = items[0].row()
        return row

    def showEvent(self, event):
        """Set initial splitter sizes on first show if not restored from settings."""
        super().showEvent(event)
        # Only set default sizes if not already set from saved settings
        if hasattr(self, "_splitter_initialized"):
            return
        self._splitter_initialized = True
        # Check if splitter sizes were restored from settings
        if hasattr(self, "main_splitter"):
            sizes = self.main_splitter.sizes()
            # If sizes look like defaults or left panel is too wide, set reasonable proportions
            total = sum(sizes)
            if total > 0 and sizes[0] > total * 0.4:
                # Set left panel to ~25% of width, right panel to ~75%
                left_width = int(total * 0.25)
                right_width = total - left_width
                self.main_splitter.setSizes([left_width, right_width])

            # If starting on Week Plan tab, collapse left panel to tab bar
            if (hasattr(self, 'left_weekplan_tab') and
                    self.left_tabs.currentWidget() == self.left_weekplan_tab):
                self._normal_splitter_sizes = self.main_splitter.sizes()
                bar_w = self.left_tabs.tabBar().sizeHint().width() + 2
                self.left_tabs.setMinimumWidth(0)
                self.left_tabs.setMaximumWidth(bar_w)
                self.main_splitter.setCollapsible(0, True)
                total = sum(self.main_splitter.sizes())
                self.main_splitter.setSizes([bar_w, total - bar_w])
                self._weekplan_is_fullwidth = True
                self._right_layout.setContentsMargins(0, 0, 0, 0)

    # ========== Backup and Restore ==========
    def _backup_journal(self):
        """Create a backup of the entire journal (database + data folder)."""
        import zipfile
        from datetime import datetime

        # Ask user where to save the backup
        default_name = f"ChemJournal_Backup_{datetime.now().strftime('%Y%m%d_%H%M%S')}.zip"
        backup_path, _ = QFileDialog.getSaveFileName(
            self,
            "Save Journal Backup",
            default_name,
            "Zip Files (*.zip)"
        )

        if not backup_path:
            return  # User cancelled

        try:
            # Close and reopen database to ensure all data is flushed
            self.db.conn.commit()

            # Count total files to backup for progress tracking
            files_to_backup = []
            if self.paths.db_path.exists():
                files_to_backup.append(self.paths.db_path)
            if self.paths.data_dir.exists():
                files_to_backup.extend([f for f in self.paths.data_dir.rglob('*') if f.is_file()])

            total_files = len(files_to_backup)

            # Create progress dialog
            progress = QProgressDialog("Backing up journal...", "Cancel", 0, total_files, self)
            progress.setWindowTitle("Creating Backup")
            progress.setWindowModality(Qt.WindowModal)
            progress.setMinimumDuration(0)
            progress.setValue(0)

            # Create zip file
            with zipfile.ZipFile(backup_path, 'w', zipfile.ZIP_DEFLATED) as zipf:
                for i, file_path in enumerate(files_to_backup):
                    if progress.wasCanceled():
                        # User cancelled, remove partial backup
                        try:
                            import os
                            os.remove(backup_path)
                        except Exception:
                            pass
                        return

                    # Update progress
                    if file_path == self.paths.db_path:
                        progress.setLabelText(f"Backing up database...")
                    else:
                        progress.setLabelText(f"Backing up: {file_path.name}")
                    progress.setValue(i)

                    # Add file to zip
                    if file_path == self.paths.db_path:
                        zipf.write(file_path, file_path.name)
                    else:
                        arcname = file_path.relative_to(self.paths.app_dir)
                        zipf.write(file_path, arcname)

            progress.setValue(total_files)
            progress.close()

            QMessageBox.information(
                self,
                "Backup Complete",
                f"Journal backup created successfully:\n\n{backup_path}"
            )

        except Exception as e:
            QMessageBox.critical(
                self,
                "Backup Failed",
                f"Failed to create backup:\n\n{str(e)}"
            )

    # ========== Auto-Backup ==========

    def _show_auto_backup_settings(self):
        """Open the auto-backup settings dialog."""
        from dialogs import AutoBackupSettingsDialog
        dlg = AutoBackupSettingsDialog(self._settings, self)
        if dlg.exec() == QDialog.Accepted:
            self._init_auto_backup()

    def _init_auto_backup(self):
        """Set up (or restart) the auto-backup timer based on current settings."""
        if not hasattr(self, '_auto_backup_timer'):
            self._auto_backup_timer = QTimer(self)
            self._auto_backup_timer.timeout.connect(self._check_auto_backup)

        self._auto_backup_timer.stop()

        if self._settings.value("backup/enabled", False, type=bool):
            # Check every 60 minutes
            self._auto_backup_timer.start(60 * 60 * 1000)
            # Also check immediately on startup / settings change
            QTimer.singleShot(5000, self._check_auto_backup)

    def _check_auto_backup(self):
        """Check if an auto-backup is due and run it if so."""
        if not self._settings.value("backup/enabled", False, type=bool):
            return
        dest = self._settings.value("backup/destination", "")
        if not dest or not Path(dest).is_dir():
            return

        from datetime import datetime, timedelta
        freq = self._settings.value("backup/frequency", "daily")
        last_str = self._settings.value("backup/last_time", "")

        if last_str:
            try:
                last_dt = datetime.fromisoformat(last_str)
            except Exception:
                last_dt = datetime.min
        else:
            last_dt = datetime.min

        intervals = {"daily": timedelta(days=1),
                      "weekly": timedelta(days=7),
                      "monthly": timedelta(days=30)}
        interval = intervals.get(freq, timedelta(days=1))

        if datetime.now() - last_dt >= interval:
            self._run_auto_backup()

    def _run_auto_backup(self):
        """Perform a silent auto-backup to the configured destination."""
        import zipfile
        from datetime import datetime

        dest = self._settings.value("backup/destination", "")
        if not dest or not Path(dest).is_dir():
            return

        backup_name = f"ChemJournal_AutoBackup_{datetime.now().strftime('%Y%m%d_%H%M%S')}.zip"
        backup_path = Path(dest) / backup_name

        try:
            self.db.conn.commit()

            files_to_backup = []
            if self.paths.db_path.exists():
                files_to_backup.append(self.paths.db_path)
            if self.paths.data_dir.exists():
                files_to_backup.extend(
                    [f for f in self.paths.data_dir.rglob('*') if f.is_file()]
                )

            with zipfile.ZipFile(str(backup_path), 'w', zipfile.ZIP_DEFLATED) as zipf:
                for file_path in files_to_backup:
                    if file_path == self.paths.db_path:
                        zipf.write(file_path, file_path.name)
                    else:
                        arcname = file_path.relative_to(self.paths.app_dir)
                        zipf.write(file_path, arcname)

            self._settings.setValue(
                "backup/last_time",
                datetime.now().isoformat(timespec="seconds")
            )
            self.status_label.setText(f"Auto-backup saved: {backup_name}")

            # Clean up old backups beyond max_copies
            max_copies = self._settings.value("backup/max_copies", 5, type=int)
            backups = sorted(
                Path(dest).glob("ChemJournal_AutoBackup_*.zip"),
                key=lambda p: p.stat().st_mtime,
                reverse=True,
            )
            for old in backups[max_copies:]:
                try:
                    old.unlink()
                except Exception:
                    pass

        except Exception as e:
            self.status_label.setText(f"Auto-backup failed: {e}")

    def _restore_journal(self):
        """Restore journal from a backup file."""
        import zipfile

        # Warn user about restoration
        warning = QMessageBox.warning(
            self,
            "Restore from Backup",
            "Restoring from a backup will REPLACE all current journal data.\n\n"
            "This action CANNOT be undone!\n\n"
            "It is recommended to create a backup of your current data first.\n\n"
            "Do you want to continue?",
            QMessageBox.Yes | QMessageBox.No,
            QMessageBox.No
        )

        if warning != QMessageBox.Yes:
            return

        # Ask user to select backup file
        backup_path, _ = QFileDialog.getOpenFileName(
            self,
            "Select Backup File",
            "",
            "Zip Files (*.zip)"
        )

        if not backup_path:
            return  # User cancelled

        try:
            # Close database connection
            self.db.close()

            # Extract backup
            with zipfile.ZipFile(backup_path, 'r') as zipf:
                zipf.extractall(self.paths.app_dir)

            QMessageBox.information(
                self,
                "Restore Complete",
                "Journal has been restored from backup.\n\n"
                "The application will now restart."
            )

            # Restart the application
            import subprocess
            if getattr(sys, 'frozen', False):
                # Running as exe
                subprocess.Popen([sys.executable])
            else:
                # Running as script
                subprocess.Popen([sys.executable] + sys.argv)

            # Close this instance
            QApplication.quit()

        except Exception as e:
            QMessageBox.critical(
                self,
                "Restore Failed",
                f"Failed to restore from backup:\n\n{str(e)}\n\n"
                "Your journal data may be incomplete. Please restore manually or use another backup."
            )

            # Try to reopen database
            try:
                self.db = Database(self.paths.db_path)
            except Exception:
                pass

    def _change_password(self):
        """Change the journal password."""
        # First, verify current password
        if self.db.has_password():
            current_pw, ok = QInputDialog.getText(
                self,
                "Change Password",
                "Enter current password:",
                QLineEdit.Password
            )

            if not ok:
                return  # User cancelled

            if not self.db.verify_password(current_pw):
                QMessageBox.warning(
                    self,
                    "Incorrect Password",
                    "The current password is incorrect."
                )
                return

        # Ask for new password
        setup_dialog = PasswordSetupDialog(self)
        if setup_dialog.exec() == QDialog.Accepted:
            new_password = setup_dialog.get_password()
            self.db.set_password(new_password)

            QMessageBox.information(
                self,
                "Password Changed",
                "Your journal password has been changed successfully."
            )

    # ========== Autolock ==========
    def _set_autolock_time(self, minutes):
        """Set the autolock time in minutes (0 = disabled)."""
        self.autolock_minutes = minutes

        # Update menu checkmarks
        self.autolock_disabled_action.setChecked(minutes == 0)
        self.autolock_5min_action.setChecked(minutes == 5)
        self.autolock_10min_action.setChecked(minutes == 10)
        self.autolock_15min_action.setChecked(minutes == 15)
        self.autolock_30min_action.setChecked(minutes == 30)
        self.autolock_60min_action.setChecked(minutes == 60)

        # Save setting
        self._settings.setValue("security/autolock_minutes", minutes)

        # Start or stop timer
        if minutes > 0:
            self.autolock_timer.start(minutes * 60 * 1000)  # Convert to milliseconds
        else:
            self.autolock_timer.stop()

    def _load_autolock_setting(self):
        """Load saved autolock setting."""
        minutes = self._settings.value("security/autolock_minutes", 0, type=int)
        self._set_autolock_time(minutes)

    def _toggle_decorative_background(self, checked: bool):
        """Toggle ALL decorative backgrounds visibility (chemistry, biology, progress reports, etc.)."""
        # Chemistry and biology backgrounds
        if hasattr(self, 'bg_chemistry'):
            self.bg_chemistry.setVisible(checked)
        if hasattr(self, 'bg_biology'):
            self.bg_biology.setVisible(checked)

        # Progress reports background - both the image label and the container widget
        if hasattr(self, 'reports_bg_label'):
            if checked:
                # Restore the background image
                self._update_reports_background()
            else:
                # Hide the background image, show neutral grey
                self.reports_bg_label.clear()
                self.reports_bg_label.setStyleSheet("background-color: rgb(200, 200, 200);")

        # Also update the background widget container
        if hasattr(self, 'reports_bg_widget'):
            if checked:
                self.reports_bg_widget.setStyleSheet("background-color: rgb(180, 50, 50);")
            else:
                self.reports_bg_widget.setStyleSheet("background-color: rgb(200, 200, 200);")

        # Also update the reports content widget (visible when a report is selected)
        if hasattr(self, 'reports_content_widget'):
            if checked:
                self.reports_content_widget.setStyleSheet("background-color: rgb(180, 50, 50);")
            else:
                self.reports_content_widget.setStyleSheet("background-color: rgb(200, 200, 200);")

        # Also update the reports stack and container backgrounds
        if hasattr(self, 'reports_stack'):
            if checked:
                self.reports_stack.setStyleSheet("background-color: rgb(180, 50, 50);")
            else:
                self.reports_stack.setStyleSheet("background-color: rgb(200, 200, 200);")

        # Update the reports right panel container
        if hasattr(self, 'reports_right'):
            if checked:
                self.reports_right.setStyleSheet("background-color: rgb(180, 50, 50);")
            else:
                self.reports_right.setStyleSheet("background-color: rgb(200, 200, 200);")

        # Progress reports left panel is always grey regardless of toggle
        if hasattr(self, 'left_reports_tab'):
            self.left_reports_tab.setStyleSheet("""
                QWidget { background-color: rgb(200, 200, 200); }
                QListWidget { background-color: rgba(255, 255, 255, 200); }
                QPushButton { background-color: rgba(255, 255, 255, 220); }
            """)

        # Reagents background - image label and container
        if hasattr(self, 'reagents_bg_label'):
            if checked:
                self._update_reagents_background()
            else:
                self.reagents_bg_label.clear()
                self.reagents_bg_label.setStyleSheet("background-color: rgb(200, 200, 200);")

        if hasattr(self, 'reagents_bg_widget'):
            if checked:
                self.reagents_bg_widget.setStyleSheet("background-color: rgb(200, 170, 50);")
            else:
                self.reagents_bg_widget.setStyleSheet("background-color: rgb(200, 200, 200);")

        if hasattr(self, 'reagents_stack'):
            if checked:
                self.reagents_stack.setStyleSheet("background-color: rgb(200, 170, 50);")
            else:
                self.reagents_stack.setStyleSheet("background-color: rgb(200, 200, 200);")

        if hasattr(self, 'reagents_right'):
            if checked:
                self.reagents_right.setStyleSheet("background-color: rgb(200, 170, 50);")
            else:
                self.reagents_right.setStyleSheet("background-color: rgb(200, 200, 200);")

        if hasattr(self, 'reagents_content_widget'):
            if checked:
                self.reagents_content_widget.setStyleSheet("background-color: rgb(200, 170, 50);")
            else:
                self.reagents_content_widget.setStyleSheet("background-color: rgb(200, 200, 200);")

        # Compounds background - image label and container
        if hasattr(self, 'compounds_bg_label'):
            if checked:
                self._update_compounds_background()
            else:
                self.compounds_bg_label.clear()
                self.compounds_bg_label.setStyleSheet("background-color: rgb(200, 200, 200);")

        if hasattr(self, 'compounds_bg_widget'):
            if checked:
                self.compounds_bg_widget.setStyleSheet("background-color: rgb(140, 110, 180);")
            else:
                self.compounds_bg_widget.setStyleSheet("background-color: rgb(200, 200, 200);")

        if hasattr(self, 'compounds_stack'):
            if checked:
                self.compounds_stack.setStyleSheet("background-color: rgb(140, 110, 180);")
            else:
                self.compounds_stack.setStyleSheet("background-color: rgb(200, 200, 200);")

        if hasattr(self, 'compounds_right'):
            if checked:
                self.compounds_right.setStyleSheet("background-color: rgb(140, 110, 180);")
            else:
                self.compounds_right.setStyleSheet("background-color: rgb(200, 200, 200);")

        if hasattr(self, 'compounds_content_widget'):
            if checked:
                self.compounds_content_widget.setStyleSheet("background-color: rgb(140, 110, 180);")
            else:
                self.compounds_content_widget.setStyleSheet("background-color: rgb(200, 200, 200);")

        # Update the toggle switch if it exists (without triggering signal)
        if hasattr(self, 'bg_toggle_switch'):
            self.bg_toggle_switch.blockSignals(True)
            self.bg_toggle_switch.setChecked(checked, animate=False)
            self.bg_toggle_switch.blockSignals(False)
        # Save the setting
        self._settings.setValue("view/show_decorative_background", checked)

    def _load_background_setting(self):
        """Load saved decorative background setting."""
        show_bg = self._settings.value("view/show_decorative_background", True, type=bool)
        self.toggle_background_action.setChecked(show_bg)
        # Apply the setting after UI is built
        QTimer.singleShot(100, lambda: self._toggle_decorative_background(show_bg))

    def _on_bg_toggle_changed(self, checked: bool):
        """Handle background toggle switch change."""
        # Update menu action and apply
        self.toggle_background_action.setChecked(checked)
        self._toggle_decorative_background(checked)

    def _crossfade_background(self, target_mode: str):
        """Crossfade between chemistry and biology backgrounds."""
        if not hasattr(self, 'bg_chemistry') or not hasattr(self, 'bg_biology'):
            return

        # Don't animate if already in the target mode
        if self._current_bg_mode == target_mode:
            return

        self._current_bg_mode = target_mode

        # Create animations for crossfade effect
        duration = 400  # milliseconds

        if target_mode == "biology":
            # Fade out chemistry, fade in biology
            self._bg_fade_out = QPropertyAnimation(self.bg_chemistry, b"opacity")
            self._bg_fade_out.setDuration(duration)
            self._bg_fade_out.setStartValue(1.0)
            self._bg_fade_out.setEndValue(0.0)
            self._bg_fade_out.setEasingCurve(QEasingCurve.InOutQuad)

            self._bg_fade_in = QPropertyAnimation(self.bg_biology, b"opacity")
            self._bg_fade_in.setDuration(duration)
            self._bg_fade_in.setStartValue(0.0)
            self._bg_fade_in.setEndValue(1.0)
            self._bg_fade_in.setEasingCurve(QEasingCurve.InOutQuad)
        else:
            # Fade out biology, fade in chemistry
            self._bg_fade_out = QPropertyAnimation(self.bg_biology, b"opacity")
            self._bg_fade_out.setDuration(duration)
            self._bg_fade_out.setStartValue(1.0)
            self._bg_fade_out.setEndValue(0.0)
            self._bg_fade_out.setEasingCurve(QEasingCurve.InOutQuad)

            self._bg_fade_in = QPropertyAnimation(self.bg_chemistry, b"opacity")
            self._bg_fade_in.setDuration(duration)
            self._bg_fade_in.setStartValue(0.0)
            self._bg_fade_in.setEndValue(1.0)
            self._bg_fade_in.setEasingCurve(QEasingCurve.InOutQuad)

        # Start both animations
        self._bg_fade_out.start()
        self._bg_fade_in.start()

    def _reset_autolock_timer(self):
        """Reset the autolock timer when user activity is detected."""
        if self.autolock_minutes > 0:
            self.autolock_timer.start(self.autolock_minutes * 60 * 1000)

    def _trigger_autolock(self):
        """Lock the application and show password entry dialog."""
        # Guard against multiple simultaneous lock attempts (e.g. suspend + resume + session lock)
        if getattr(self, '_is_locked', False):
            return
        self._is_locked = True

        # Stop the timer
        self.autolock_timer.stop()

        # Hide the main window for security
        self.hide()

        # Show password entry dialog
        entry_dialog = PasswordEntryDialog(self)
        entry_dialog.setWindowTitle("Journal Locked")

        while True:
            if entry_dialog.exec() != QDialog.Accepted:
                # User cancelled - close the application
                self._is_locked = False
                QApplication.quit()
                return

            # Check if reset was requested
            if entry_dialog.is_reset_requested():
                QMessageBox.warning(
                    self,
                    "Reset Not Available",
                    "Journal reset is not available from the autolock screen.\n\n"
                    "Please restart the application to reset the journal."
                )
                entry_dialog = PasswordEntryDialog(self)
                entry_dialog.setWindowTitle("Journal Locked")
                continue

            # Check if forgot password was requested
            if entry_dialog.is_forgot_password_requested():
                if self.db.has_security_questions():
                    forgot_dialog = ForgotPasswordDialog(self.db, self)
                    if forgot_dialog.exec() == QDialog.Accepted:
                        QMessageBox.information(
                            self,
                            "Security Questions Verified",
                            "Your answers are correct. You can now set a new password."
                        )

                        setup_dialog = PasswordSetupDialog(self)
                        if setup_dialog.exec() == QDialog.Accepted:
                            password = setup_dialog.get_password()
                            security_questions = setup_dialog.get_security_questions()
                            self.db.set_password(password)
                            self.db.set_security_questions(security_questions)

                            QMessageBox.information(
                                self,
                                "Password Reset",
                                "Your password has been reset successfully."
                            )
                            break
                    entry_dialog = PasswordEntryDialog(self)
                    entry_dialog.setWindowTitle("Journal Locked")
                    continue
                else:
                    QMessageBox.warning(
                        self,
                        "No Security Questions",
                        "No security questions were set up for this journal."
                    )
                    entry_dialog = PasswordEntryDialog(self)
                    entry_dialog.setWindowTitle("Journal Locked")
                    continue

            # Verify password
            password = entry_dialog.get_password()
            if self.db.verify_password(password):
                break  # Correct password
            else:
                QMessageBox.warning(
                    self,
                    "Incorrect Password",
                    "The password is incorrect. Please try again."
                )
                entry_dialog = PasswordEntryDialog(self)
                entry_dialog.setWindowTitle("Journal Locked")

        # Show the main window again
        self.show()
        self._is_locked = False

        # Restart the autolock timer
        self._reset_autolock_timer()

    def _lock_on_resume(self):
        """
        Lock the journal when the computer resumes from sleep/standby.
        This is called by the PowerEventFilter when a resume event is detected.
        Only locks if autolock is enabled.
        """
        # Only lock if autolock is enabled (any non-zero value)
        if self.autolock_minutes > 0:
            self._trigger_autolock()

    def _force_lock_on_system_event(self):
        """
        Force lock the journal when Windows is locked or goes to sleep/standby.
        This ALWAYS locks regardless of autolock settings - it's a security measure.
        Called by PowerEventFilter when system lock/sleep is detected.
        """
        # Always lock when system is locked or goes to sleep - this is mandatory security
        self._trigger_autolock()

    def closeEvent(self, event):
        """Save application state when closing."""
        try:
            # Save window geometry and state
            self._settings.setValue("main/geometry", self.saveGeometry())
            self._settings.setValue("main/windowState", self.saveState())
            
            # Save current project
            if self.current_project_id is not None:
                self._settings.setValue("projects/last_project_id", self.current_project_id)
            
            # Save current experiment
            if self.current_experiment_id is not None:
                self._settings.setValue("experiments/last_experiment_id", self.current_experiment_id)
            
            # Save current reagent
            if self.current_reagent_id is not None:
                self._settings.setValue("reagents/last_reagent_id", self.current_reagent_id)
            
            # Save current compound
            if self.current_compound_id is not None:
                self._settings.setValue("compounds/last_compound_id", self.current_compound_id)
            
            # Save left tabs index (Projects/Reagents/Compounds)
            if hasattr(self, "left_tabs"):
                self._settings.setValue("tabs/left_tab_index", self.left_tabs.currentIndex())

            # Save right tabs index (Experimental/Raw Data/References/etc)
            if hasattr(self, "tabs"):
                self._settings.setValue("tabs/right_tab_index", self.tabs.currentIndex())

            # Save splitter sizes for left/right panel proportions
            # If on Week Plan tab, save the normal (non-collapsed) sizes
            if hasattr(self, "main_splitter"):
                if self._weekplan_is_fullwidth and self._normal_splitter_sizes:
                    self._settings.setValue("main/splitter_sizes", self._normal_splitter_sizes)
                else:
                    self._settings.setValue("main/splitter_sizes", self.main_splitter.sizes())

            self._settings.sync()
        except Exception:
            pass
        
        event.accept()


def main():
    # Windows taskbar icon fix - must be done before QApplication is created
    # This tells Windows to treat this as a separate app with its own icon
    try:
        import ctypes
        # Set a unique Application User Model ID for Windows taskbar
        app_id = 'ChemistryExperimentalsJournal.App.1.0'
        ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID(app_id)
    except (ImportError, AttributeError, OSError):
        # Not on Windows or ctypes not available - ignore
        pass
    
    paths = get_paths()
    db = Database(paths.db_path)
    app = QApplication(sys.argv)

    # Set application icon
    icon_path = paths.app_dir / APP_ICON_FILENAME
    if icon_path.exists():
        app_icon = QIcon(str(icon_path))
        app.setWindowIcon(app_icon)

    # Password authentication
    if not db.has_password():
        # First-time setup: ask user to set a password
        setup_dialog = PasswordSetupDialog()
        if setup_dialog.exec() != QDialog.Accepted:
            # User cancelled setup
            db.close()
            sys.exit(0)

        password = setup_dialog.get_password()
        security_questions = setup_dialog.get_security_questions()
        db.set_password(password)
        db.set_security_questions(security_questions)
    else:
        # Password entry
        max_attempts = 3
        attempts = 0

        while attempts < max_attempts:
            entry_dialog = PasswordEntryDialog()
            if entry_dialog.exec() != QDialog.Accepted:
                # User cancelled
                db.close()
                sys.exit(0)

            # Check if reset was requested
            if entry_dialog.is_reset_requested():
                # Confirm reset
                confirm = QMessageBox.question(
                    None,
                    "Reset Journal",
                    "Are you sure you want to reset the journal?\n\n"
                    "This will permanently delete ALL journal contents including:\n"
                    "• All projects and experiments\n"
                    "• All compounds and reagents\n"
                    "• All attachments and files\n"
                    "• All progress reports\n"
                    "• The current password\n\n"
                    "This action CANNOT be undone!",
                    QMessageBox.Yes | QMessageBox.No,
                    QMessageBox.No
                )

                if confirm == QMessageBox.Yes:
                    # Reset the journal
                    db.reset_journal()

                    # Show success message
                    QMessageBox.information(
                        None,
                        "Journal Reset",
                        "The journal has been reset successfully.\n\n"
                        "Please set a new password."
                    )

                    # Ask for new password
                    setup_dialog = PasswordSetupDialog()
                    if setup_dialog.exec() != QDialog.Accepted:
                        db.close()
                        sys.exit(0)

                    password = setup_dialog.get_password()
                    security_questions = setup_dialog.get_security_questions()
                    db.set_password(password)
                    db.set_security_questions(security_questions)
                    break
                else:
                    # User cancelled reset, continue to password entry
                    continue

            # Check if forgot password was requested
            if entry_dialog.is_forgot_password_requested():
                if db.has_security_questions():
                    # Show security questions dialog
                    forgot_dialog = ForgotPasswordDialog(db)
                    if forgot_dialog.exec() == QDialog.Accepted:
                        # Answers were correct, allow password reset
                        QMessageBox.information(
                            None,
                            "Security Questions Verified",
                            "Your answers are correct. You can now set a new password."
                        )

                        # Ask for new password
                        setup_dialog = PasswordSetupDialog()
                        if setup_dialog.exec() != QDialog.Accepted:
                            # User cancelled, continue to password entry
                            continue

                        password = setup_dialog.get_password()
                        security_questions = setup_dialog.get_security_questions()
                        db.set_password(password)
                        db.set_security_questions(security_questions)

                        QMessageBox.information(
                            None,
                            "Password Reset",
                            "Your password has been reset successfully."
                        )
                        break
                    else:
                        # User cancelled or failed verification
                        continue
                else:
                    QMessageBox.warning(
                        None,
                        "No Security Questions",
                        "No security questions were set up for this journal.\n\n"
                        "You cannot recover your password using this method."
                    )
                    continue

            # Verify password
            password = entry_dialog.get_password()
            if db.verify_password(password):
                break  # Correct password
            else:
                attempts += 1
                if attempts < max_attempts:
                    QMessageBox.warning(
                        None,
                        "Incorrect Password",
                        f"Incorrect password. {max_attempts - attempts} attempt(s) remaining."
                    )
                else:
                    QMessageBox.critical(
                        None,
                        "Access Denied",
                        "Maximum password attempts exceeded.\nThe application will now close."
                    )
                    db.close()
                    sys.exit(0)

    win = MainWindow(db, paths)

    # Also set window icon explicitly
    if icon_path.exists():
        win.setWindowIcon(QIcon(str(icon_path)))

    win.showMaximized()
    win._init_auto_backup()
    sys.exit(app.exec())


if __name__ == "__main__":
    main()