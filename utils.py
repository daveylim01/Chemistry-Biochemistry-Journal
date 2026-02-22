"""
Utility functions and constants for Chemistry Experimentals Journal.
"""

import re
from datetime import datetime
from pathlib import Path


# Application constants
APP_NAME = "Chemistry Experimentals Journal"
APP_ICON_FILENAME = "app_icon.png"
DB_FILENAME = "chemjournal.db"

# Directory names
DATA_DIRNAME = "data"
EXPORTS_DIRNAME = "exports"
SCHEMES_DIRNAME = "schemes"
REFS_FILES_DIRNAME = "ref_files"
RAW_FILES_DIRNAME = "raw_files"
REAGENTS_FILES_DIRNAME = "reagents_files"  # MSDS storage
BIO_IMAGES_DIRNAME = "bio_images"
VECTOR_MAPS_DIRNAME = "vector_maps"
COMPOUNDS_DIRNAME = "compounds"
COMPOUND_ATTACHMENTS_DIRNAME = "compound_attachments"

# Data categories
RAW_CATEGORIES = [
    "NMR Data",
    "HRMS Data",
    "HPLC Data",
    "Other Data",
]

COMPOUND_ATTACHMENT_CATEGORIES = [
    # NMR spectra and Mass spectrum are now handled as custom sections with thumbnails
]

COMPOUND_RAW_CATEGORIES = [
    "NMR Data",
    "HRMS Data",
    "Miscellaneous Data",
]

COMPOUND_REF_CATEGORY = "Attachments"

# Units mapping
UNITS = {
    "mr": "g/mol",
    "density": "g/mL",
    "volume": "mL",
    "mass": "mg",
    "mmol": "mmol",
    "equiv": "equiv",
    "mol_mass": "g/mol",
    "conc": "mM",
}

# Column indices in the experiment components table
COL_ID = 0
COL_COMPOUND = 1
COL_MR = 2
COL_DENSITY = 3
COL_VOLUME = 4
COL_MASS = 5
COL_MMOL = 6
COL_CONC = 7
COL_EQUIV = 8
COL_SAFETY = 9


def now_iso_date() -> str:
    """Returns current date in ISO format (YYYY-MM-DD)."""
    return datetime.now().strftime("%Y-%m-%d")


def now_stamp() -> str:
    """Returns current timestamp (YYYYMMDD_HHMMSS)."""
    return datetime.now().strftime("%Y%m%d_%H%M%S")


def now_stamp_ms() -> str:
    """Returns current timestamp with microseconds (YYYYMMDD_HHMMSS_ffffff)."""
    return datetime.now().strftime("%Y%m%d_%H%M%S_%f")


def safe_filename(name: str) -> str:
    """Sanitizes a string for use as a filename."""
    keep = []
    for ch in (name or "").strip():
        if ch.isalnum() or ch in (" ", "-", "_", ".", "(", ")", "[", "]"):
            keep.append(ch)
    out = "".join(keep).strip().replace(" ", "_")
    return out if out else "file"


def desktop_dir() -> Path:
    """Returns the user's Desktop directory path."""
    return Path.home() / "Desktop"


def norm_name(s: str) -> str:
    """Normalizes a string for comparison (lowercase, simplified whitespace)."""
    if s is None:
        return ""
    s = s.strip().lower()
    s = re.sub(r"\s+", " ", s)
    s = re.sub(r"[^\w\s\-\(\)\[\]\.]", "", s)
    return s.strip()


def normalize_decimal_text(s: str) -> str:
    """Converts decimal notation variations (comma to period)."""
    if s is None:
        return ""
    t = str(s).strip()
    if not t:
        return ""
    return t.replace(",", ".")


def normalize_cas(s: str) -> str:
    """
    Extract CAS in format NNNNN-NN-N from noisy input.
    Ignores colons/spaces and other punctuation.
    Returns '' if no CAS-like pattern found.
    """
    if s is None:
        return ""
    t = str(s).strip()
    if not t:
        return ""

    m = re.search(r"(\d{2,7})\D+(\d{2})\D+(\d)\b", t)
    if not m:
        digits = re.findall(r"\d+", t)
        if len(digits) >= 3:
            for i in range(len(digits) - 2):
                a, b, c = digits[i], digits[i + 1], digits[i + 2]
                if 2 <= len(a) <= 7 and len(b) == 2 and len(c) == 1:
                    return f"{a}-{b}-{c}"
        return ""
    return f"{m.group(1)}-{m.group(2)}-{m.group(3)}"


def extract_first_number(text: str):
    """Extracts the first numeric value from text, returns None if not found."""
    if text is None:
        return None
    t = str(text).strip()
    if not t:
        return None
    t = t.replace(",", ".")
    m = re.search(r"[-+]?\d*\.?\d+(?:[eE][-+]?\d+)?", t)
    if not m:
        return None
    try:
        return float(m.group(0))
    except Exception:
        return None


def format_float(x: float, decimals: int = 2) -> str:
    """Formats a float with N decimal places, stripping trailing zeros."""
    return f"{x:.{decimals}f}".rstrip("0").rstrip(".")


def shorten_label(text: str, max_len: int = 40) -> str:
    """
    Shorten long file names for display while keeping the full name elsewhere.
    Uses a middle ellipsis so extensions are usually preserved.
    """
    if text is None:
        return ""
    s = str(text)
    if len(s) <= max_len:
        return s
    if max_len <= 1:
        return "..."
    prefix_len = max_len // 2 - 1
    suffix_len = max_len - prefix_len - 1
    if prefix_len < 0:
        prefix_len = 0
    if suffix_len < 0:
        suffix_len = 0
    return s[:prefix_len] + "..." + s[-suffix_len:]


def ensure_unit_suffix(text: str, unit: str) -> str:
    """
    If text looks numeric and does not already contain unit, append " unit".
    If letters exist, keep as-is.
    """
    if text is None:
        return ""
    t = normalize_decimal_text(str(text).strip())
    if not t:
        return ""
    if unit and unit.lower() in t.lower():
        return t
    if re.search(r"[A-Za-z]", t):
        return t
    if extract_first_number(t) is not None:
        return f"{t} {unit}".strip()
    return t


def is_formula_like(s: str) -> bool:
    """
    Rough heuristic: formula contains element tokens + digits, no spaces.
    Examples: C6H6, C20H25N3O, C7H8O2
    """
    if not s:
        return False
    t = s.strip()
    if " " in t:
        return False
    return (
        bool(re.fullmatch(r"[A-Za-z0-9\(\)]+", t))
        and bool(re.search(r"[A-Za-z]", t))
        and bool(re.search(r"\d", t))
    )
