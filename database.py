"""
Database layer for Chemistry Experimentals Journal.
Contains DbPaths dataclass and Database class for SQLite operations.
"""

import sqlite3
import sys
from dataclasses import dataclass
from datetime import datetime
from pathlib import Path

from utils import (
    DB_FILENAME,
    DATA_DIRNAME,
    EXPORTS_DIRNAME,
    now_iso_date,
    extract_first_number,
    is_formula_like,
)


@dataclass
class DbPaths:
    """Holds paths for the application directories."""
    app_dir: Path
    db_path: Path
    data_dir: Path
    exports_dir: Path


def get_paths() -> DbPaths:
    """
    Portable EXE-friendly:
    - If running as packaged app (PyInstaller), use EXE folder as app_dir.
    - Otherwise, use script folder.
    """
    if getattr(sys, "frozen", False):
        app_dir = Path(sys.executable).resolve().parent
    else:
        app_dir = Path(__file__).resolve().parent

    db_path = app_dir / DB_FILENAME
    data_dir = app_dir / DATA_DIRNAME
    exports_dir = data_dir / EXPORTS_DIRNAME
    data_dir.mkdir(exist_ok=True)
    exports_dir.mkdir(parents=True, exist_ok=True)
    return DbPaths(
        app_dir=app_dir, db_path=db_path, data_dir=data_dir, exports_dir=exports_dir
    )


class Database:
    """SQLite database layer with schema initialization and CRUD operations."""

    def __init__(self, db_path: Path):
        self.db_path = db_path
        self.conn = sqlite3.connect(str(db_path))
        self.conn.row_factory = sqlite3.Row
        self.conn.execute("PRAGMA foreign_keys = ON;")
        self._init_schema()
        self._migrate_schema()

    def close(self):
        try:
            self.conn.close()
        except Exception:
            pass

    def _table_exists(self, table: str) -> bool:
        cur = self.conn.cursor()
        cur.execute(
            "SELECT name FROM sqlite_master WHERE type='table' AND name=?;", (table,)
        )
        return cur.fetchone() is not None

    def _has_column(self, table: str, column: str) -> bool:
        cur = self.conn.cursor()
        cur.execute(f"PRAGMA table_info({table});")
        cols = [r["name"] for r in cur.fetchall()]
        return column in cols

    def _init_schema(self):
        cur = self.conn.cursor()

        cur.execute("""
            CREATE TABLE IF NOT EXISTS projects (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                name TEXT NOT NULL UNIQUE,
                notes TEXT DEFAULT '',
                created_at TEXT NOT NULL
            );
            """)

        cur.execute("""
            CREATE TABLE IF NOT EXISTS experiments (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                project_id INTEGER NOT NULL,
                title TEXT NOT NULL,
                kind TEXT NOT NULL DEFAULT 'chemistry',
                date TEXT NOT NULL,
                procedure TEXT DEFAULT '',
                yield_value TEXT DEFAULT '',
                yield_unit TEXT DEFAULT '',
                bio_enzyme TEXT DEFAULT '',
                bio_vector TEXT DEFAULT '',
                bio_cell_line TEXT DEFAULT '',
                bio_antibiotic TEXT DEFAULT '',
                bio_expression_media TEXT DEFAULT '',
                bio_induction TEXT DEFAULT '',
                bio_biomass_yield TEXT DEFAULT '',
                bio_protein_yield TEXT DEFAULT '',
                bio_enzyme_concentration TEXT DEFAULT '',
                bio_specific_activity TEXT DEFAULT '',
                bio_sds_image_path TEXT DEFAULT '',
                bio_akta_image_path TEXT DEFAULT '',
                nmr_spectrum_image_path TEXT DEFAULT '',
                nmr_spectrum_section_hidden INTEGER NOT NULL DEFAULT 0,
                reaction_scheme_path TEXT DEFAULT '',
                reaction_scheme_chemdraw_path TEXT DEFAULT '',
                is_completed INTEGER NOT NULL DEFAULT 0,
                is_deleted INTEGER NOT NULL DEFAULT 0,
                deleted_at TEXT DEFAULT '',
                sort_order INTEGER NOT NULL DEFAULT 0,
                created_at TEXT NOT NULL,
                updated_at TEXT NOT NULL,
                FOREIGN KEY(project_id) REFERENCES projects(id) ON DELETE CASCADE
            );
            """)

        cur.execute("""
            CREATE TABLE IF NOT EXISTS refs (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                experiment_id INTEGER NOT NULL,
                citation TEXT NOT NULL DEFAULT '',
                file_path TEXT DEFAULT '',
                created_at TEXT NOT NULL,
                FOREIGN KEY(experiment_id) REFERENCES experiments(id) ON DELETE CASCADE
            );
            """)

        cur.execute("""
            CREATE TABLE IF NOT EXISTS exp_components (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                experiment_id INTEGER NOT NULL,
                compound TEXT DEFAULT '',
                mr TEXT DEFAULT '',
                density TEXT DEFAULT '',
                volume TEXT DEFAULT '',
                mass TEXT DEFAULT '',
                mmol TEXT DEFAULT '',
                equiv TEXT DEFAULT '',
                conc TEXT DEFAULT '',
                safety TEXT DEFAULT '',
                sort_order INTEGER NOT NULL DEFAULT 0,
                FOREIGN KEY(experiment_id) REFERENCES experiments(id) ON DELETE CASCADE
            );
            """)

        cur.execute("""
            CREATE TABLE IF NOT EXISTS bio_sessions (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                experiment_id INTEGER NOT NULL,
                date TEXT NOT NULL,
                procedure TEXT DEFAULT '',
                bio_enzyme TEXT DEFAULT '',
                bio_vector TEXT DEFAULT '',
                bio_cell_line TEXT DEFAULT '',
                bio_antibiotic TEXT DEFAULT '',
                bio_expression_media TEXT DEFAULT '',
                bio_induction TEXT DEFAULT '',
                bio_biomass_yield TEXT DEFAULT '',
                bio_protein_yield TEXT DEFAULT '',
                bio_enzyme_concentration TEXT DEFAULT '',
                bio_specific_activity TEXT DEFAULT '',
                bio_sds_image_path TEXT DEFAULT '',
                bio_akta_image_path TEXT DEFAULT '',
                sort_order INTEGER NOT NULL DEFAULT 0,
                created_at TEXT NOT NULL,
                updated_at TEXT NOT NULL,
                FOREIGN KEY(experiment_id) REFERENCES experiments(id) ON DELETE CASCADE
            );
            """)

        cur.execute("""
            CREATE TABLE IF NOT EXISTS enzyme_profiles (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                name TEXT NOT NULL UNIQUE,
                organism TEXT DEFAULT '',
                vector TEXT DEFAULT '',
                cell_line TEXT DEFAULT '',
                antibiotic TEXT DEFAULT '',
                expression_media TEXT DEFAULT '',
                induction TEXT DEFAULT '',
                notes TEXT DEFAULT '',
                created_at TEXT NOT NULL,
                updated_at TEXT NOT NULL
            );
            """)

        cur.execute("""
            CREATE TABLE IF NOT EXISTS cell_lines (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                name TEXT NOT NULL UNIQUE,
                created_at TEXT NOT NULL
            );
            """)

        cur.execute("""
            CREATE TABLE IF NOT EXISTS raw_files (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                experiment_id INTEGER NOT NULL,
                category TEXT NOT NULL,
                label TEXT NOT NULL,
                file_path TEXT NOT NULL,
                created_at TEXT NOT NULL,
                FOREIGN KEY(experiment_id) REFERENCES experiments(id) ON DELETE CASCADE
            );
            """)

        cur.execute("""
            CREATE TABLE IF NOT EXISTS raw_file_meta (
                raw_file_id INTEGER PRIMARY KEY,
                file_kind TEXT DEFAULT '',
                FOREIGN KEY(raw_file_id) REFERENCES raw_files(id) ON DELETE CASCADE
            );
            """)

        cur.execute("""
            CREATE TABLE IF NOT EXISTS experiment_hidden_raw_sections (
                experiment_id INTEGER NOT NULL,
                category TEXT NOT NULL,
                PRIMARY KEY (experiment_id, category),
                FOREIGN KEY(experiment_id) REFERENCES experiments(id) ON DELETE CASCADE
            );
            """)

        cur.execute("""
            CREATE TABLE IF NOT EXISTS compound_hidden_raw_sections (
                compound_id INTEGER NOT NULL,
                category TEXT NOT NULL,
                PRIMARY KEY (compound_id, category),
                FOREIGN KEY(compound_id) REFERENCES compounds(id) ON DELETE CASCADE
            );
            """)

        cur.execute("""
            CREATE TABLE IF NOT EXISTS reagents (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                name TEXT NOT NULL UNIQUE,
                aliases TEXT DEFAULT '',
                mw TEXT DEFAULT '',
                density TEXT DEFAULT '',
                cas TEXT DEFAULT '',
                toxicity TEXT DEFAULT '',
                msds_path TEXT DEFAULT '',
                created_at TEXT NOT NULL,
                updated_at TEXT NOT NULL
            );
            """)

        cur.execute("""
            CREATE TABLE IF NOT EXISTS compounds (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                number INTEGER NOT NULL UNIQUE,
                name TEXT NOT NULL,
                formula TEXT DEFAULT '',
                mol_mass TEXT DEFAULT '',
                inchi TEXT DEFAULT '',
                smiles TEXT DEFAULT '',
                delta_h TEXT DEFAULT '',
                delta_c TEXT DEFAULT '',
                h1_nmr_image BLOB,
                c13_nmr_image BLOB,
                ms_image BLOB,
                exp_vs_obs TEXT DEFAULT '',
                structure_path TEXT DEFAULT '',
                chemdraw_path TEXT DEFAULT '',
                experimental TEXT DEFAULT '',
                made_in_experiment_id INTEGER DEFAULT NULL,
                created_at TEXT NOT NULL,
                updated_at TEXT NOT NULL
            );
            """)

        cur.execute("""
            CREATE TABLE IF NOT EXISTS compound_attachments (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                compound_id INTEGER NOT NULL,
                category TEXT NOT NULL,
                label TEXT NOT NULL,
                file_path TEXT NOT NULL,
                created_at TEXT NOT NULL,
                FOREIGN KEY(compound_id) REFERENCES compounds(id) ON DELETE CASCADE
            );
            """)

        cur.execute("""
            CREATE TABLE IF NOT EXISTS compound_attachment_meta (
                attachment_id INTEGER PRIMARY KEY,
                attachment_type TEXT DEFAULT '',
                FOREIGN KEY(attachment_id) REFERENCES compound_attachments(id) ON DELETE CASCADE
            );
            """)

        cur.execute("""
            CREATE TABLE IF NOT EXISTS vector_maps (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                name TEXT NOT NULL UNIQUE,
                image_path TEXT DEFAULT '',
                description TEXT DEFAULT '',
                created_at TEXT NOT NULL,
                updated_at TEXT NOT NULL
            );
            """)

        cur.execute("""
            CREATE TABLE IF NOT EXISTS project_publication_files (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                project_id INTEGER NOT NULL,
                label TEXT NOT NULL,
                file_path TEXT NOT NULL,
                created_at TEXT NOT NULL,
                FOREIGN KEY(project_id) REFERENCES projects(id) ON DELETE CASCADE
            );
            """)

        cur.execute("""
            CREATE TABLE IF NOT EXISTS project_contents (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                project_id INTEGER NOT NULL,
                label TEXT NOT NULL,
                description TEXT DEFAULT '',
                file_path TEXT NOT NULL,
                created_at TEXT NOT NULL,
                FOREIGN KEY(project_id) REFERENCES projects(id) ON DELETE CASCADE
            );
            """)

        cur.execute("""
            CREATE TABLE IF NOT EXISTS tlc_plates (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                experiment_id INTEGER NOT NULL,
                name TEXT DEFAULT 'Plate 1',
                lane_count INTEGER DEFAULT 3,
                lane_names TEXT DEFAULT '{}',
                sort_order INTEGER DEFAULT 0,
                created_at TEXT NOT NULL,
                FOREIGN KEY(experiment_id) REFERENCES experiments(id) ON DELETE CASCADE
            );
            """)

        cur.execute("""
            CREATE TABLE IF NOT EXISTS tlc_spots (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                plate_id INTEGER NOT NULL,
                lane_number INTEGER NOT NULL,
                rf_value REAL NOT NULL,
                color TEXT DEFAULT '#000000',
                label TEXT DEFAULT '',
                created_at TEXT NOT NULL,
                FOREIGN KEY(plate_id) REFERENCES tlc_plates(id) ON DELETE CASCADE
            );
            """)

        cur.execute("""
            CREATE TABLE IF NOT EXISTS progress_reports (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                title TEXT NOT NULL,
                file_path TEXT DEFAULT '',
                file_name TEXT DEFAULT '',
                file_data BLOB,
                description TEXT DEFAULT '',
                presentation_date TEXT DEFAULT '',
                created_at TEXT NOT NULL
            );
            """)
        cur.execute("""
            CREATE TABLE IF NOT EXISTS progress_report_slides (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                report_id INTEGER NOT NULL,
                slide_order INTEGER NOT NULL DEFAULT 0,
                image_data BLOB NOT NULL,
                created_at TEXT NOT NULL,
                FOREIGN KEY (report_id) REFERENCES progress_reports(id) ON DELETE CASCADE
            );
            """)

        # Journal authentication table (single row for password)
        cur.execute("""
            CREATE TABLE IF NOT EXISTS journal_auth (
                id INTEGER PRIMARY KEY CHECK (id = 1),
                password_hash TEXT NOT NULL,
                salt TEXT NOT NULL,
                created_at TEXT NOT NULL,
                updated_at TEXT NOT NULL
            );
            """)

        # Security questions for password recovery
        cur.execute("""
            CREATE TABLE IF NOT EXISTS security_questions (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                question_text TEXT NOT NULL,
                answer_hash TEXT NOT NULL,
                answer_salt TEXT NOT NULL,
                created_at TEXT NOT NULL
            );
            """)

        self.conn.commit()

        cur.execute("SELECT COUNT(*) AS c FROM projects;")
        if cur.fetchone()["c"] == 0:
            self.create_project("Project A")

    def _migrate_schema(self):
        """Bring older database files up to the current schema."""
        cur = self.conn.cursor()

        # Old name for refs table
        if self._table_exists("references") and not self._table_exists("refs"):
            try:
                cur.execute('ALTER TABLE "references" RENAME TO refs;')
            except Exception:
                pass

        # Projects extras
        if self._table_exists("projects"):
            if not self._has_column("projects", "notes"):
                try:
                    cur.execute("ALTER TABLE projects ADD COLUMN notes TEXT DEFAULT '';")
                except Exception:
                    pass

        # Reagents extras
        if self._table_exists("reagents"):
            if not self._has_column("reagents", "density"):
                try:
                    cur.execute("ALTER TABLE reagents ADD COLUMN density TEXT DEFAULT '';")
                except Exception:
                    pass
            if not self._has_column("reagents", "msds_path"):
                try:
                    cur.execute("ALTER TABLE reagents ADD COLUMN msds_path TEXT DEFAULT '';")
                except Exception:
                    pass
            if not self._has_column("reagents", "aliases"):
                try:
                    cur.execute("ALTER TABLE reagents ADD COLUMN aliases TEXT DEFAULT '';")
                except Exception:
                    pass

        # Exp components extras
        if self._table_exists("exp_components"):
            if not self._has_column("exp_components", "safety"):
                try:
                    cur.execute("ALTER TABLE exp_components ADD COLUMN safety TEXT DEFAULT '';")
                except Exception:
                    pass
            if not self._has_column("exp_components", "conc"):
                try:
                    cur.execute("ALTER TABLE exp_components ADD COLUMN conc TEXT DEFAULT '';")
                except Exception:
                    pass
            if not self._has_column("exp_components", "manual_entry"):
                try:
                    cur.execute("ALTER TABLE exp_components ADD COLUMN manual_entry INTEGER DEFAULT 0;")
                except Exception:
                    pass

        # Experiments extras
        if self._table_exists("experiments"):
            columns_to_add = [
                ("reaction_scheme_chemdraw_path", "TEXT DEFAULT ''"),
                ("sort_order", "INTEGER NOT NULL DEFAULT 0"),
                ("kind", "TEXT NOT NULL DEFAULT 'chemistry'"),
                ("bio_enzyme", "TEXT DEFAULT ''"),
                ("bio_vector", "TEXT DEFAULT ''"),
                ("bio_cell_line", "TEXT DEFAULT ''"),
                ("bio_antibiotic", "TEXT DEFAULT ''"),
                ("bio_expression_media", "TEXT DEFAULT ''"),
                ("bio_induction", "TEXT DEFAULT ''"),
                ("bio_biomass_yield", "TEXT DEFAULT ''"),
                ("bio_protein_yield", "TEXT DEFAULT ''"),
                ("bio_enzyme_concentration", "TEXT DEFAULT ''"),
                ("bio_specific_activity", "TEXT DEFAULT ''"),
                ("bio_sds_image_path", "TEXT DEFAULT ''"),
                ("bio_akta_image_path", "TEXT DEFAULT ''"),
                ("nmr_spectrum_image_path", "TEXT DEFAULT ''"),
                ("nmr_spectrum_section_hidden", "INTEGER NOT NULL DEFAULT 0"),
                ("linked_compound_id", "INTEGER DEFAULT NULL"),
                ("yield_product_mr", "TEXT DEFAULT ''"),
                ("yield_actual_mass", "TEXT DEFAULT ''"),
                ("yield_percentage", "TEXT DEFAULT ''"),
            ]
            for col_name, col_def in columns_to_add:
                if not self._has_column("experiments", col_name):
                    try:
                        cur.execute(f"ALTER TABLE experiments ADD COLUMN {col_name} {col_def};")
                    except Exception:
                        pass

        # Compounds extras
        if self._table_exists("compounds"):
            columns_to_add = [
                ("formula", "TEXT DEFAULT ''"),
                ("mol_mass", "TEXT DEFAULT ''"),
                ("chemdraw_path", "TEXT DEFAULT ''"),
                ("made_in_experiment_id", "INTEGER DEFAULT NULL"),
                ("inchi", "TEXT DEFAULT ''"),
                ("smiles", "TEXT DEFAULT ''"),
                ("delta_h", "TEXT DEFAULT ''"),
                ("delta_c", "TEXT DEFAULT ''"),
                ("h1_nmr_image", "BLOB"),
                ("c13_nmr_image", "BLOB"),
                ("ms_image", "BLOB"),
                ("exp_vs_obs", "TEXT DEFAULT ''"),
            ]
            for col_name, col_def in columns_to_add:
                if not self._has_column("compounds", col_name):
                    try:
                        cur.execute(f"ALTER TABLE compounds ADD COLUMN {col_name} {col_def};")
                    except Exception:
                        pass

        # Projects: add archived flag
        if self._table_exists("projects") and not self._has_column("projects", "archived"):
            try:
                cur.execute("ALTER TABLE projects ADD COLUMN archived INTEGER DEFAULT 0;")
            except Exception:
                pass

        # References: store attachment type metadata
        if not self._table_exists("refs_meta"):
            try:
                cur.execute("""
                    CREATE TABLE IF NOT EXISTS refs_meta (
                        ref_id INTEGER PRIMARY KEY,
                        attachment_type TEXT DEFAULT '',
                        FOREIGN KEY(ref_id) REFERENCES refs(id) ON DELETE CASCADE
                    );
                    """)
            except Exception:
                pass

        # Progress Reports: add presentation_date column
        if self._table_exists("progress_reports") and not self._has_column("progress_reports", "presentation_date"):
            try:
                cur.execute("ALTER TABLE progress_reports ADD COLUMN presentation_date TEXT DEFAULT '';")
            except Exception:
                pass

        # Progress Reports: add file_name and file_data columns for embedded storage
        if self._table_exists("progress_reports") and not self._has_column("progress_reports", "file_name"):
            try:
                cur.execute("ALTER TABLE progress_reports ADD COLUMN file_name TEXT DEFAULT '';")
            except Exception:
                pass
        if self._table_exists("progress_reports") and not self._has_column("progress_reports", "file_data"):
            try:
                cur.execute("ALTER TABLE progress_reports ADD COLUMN file_data BLOB;")
            except Exception:
                pass

        # TLC Plates: add lane_names column
        if self._table_exists("tlc_plates") and not self._has_column("tlc_plates", "lane_names"):
            try:
                cur.execute("ALTER TABLE tlc_plates ADD COLUMN lane_names TEXT DEFAULT '{}';")
            except Exception:
                pass

        # Enzyme Profiles: add organism column
        if self._table_exists("enzyme_profiles") and not self._has_column("enzyme_profiles", "organism"):
            try:
                cur.execute("ALTER TABLE enzyme_profiles ADD COLUMN organism TEXT DEFAULT '';")
            except Exception:
                pass

        # Enzyme Profiles: add notes column
        if self._table_exists("enzyme_profiles") and not self._has_column("enzyme_profiles", "notes"):
            try:
                cur.execute("ALTER TABLE enzyme_profiles ADD COLUMN notes TEXT DEFAULT '';")
            except Exception:
                pass

        # Rename "Mass Spectra Data" category to "HRMS Data" in raw_files
        if self._table_exists("raw_files"):
            try:
                cur.execute(
                    "UPDATE raw_files SET category='HRMS Data' WHERE category='Mass Spectra Data';"
                )
            except Exception:
                pass
        if self._table_exists("experiment_hidden_raw_sections"):
            try:
                cur.execute(
                    "UPDATE experiment_hidden_raw_sections SET category='HRMS Data' "
                    "WHERE category='Mass Spectra Data';"
                )
            except Exception:
                pass

        self.conn.commit()

    # ---- Projects ----
    def list_projects(self):
        cur = self.conn.cursor()
        try:
            cur.execute("SELECT id, name FROM projects WHERE archived=0 ORDER BY name;")
        except sqlite3.OperationalError:
            try:
                cur.execute("ALTER TABLE projects ADD COLUMN archived INTEGER DEFAULT 0;")
                self.conn.commit()
                cur.execute("SELECT id, name FROM projects WHERE archived=0 ORDER BY name;")
            except Exception:
                cur.execute("SELECT id, name FROM projects ORDER BY name;")
        return cur.fetchall()

    def list_archived_projects(self):
        cur = self.conn.cursor()
        try:
            cur.execute("SELECT id, name FROM projects WHERE archived=1 ORDER BY name;")
            return cur.fetchall()
        except sqlite3.OperationalError:
            return []

    def create_project(self, name: str) -> int:
        cur = self.conn.cursor()
        cur.execute(
            "INSERT INTO projects(name, created_at) VALUES (?, ?);",
            (name.strip(), datetime.now().isoformat(timespec="seconds")),
        )
        self.conn.commit()
        return cur.lastrowid

    def delete_project(self, project_id: int):
        cur = self.conn.cursor()
        cur.execute("DELETE FROM projects WHERE id=?;", (project_id,))
        self.conn.commit()

    def rename_project(self, project_id: int, new_name: str):
        cur = self.conn.cursor()
        cur.execute("UPDATE projects SET name=? WHERE id=?;", (new_name.strip(), project_id))
        self.conn.commit()

    def get_project_notes(self, project_id: int) -> str:
        cur = self.conn.cursor()
        cur.execute("SELECT notes FROM projects WHERE id=?;", (project_id,))
        row = cur.fetchone()
        if row:
            return row["notes"] or ""
        return ""

    def set_project_notes(self, project_id: int, notes: str):
        cur = self.conn.cursor()
        cur.execute("UPDATE projects SET notes=? WHERE id=?;", (notes, project_id))
        self.conn.commit()

    def list_project_publications(self, project_id: int):
        """List all publication files for a project, sorted alphabetically by label."""
        cur = self.conn.cursor()
        cur.execute(
            """SELECT id, label, file_path, created_at
               FROM project_publication_files
               WHERE project_id=?
               ORDER BY label COLLATE NOCASE ASC;""",
            (project_id,),
        )
        return cur.fetchall()

    def add_project_publication(self, project_id: int, label: str, file_path: str) -> int:
        """Add a publication file to a project. Returns the new row id."""
        cur = self.conn.cursor()
        now = datetime.now().isoformat(timespec="seconds")
        cur.execute(
            """INSERT INTO project_publication_files(project_id, label, file_path, created_at)
               VALUES (?, ?, ?, ?);""",
            (project_id, label, file_path, now),
        )
        self.conn.commit()
        return cur.lastrowid

    def delete_project_publication(self, publication_id: int):
        """Delete a publication file entry (does not delete the actual file)."""
        cur = self.conn.cursor()
        cur.execute("DELETE FROM project_publication_files WHERE id=?;", (publication_id,))
        self.conn.commit()

    # ── Project Contents (arbitrary file attachments with descriptions) ──

    def list_project_contents(self, project_id: int):
        """List all content files for a project, sorted alphabetically by label."""
        cur = self.conn.cursor()
        cur.execute(
            """SELECT id, label, description, file_path, created_at
               FROM project_contents
               WHERE project_id=?
               ORDER BY label COLLATE NOCASE ASC;""",
            (project_id,),
        )
        return cur.fetchall()

    def add_project_content(self, project_id: int, label: str, description: str, file_path: str) -> int:
        """Add a content file to a project. Returns the new row id."""
        cur = self.conn.cursor()
        now = datetime.now().isoformat(timespec="seconds")
        cur.execute(
            """INSERT INTO project_contents(project_id, label, description, file_path, created_at)
               VALUES (?, ?, ?, ?, ?);""",
            (project_id, label, description, file_path, now),
        )
        self.conn.commit()
        return cur.lastrowid

    def update_project_content_description(self, content_id: int, description: str):
        """Update the description of a project content entry."""
        cur = self.conn.cursor()
        cur.execute("UPDATE project_contents SET description=? WHERE id=?;", (description, content_id))
        self.conn.commit()

    def delete_project_content(self, content_id: int):
        """Delete a project content entry (does not delete the actual file)."""
        cur = self.conn.cursor()
        cur.execute("DELETE FROM project_contents WHERE id=?;", (content_id,))
        self.conn.commit()

    def archive_project(self, project_id: int):
        cur = self.conn.cursor()
        cur.execute("UPDATE projects SET archived=1 WHERE id=?;", (int(project_id),))
        self.conn.commit()

    def restore_project(self, project_id: int):
        cur = self.conn.cursor()
        cur.execute("UPDATE projects SET archived=0 WHERE id=?;", (int(project_id),))
        self.conn.commit()

    # ---- Experiments ----
    def list_experiments(self, project_id: int, include_deleted: bool, search: str = ""):
        cur = self.conn.cursor()
        where = ["project_id=?"]
        params = [project_id]
        where.append("is_deleted=1" if include_deleted else "is_deleted=0")

        if search.strip():
            s = f"%{search.strip()}%"
            where.append("(title LIKE ? OR procedure LIKE ?)")
            params.extend([s, s])

        cur.execute(
            f"""
            SELECT id, title, is_completed, deleted_at, sort_order
            FROM experiments
            WHERE {" AND ".join(where)}
            ORDER BY sort_order ASC, id ASC;
            """,
            params,
        )
        return cur.fetchall()

    def create_experiment(self, project_id: int, title: str, kind: str = "chemistry") -> int:
        ts = datetime.now().isoformat(timespec="seconds")
        cur = self.conn.cursor()
        cur.execute(
            "SELECT COALESCE(MAX(sort_order), 0) + 1 AS nxt FROM experiments WHERE project_id=?;",
            (project_id,),
        )
        row = cur.fetchone()
        next_order = int(row[0] if row and row[0] is not None else 1)
        cur.execute(
            """
            INSERT INTO experiments(project_id, title, date, sort_order, created_at, updated_at, kind)
            VALUES (?, ?, ?, ?, ?, ?, ?);
            """,
            (project_id, title.strip(), now_iso_date(), next_order, ts, ts, kind),
        )
        self.conn.commit()
        return cur.lastrowid

    def get_experiment(self, experiment_id: int):
        cur = self.conn.cursor()
        cur.execute("SELECT * FROM experiments WHERE id=?;", (experiment_id,))
        return cur.fetchone()

    def list_all_experiments(self):
        cur = self.conn.cursor()
        cur.execute("""
            SELECT e.id, e.title, e.project_id, p.name AS project_name
            FROM experiments e
            JOIN projects p ON e.project_id = p.id
            WHERE e.is_deleted=0
            ORDER BY p.name, e.id DESC;
            """)
        return cur.fetchall()

    def update_experiment(self, experiment_id: int, **fields):
        if not fields:
            return
        fields["updated_at"] = datetime.now().isoformat(timespec="seconds")
        keys = list(fields.keys())
        values = [fields[k] for k in keys]
        set_clause = ", ".join([f"{k}=?" for k in keys])
        cur = self.conn.cursor()
        cur.execute(
            f"UPDATE experiments SET {set_clause} WHERE id=?;", (*values, experiment_id)
        )
        self.conn.commit()

    def move_to_bin(self, experiment_id: int):
        cur = self.conn.cursor()
        cur.execute(
            "UPDATE experiments SET is_deleted=1, deleted_at=? WHERE id=?;",
            (datetime.now().isoformat(timespec="seconds"), experiment_id),
        )
        self.conn.commit()

    def restore_from_bin(self, experiment_id: int):
        cur = self.conn.cursor()
        cur.execute(
            "UPDATE experiments SET is_deleted=0, deleted_at='' WHERE id=?;",
            (experiment_id,),
        )
        self.conn.commit()

    def move_experiment_to_project(self, experiment_id: int, new_project_id: int):
        cur = self.conn.cursor()
        cur.execute(
            "UPDATE experiments SET project_id=? WHERE id=?;",
            (new_project_id, experiment_id),
        )
        self.conn.commit()

    def empty_bin_for_project(self, project_id: int):
        cur = self.conn.cursor()
        cur.execute(
            "DELETE FROM experiments WHERE project_id=? AND is_deleted=1;",
            (project_id,),
        )
        self.conn.commit()

    # ---- Components ----
    def list_components(self, experiment_id: int):
        cur = self.conn.cursor()
        cur.execute(
            """
            SELECT id, compound, mr, density, volume, mass, mmol, equiv, conc, safety, sort_order, manual_entry
            FROM exp_components
            WHERE experiment_id=?
            ORDER BY sort_order, id;
            """,
            (experiment_id,),
        )
        return cur.fetchall()

    def add_component_row(self, experiment_id: int) -> int:
        cur = self.conn.cursor()
        cur.execute(
            "SELECT COALESCE(MAX(sort_order), 0) + 1 AS nxt FROM exp_components WHERE experiment_id=?;",
            (experiment_id,),
        )
        nxt = cur.fetchone()["nxt"]
        cur.execute(
            """
            INSERT INTO exp_components(experiment_id, compound, mr, density, volume, mass, mmol, equiv, conc, safety, sort_order)
            VALUES (?, '', '', '', '', '', '', '', '', '', ?);
            """,
            (experiment_id, nxt),
        )
        self.conn.commit()
        return cur.lastrowid

    def update_component_row(self, row_id: int, **fields):
        if not fields:
            return
        keys = list(fields.keys())
        values = [fields[k] for k in keys]
        set_clause = ", ".join([f"{k}=?" for k in keys])
        cur = self.conn.cursor()
        cur.execute(
            f"UPDATE exp_components SET {set_clause} WHERE id=?;", (*values, row_id)
        )
        self.conn.commit()

    def is_component_manual_entry(self, row_id: int) -> bool:
        """Check if a component row is marked as manual entry (bypass auto-fill)."""
        cur = self.conn.cursor()
        cur.execute("SELECT manual_entry FROM exp_components WHERE id=?;", (row_id,))
        row = cur.fetchone()
        if row:
            return bool(row[0])
        return False

    def delete_component_row(self, row_id: int):
        cur = self.conn.cursor()
        cur.execute("DELETE FROM exp_components WHERE id=?;", (row_id,))
        self.conn.commit()

    def move_component(self, experiment_id: int, row_id: int, direction: str):
        rows = self.list_components(experiment_id)
        idx = None
        for i, r in enumerate(rows):
            if int(r["id"]) == int(row_id):
                idx = i
                break
        if idx is None:
            return
        if direction == "up" and idx == 0:
            return
        if direction == "down" and idx == len(rows) - 1:
            return

        other_idx = idx - 1 if direction == "up" else idx + 1
        a = rows[idx]
        b = rows[other_idx]

        cur = self.conn.cursor()
        cur.execute(
            "UPDATE exp_components SET sort_order=? WHERE id=?;",
            (int(b["sort_order"]), int(a["id"])),
        )
        cur.execute(
            "UPDATE exp_components SET sort_order=? WHERE id=?;",
            (int(a["sort_order"]), int(b["id"])),
        )
        self.conn.commit()

    # ---- Bio Sessions ----
    def list_bio_sessions(self, experiment_id: int):
        cur = self.conn.cursor()
        cur.execute(
            "SELECT * FROM bio_sessions WHERE experiment_id=? ORDER BY sort_order, id;",
            (experiment_id,),
        )
        return cur.fetchall()

    def add_bio_session(self, experiment_id: int, date: str) -> int:
        cur = self.conn.cursor()
        cur.execute(
            "SELECT COALESCE(MAX(sort_order), 0) + 1 AS nxt FROM bio_sessions WHERE experiment_id=?;",
            (experiment_id,),
        )
        nxt = cur.fetchone()["nxt"]
        now = datetime.now().isoformat(timespec="seconds")
        cur.execute(
            """
            INSERT INTO bio_sessions(experiment_id, date, sort_order, created_at, updated_at)
            VALUES (?, ?, ?, ?, ?);
            """,
            (experiment_id, date, nxt, now, now),
        )
        self.conn.commit()
        return cur.lastrowid

    def get_bio_session(self, session_id: int):
        cur = self.conn.cursor()
        cur.execute("SELECT * FROM bio_sessions WHERE id=?;", (session_id,))
        return cur.fetchone()

    def update_bio_session(self, session_id: int, **fields):
        if not fields:
            return
        fields["updated_at"] = datetime.now().isoformat(timespec="seconds")
        keys = list(fields.keys())
        values = [fields[k] for k in keys]
        set_clause = ", ".join([f"{k}=?" for k in keys])
        cur = self.conn.cursor()
        cur.execute(
            f"UPDATE bio_sessions SET {set_clause} WHERE id=?;", (*values, session_id)
        )
        self.conn.commit()

    def delete_bio_session(self, session_id: int):
        cur = self.conn.cursor()
        cur.execute("DELETE FROM bio_sessions WHERE id=?;", (session_id,))
        self.conn.commit()

    # ---- Enzyme Profiles ----

    def list_enzyme_profiles(self, search: str = ""):
        cur = self.conn.cursor()
        if search.strip():
            s = f"%{search.strip()}%"
            cur.execute(
                "SELECT * FROM enzyme_profiles WHERE name LIKE ? ORDER BY name;",
                (s,),
            )
        else:
            cur.execute("SELECT * FROM enzyme_profiles ORDER BY name;")
        return cur.fetchall()

    def get_enzyme_profile(self, profile_id: int):
        cur = self.conn.cursor()
        cur.execute("SELECT * FROM enzyme_profiles WHERE id=?;", (profile_id,))
        return cur.fetchone()

    def get_enzyme_profile_by_name(self, name: str):
        cur = self.conn.cursor()
        cur.execute(
            "SELECT * FROM enzyme_profiles WHERE LOWER(name)=LOWER(?);",
            (name.strip(),),
        )
        return cur.fetchone()

    def get_enzyme_profile_names(self):
        cur = self.conn.cursor()
        cur.execute("SELECT name FROM enzyme_profiles ORDER BY name;")
        return [r["name"] for r in cur.fetchall()]

    def create_enzyme_profile(self, name: str) -> int:
        ts = datetime.now().isoformat(timespec="seconds")
        cur = self.conn.cursor()
        cur.execute(
            """
            INSERT INTO enzyme_profiles(name, created_at, updated_at)
            VALUES (?, ?, ?);
            """,
            (name.strip(), ts, ts),
        )
        self.conn.commit()
        return cur.lastrowid

    def update_enzyme_profile(self, profile_id: int, **fields):
        if not fields:
            return
        fields["updated_at"] = datetime.now().isoformat(timespec="seconds")
        keys = list(fields.keys())
        values = [fields[k] for k in keys]
        set_clause = ", ".join([f"{k}=?" for k in keys])
        cur = self.conn.cursor()
        cur.execute(
            f"UPDATE enzyme_profiles SET {set_clause} WHERE id=?;",
            (*values, profile_id),
        )
        self.conn.commit()

    def delete_enzyme_profile(self, profile_id: int):
        cur = self.conn.cursor()
        cur.execute("DELETE FROM enzyme_profiles WHERE id=?;", (profile_id,))
        self.conn.commit()

    # ---- Cell Lines ----
    def list_cell_lines(self, search: str = ""):
        cur = self.conn.cursor()
        if search.strip():
            s = f"%{search.strip()}%"
            cur.execute(
                "SELECT * FROM cell_lines WHERE name LIKE ? ORDER BY name;",
                (s,),
            )
        else:
            cur.execute("SELECT * FROM cell_lines ORDER BY name;")
        return cur.fetchall()

    def get_cell_line_names(self):
        cur = self.conn.cursor()
        cur.execute("SELECT name FROM cell_lines ORDER BY name;")
        return [r["name"] for r in cur.fetchall()]

    def create_cell_line(self, name: str) -> int:
        ts = datetime.now().isoformat(timespec="seconds")
        cur = self.conn.cursor()
        cur.execute(
            "INSERT INTO cell_lines(name, created_at) VALUES (?, ?);",
            (name.strip(), ts),
        )
        self.conn.commit()
        return cur.lastrowid

    def delete_cell_line(self, cell_line_id: int):
        cur = self.conn.cursor()
        cur.execute("DELETE FROM cell_lines WHERE id=?;", (cell_line_id,))
        self.conn.commit()

    # ---- References ----
    def list_refs(self, experiment_id: int):
        cur = self.conn.cursor()
        cur.execute(
            "SELECT id, citation, file_path FROM refs WHERE experiment_id=? ORDER BY id DESC;",
            (experiment_id,),
        )
        return cur.fetchall()

    def get_ref_attachment_type(self, ref_id: int) -> str:
        cur = self.conn.cursor()
        cur.execute("""
            CREATE TABLE IF NOT EXISTS refs_meta (
                ref_id INTEGER PRIMARY KEY,
                attachment_type TEXT DEFAULT '',
                FOREIGN KEY(ref_id) REFERENCES refs(id) ON DELETE CASCADE
            );
            """)
        cur.execute(
            "SELECT attachment_type FROM refs_meta WHERE ref_id=?;", (int(ref_id),)
        )
        row = cur.fetchone()
        return (row["attachment_type"] if row else "") or ""

    def set_ref_attachment_type(self, ref_id: int, attachment_type: str):
        cur = self.conn.cursor()
        cur.execute("""
            CREATE TABLE IF NOT EXISTS refs_meta (
                ref_id INTEGER PRIMARY KEY,
                attachment_type TEXT DEFAULT '',
                FOREIGN KEY(ref_id) REFERENCES refs(id) ON DELETE CASCADE
            );
            """)
        cur.execute(
            """INSERT INTO refs_meta(ref_id, attachment_type) VALUES (?, ?)
            ON CONFLICT(ref_id) DO UPDATE SET attachment_type=excluded.attachment_type;""",
            (int(ref_id), attachment_type or ""),
        )
        self.conn.commit()

    def update_ref_citation(self, ref_id: int, citation: str):
        cur = self.conn.cursor()
        cur.execute("UPDATE refs SET citation=? WHERE id=?;", (citation or "", int(ref_id)))
        self.conn.commit()

    def update_ref_file_path(self, ref_id: int, file_path: str):
        cur = self.conn.cursor()
        cur.execute("UPDATE refs SET file_path=? WHERE id=?;", (file_path or "", int(ref_id)))
        self.conn.commit()

    def add_ref(self, experiment_id: int, citation: str) -> int:
        cur = self.conn.cursor()
        cur.execute(
            "INSERT INTO refs(experiment_id, citation, file_path, created_at) VALUES (?, ?, '', ?);",
            (experiment_id, (citation or "").strip(), datetime.now().isoformat(timespec="seconds")),
        )
        self.conn.commit()
        return cur.lastrowid

    def add_ref_attachment_only(self, experiment_id: int, file_path: str) -> int:
        cur = self.conn.cursor()
        cur.execute(
            "INSERT INTO refs(experiment_id, citation, file_path, created_at) VALUES (?, '', ?, ?);",
            (experiment_id, file_path, datetime.now().isoformat(timespec="seconds")),
        )
        self.conn.commit()
        return cur.lastrowid

    def update_ref(self, ref_id: int, **fields):
        if not fields:
            return
        keys = list(fields.keys())
        values = [fields[k] for k in keys]
        set_clause = ", ".join([f"{k}=?" for k in keys])
        cur = self.conn.cursor()
        cur.execute(f"UPDATE refs SET {set_clause} WHERE id=?;", (*values, ref_id))
        self.conn.commit()

    def delete_ref(self, ref_id: int):
        cur = self.conn.cursor()
        cur.execute("DELETE FROM refs WHERE id=?;", (ref_id,))
        self.conn.commit()

    # ---- Raw Files ----
    def list_raw_files(self, experiment_id: int, category: str):
        cur = self.conn.cursor()
        cur.execute(
            """
            SELECT r.id, r.label, r.file_path, COALESCE(m.file_kind, '') AS file_kind
            FROM raw_files r
            LEFT JOIN raw_file_meta m ON m.raw_file_id = r.id
            WHERE r.experiment_id=? AND r.category=?
            ORDER BY r.id DESC;
            """,
            (experiment_id, category),
        )
        return cur.fetchall()

    def add_raw_file(self, experiment_id: int, category: str, label: str, file_path: str) -> int:
        cur = self.conn.cursor()
        cur.execute(
            """
            INSERT INTO raw_files(experiment_id, category, label, file_path, created_at)
            VALUES (?, ?, ?, ?, ?);
            """,
            (experiment_id, category, label, file_path, datetime.now().isoformat(timespec="seconds")),
        )
        self.conn.commit()
        return cur.lastrowid

    def delete_raw_file(self, raw_file_id: int):
        cur = self.conn.cursor()
        cur.execute("DELETE FROM raw_files WHERE id=?;", (raw_file_id,))
        self.conn.commit()

    def update_raw_file_kind(self, raw_file_id: int, file_kind: str):
        cur = self.conn.cursor()
        cur.execute(
            "INSERT OR REPLACE INTO raw_file_meta(raw_file_id, file_kind) VALUES (?, ?);",
            (raw_file_id, file_kind),
        )
        self.conn.commit()

    def get_hidden_raw_sections(self, experiment_id: int):
        cur = self.conn.cursor()
        cur.execute(
            "SELECT category FROM experiment_hidden_raw_sections WHERE experiment_id=?;",
            (experiment_id,),
        )
        return {r["category"] if hasattr(r, "keys") else r[0] for r in cur.fetchall()}

    def hide_raw_section(self, experiment_id: int, category: str):
        cur = self.conn.cursor()
        cur.execute(
            "INSERT OR IGNORE INTO experiment_hidden_raw_sections(experiment_id, category) VALUES (?, ?);",
            (experiment_id, category),
        )
        self.conn.commit()

    def show_all_raw_sections(self, experiment_id: int):
        cur = self.conn.cursor()
        cur.execute(
            "DELETE FROM experiment_hidden_raw_sections WHERE experiment_id=?;",
            (experiment_id,),
        )
        self.conn.commit()

    def get_hidden_compound_raw_sections(self, compound_id: int):
        cur = self.conn.cursor()
        cur.execute(
            "SELECT category FROM compound_hidden_raw_sections WHERE compound_id=?;",
            (compound_id,),
        )
        return {r["category"] if hasattr(r, "keys") else r[0] for r in cur.fetchall()}

    def hide_compound_raw_section(self, compound_id: int, category: str):
        cur = self.conn.cursor()
        cur.execute(
            "INSERT OR IGNORE INTO compound_hidden_raw_sections(compound_id, category) VALUES (?, ?);",
            (compound_id, category),
        )
        self.conn.commit()

    def show_all_compound_raw_sections(self, compound_id: int):
        cur = self.conn.cursor()
        cur.execute(
            "DELETE FROM compound_hidden_raw_sections WHERE compound_id=?;",
            (compound_id,),
        )
        self.conn.commit()

    # ---- Reagents ----
    def list_reagents(self, search: str = ""):
        cur = self.conn.cursor()
        if search.strip():
            s = f"%{search.strip()}%"
            cur.execute(
                """
                SELECT id, name, aliases, mw, density, cas, toxicity, msds_path
                FROM reagents
                WHERE name LIKE ? OR aliases LIKE ? OR cas LIKE ? OR toxicity LIKE ?
                ORDER BY name;
                """,
                (s, s, s, s),
            )
        else:
            cur.execute("""
                SELECT id, name, aliases, mw, density, cas, toxicity, msds_path
                FROM reagents
                ORDER BY name;
                """)
        return cur.fetchall()

    def get_reagent(self, reagent_id: int):
        cur = self.conn.cursor()
        cur.execute("SELECT * FROM reagents WHERE id=?;", (reagent_id,))
        return cur.fetchone()

    def get_reagent_by_name_exact(self, name: str):
        cur = self.conn.cursor()
        cur.execute("SELECT * FROM reagents WHERE LOWER(name)=LOWER(?);", (name.strip(),))
        return cur.fetchone()

    def get_reagent_names(self):
        cur = self.conn.cursor()
        cur.execute("SELECT name FROM reagents ORDER BY name;")
        return [r["name"] for r in cur.fetchall()]

    def create_reagent(self, name: str) -> int:
        ts = datetime.now().isoformat(timespec="seconds")
        cur = self.conn.cursor()
        cur.execute(
            """
            INSERT INTO reagents(name, aliases, mw, density, cas, toxicity, msds_path, created_at, updated_at)
            VALUES (?, '', '', '', '', '', '', ?, ?);
            """,
            (name.strip(), ts, ts),
        )
        self.conn.commit()
        return cur.lastrowid

    def update_reagent(self, reagent_id: int, **fields):
        if not fields:
            return
        fields["updated_at"] = datetime.now().isoformat(timespec="seconds")
        keys = list(fields.keys())
        values = [fields[k] for k in keys]
        set_clause = ", ".join([f"{k}=?" for k in keys])
        cur = self.conn.cursor()
        cur.execute(
            f"UPDATE reagents SET {set_clause} WHERE id=?;", (*values, reagent_id)
        )
        self.conn.commit()

    def delete_reagent(self, reagent_id: int):
        cur = self.conn.cursor()
        cur.execute("DELETE FROM reagents WHERE id=?;", (reagent_id,))
        self.conn.commit()

    # ---- Vector Maps ----
    def list_vector_maps(self, search: str = ""):
        cur = self.conn.cursor()
        if search:
            like = f"%{search}%"
            cur.execute(
                "SELECT * FROM vector_maps WHERE name LIKE ? OR description LIKE ? ORDER BY name;",
                (like, like),
            )
        else:
            cur.execute("SELECT * FROM vector_maps ORDER BY name;")
        return cur.fetchall()

    def get_vector_map(self, vector_map_id: int):
        cur = self.conn.cursor()
        cur.execute("SELECT * FROM vector_maps WHERE id=?;", (vector_map_id,))
        return cur.fetchone()

    def get_vector_map_by_name(self, name: str):
        cur = self.conn.cursor()
        cur.execute("SELECT * FROM vector_maps WHERE LOWER(name) = LOWER(?);", (name.strip(),))
        return cur.fetchone()

    def create_vector_map(self, name: str) -> int:
        ts = datetime.now().isoformat(timespec="seconds")
        cur = self.conn.cursor()
        cur.execute(
            "INSERT INTO vector_maps(name, image_path, description, created_at, updated_at) VALUES (?, '', '', ?, ?);",
            (name.strip(), ts, ts),
        )
        self.conn.commit()
        return cur.lastrowid

    def update_vector_map(self, vector_map_id: int, **fields):
        if not fields:
            return
        fields["updated_at"] = datetime.now().isoformat(timespec="seconds")
        keys = list(fields.keys())
        values = [fields[k] for k in keys]
        set_clause = ", ".join([f"{k}=?" for k in keys])
        cur = self.conn.cursor()
        cur.execute(
            f"UPDATE vector_maps SET {set_clause} WHERE id=?;", (*values, vector_map_id)
        )
        self.conn.commit()

    def delete_vector_map(self, vector_map_id: int):
        cur = self.conn.cursor()
        cur.execute("DELETE FROM vector_maps WHERE id=?;", (vector_map_id,))
        self.conn.commit()

    def get_vector_map_names(self):
        cur = self.conn.cursor()
        cur.execute("SELECT name FROM vector_maps ORDER BY name;")
        return [r["name"] for r in cur.fetchall()]

    # ---- Compounds ----
    def _next_compound_number(self) -> int:
        cur = self.conn.cursor()
        cur.execute("SELECT COALESCE(MAX(number), 0) AS m FROM compounds;")
        return int(cur.fetchone()["m"]) + 1

    def create_compound(self) -> int:
        ts = datetime.now().isoformat(timespec="seconds")
        num = self._next_compound_number()
        name = f"Compound {num:03d}"
        cur = self.conn.cursor()
        cur.execute(
            """
            INSERT INTO compounds(number, name, formula, mol_mass, structure_path, experimental, created_at, updated_at)
            VALUES (?, ?, '', '', '', '', ?, ?);
            """,
            (num, name, ts, ts),
        )
        self.conn.commit()
        return cur.lastrowid

    def delete_compound(self, compound_id: int):
        cur = self.conn.cursor()
        cur.execute("DELETE FROM compounds WHERE id=?;", (compound_id,))
        self.conn.commit()

    def get_compound(self, compound_id: int):
        cur = self.conn.cursor()
        cur.execute("SELECT * FROM compounds WHERE id=?;", (compound_id,))
        return cur.fetchone()

    def update_compound(self, compound_id: int, **fields):
        if not fields:
            return
        fields["updated_at"] = datetime.now().isoformat(timespec="seconds")
        keys = list(fields.keys())
        values = [fields[k] for k in keys]
        set_clause = ", ".join([f"{k}=?" for k in keys])
        cur = self.conn.cursor()
        cur.execute(
            f"UPDATE compounds SET {set_clause} WHERE id=?;", (*values, compound_id)
        )
        self.conn.commit()

    def list_compounds(self, search: str = ""):
        cur = self.conn.cursor()
        cur.execute("""
            SELECT id, number, name, formula, mol_mass
            FROM compounds
            ORDER BY number DESC;
            """)
        rows = cur.fetchall()
        q = (search or "").strip()
        if not q:
            return rows

        qn = q.lower()
        qnum = extract_first_number(q)
        formula_like = is_formula_like(q)

        out = []
        for r in rows:
            name = (r["name"] or "").lower()
            formula = (r["formula"] or "").lower()
            mm_txt = r["mol_mass"] or ""
            mm_val = extract_first_number(mm_txt)

            hit = False
            if qn in name:
                hit = True
            if not hit and formula_like and qn in formula:
                hit = True
            if not hit and qnum is not None and mm_val is not None:
                if abs(mm_val - qnum) <= 0.5:
                    hit = True
            if hit:
                out.append(r)
        return out

    def list_compound_attachments(self, compound_id: int, category: str | None = None):
        cur = self.conn.cursor()
        base_sql = """
            SELECT a.id,
                   a.label,
                   a.file_path,
                   COALESCE(m.attachment_type, '') AS attachment_type,
                   a.category
            FROM compound_attachments a
            LEFT JOIN compound_attachment_meta m ON m.attachment_id = a.id
            WHERE a.compound_id=?
        """
        params = [int(compound_id)]
        if category is not None:
            base_sql += " AND a.category=?"
            params.append(category)
        base_sql += " ORDER BY a.id DESC;"
        cur.execute(base_sql, params)
        return cur.fetchall()

    def get_compound_attachment_type(self, attachment_id: int) -> str:
        cur = self.conn.cursor()
        cur.execute(
            "SELECT attachment_type FROM compound_attachment_meta WHERE attachment_id=?;",
            (int(attachment_id),),
        )
        row = cur.fetchone()
        return (row["attachment_type"] if row else "") or ""

    def set_compound_attachment_type(self, attachment_id: int, attachment_type: str):
        cur = self.conn.cursor()
        cur.execute(
            "INSERT INTO compound_attachment_meta(attachment_id, attachment_type) VALUES (?, ?) "
            "ON CONFLICT(attachment_id) DO UPDATE SET attachment_type=excluded.attachment_type;",
            (int(attachment_id), attachment_type or ""),
        )
        self.conn.commit()

    def add_compound_attachment(self, compound_id: int, category: str, label: str, file_path: str) -> int:
        cur = self.conn.cursor()
        cur.execute(
            """
            INSERT INTO compound_attachments(compound_id, category, label, file_path, created_at)
            VALUES (?, ?, ?, ?, ?);
            """,
            (compound_id, category, label, file_path, datetime.now().isoformat(timespec="seconds")),
        )
        self.conn.commit()
        return cur.lastrowid

    def delete_compound_attachment(self, attachment_id: int):
        cur = self.conn.cursor()
        cur.execute("DELETE FROM compound_attachments WHERE id=?;", (attachment_id,))
        self.conn.commit()

    def update_compound_attachment_type(self, attachment_id: int, attachment_type: str):
        cur = self.conn.cursor()
        cur.execute(
            "INSERT OR REPLACE INTO compound_attachment_meta(attachment_id, attachment_type) VALUES (?, ?);",
            (attachment_id, attachment_type),
        )
        self.conn.commit()

    # ---- TLC Plates ----
    def list_tlc_plates(self, experiment_id: int):
        """List all TLC plates for an experiment, ordered by sort_order."""
        cur = self.conn.cursor()
        cur.execute(
            """SELECT id, name, lane_count, lane_names, sort_order, created_at
               FROM tlc_plates
               WHERE experiment_id=?
               ORDER BY sort_order, id;""",
            (experiment_id,),
        )
        return cur.fetchall()

    def get_tlc_plate(self, plate_id: int):
        """Get a single TLC plate by ID."""
        cur = self.conn.cursor()
        cur.execute("SELECT * FROM tlc_plates WHERE id=?;", (plate_id,))
        return cur.fetchone()

    def add_tlc_plate(self, experiment_id: int, name: str = "Plate 1", lane_count: int = 3,
                      lane_names: str = "{}") -> int:
        """Add a new TLC plate to an experiment. Returns the new plate ID.

        lane_names should be a JSON string like '{"1": "SM", "2": "Prod"}'.
        """
        cur = self.conn.cursor()
        cur.execute(
            "SELECT COALESCE(MAX(sort_order), 0) + 1 AS nxt FROM tlc_plates WHERE experiment_id=?;",
            (experiment_id,),
        )
        row = cur.fetchone()
        next_order = int(row[0] if row and row[0] is not None else 1)
        cur.execute(
            """INSERT INTO tlc_plates(experiment_id, name, lane_count, lane_names, sort_order, created_at)
               VALUES (?, ?, ?, ?, ?, ?);""",
            (experiment_id, name, lane_count, lane_names, next_order, datetime.now().isoformat(timespec="seconds")),
        )
        self.conn.commit()
        return cur.lastrowid

    def update_tlc_plate(self, plate_id: int, **fields):
        """Update a TLC plate's fields (name, lane_count, etc.)."""
        if not fields:
            return
        keys = list(fields.keys())
        values = [fields[k] for k in keys]
        set_clause = ", ".join([f"{k}=?" for k in keys])
        cur = self.conn.cursor()
        cur.execute(f"UPDATE tlc_plates SET {set_clause} WHERE id=?;", (*values, plate_id))
        self.conn.commit()

    def delete_tlc_plate(self, plate_id: int):
        """Delete a TLC plate and all its spots (via CASCADE)."""
        cur = self.conn.cursor()
        cur.execute("DELETE FROM tlc_plates WHERE id=?;", (plate_id,))
        self.conn.commit()

    # ---- TLC Spots ----
    def list_tlc_spots(self, plate_id: int):
        """List all spots on a TLC plate."""
        cur = self.conn.cursor()
        cur.execute(
            """SELECT id, lane_number, rf_value, color, label, created_at
               FROM tlc_spots
               WHERE plate_id=?
               ORDER BY lane_number, rf_value DESC;""",
            (plate_id,),
        )
        return cur.fetchall()

    def get_tlc_spot(self, spot_id: int):
        """Get a single TLC spot by ID."""
        cur = self.conn.cursor()
        cur.execute("SELECT * FROM tlc_spots WHERE id=?;", (spot_id,))
        return cur.fetchone()

    def add_tlc_spot(self, plate_id: int, lane_number: int, rf_value: float,
                     color: str = "#000000", label: str = "") -> int:
        """Add a spot to a TLC plate. Returns the new spot ID."""
        cur = self.conn.cursor()
        cur.execute(
            """INSERT INTO tlc_spots(plate_id, lane_number, rf_value, color, label, created_at)
               VALUES (?, ?, ?, ?, ?, ?);""",
            (plate_id, lane_number, rf_value, color, label,
             datetime.now().isoformat(timespec="seconds")),
        )
        self.conn.commit()
        return cur.lastrowid

    def update_tlc_spot(self, spot_id: int, **fields):
        """Update a TLC spot's fields (lane_number, rf_value, color, label)."""
        if not fields:
            return
        keys = list(fields.keys())
        values = [fields[k] for k in keys]
        set_clause = ", ".join([f"{k}=?" for k in keys])
        cur = self.conn.cursor()
        cur.execute(f"UPDATE tlc_spots SET {set_clause} WHERE id=?;", (*values, spot_id))
        self.conn.commit()

    def delete_tlc_spot(self, spot_id: int):
        """Delete a TLC spot."""
        cur = self.conn.cursor()
        cur.execute("DELETE FROM tlc_spots WHERE id=?;", (spot_id,))
        self.conn.commit()

    # ---- Progress Reports ----
    def list_progress_reports(self, descending: bool = True):
        """List all progress reports ordered by presentation date.

        Args:
            descending: If True (default), newest first. If False, oldest first.
        """
        cur = self.conn.cursor()
        order = "DESC" if descending else "ASC"
        cur.execute(
            f"""SELECT id, title, file_path, file_name, description, presentation_date, created_at
               FROM progress_reports
               ORDER BY presentation_date {order}, created_at {order};"""
        )
        return cur.fetchall()

    def get_progress_report(self, report_id: int):
        """Get a single progress report by ID (excludes file_data for efficiency)."""
        cur = self.conn.cursor()
        cur.execute(
            """SELECT id, title, file_path, file_name, description, presentation_date, created_at
               FROM progress_reports WHERE id=?;""",
            (report_id,)
        )
        return cur.fetchone()

    def get_progress_report_file(self, report_id: int):
        """Get the file data and name for a progress report."""
        cur = self.conn.cursor()
        cur.execute("SELECT file_name, file_data FROM progress_reports WHERE id=?;", (report_id,))
        return cur.fetchone()

    def add_progress_report(self, title: str, file_path: str = "", description: str = "",
                            presentation_date: str = "", file_name: str = "",
                            file_data: bytes = None) -> int:
        """Add a new progress report. Returns the new report ID.

        file_data: The binary content of the file to store in the database.
        file_name: The original filename (for display and extension detection).
        file_path: Legacy field, can be empty when file_data is provided.
        """
        cur = self.conn.cursor()
        cur.execute(
            """INSERT INTO progress_reports(title, file_path, file_name, file_data,
                                            description, presentation_date, created_at)
               VALUES (?, ?, ?, ?, ?, ?, ?);""",
            (title, file_path, file_name, file_data, description, presentation_date,
             datetime.now().isoformat(timespec="seconds")),
        )
        self.conn.commit()
        return cur.lastrowid

    def update_progress_report(self, report_id: int, **fields):
        """Update a progress report's fields (title, file_path, description, presentation_date)."""
        if not fields:
            return
        keys = list(fields.keys())
        values = [fields[k] for k in keys]
        set_clause = ", ".join([f"{k}=?" for k in keys])
        cur = self.conn.cursor()
        cur.execute(f"UPDATE progress_reports SET {set_clause} WHERE id=?;", (*values, report_id))
        self.conn.commit()

    def delete_progress_report(self, report_id: int):
        """Delete a progress report and its slides."""
        cur = self.conn.cursor()
        # Delete associated slides first
        cur.execute("DELETE FROM progress_report_slides WHERE report_id=?;", (report_id,))
        cur.execute("DELETE FROM progress_reports WHERE id=?;", (report_id,))
        self.conn.commit()

    # ---- Progress Report Slides ----
    def add_report_slide(self, report_id: int, image_data: bytes) -> int:
        """Add a slide image to a progress report. Returns the new slide ID."""
        cur = self.conn.cursor()
        # Get the next slide order
        cur.execute(
            "SELECT COALESCE(MAX(slide_order), -1) + 1 FROM progress_report_slides WHERE report_id=?;",
            (report_id,)
        )
        next_order = cur.fetchone()[0]
        cur.execute(
            """INSERT INTO progress_report_slides(report_id, slide_order, image_data, created_at)
               VALUES (?, ?, ?, ?);""",
            (report_id, next_order, image_data, datetime.now().isoformat(timespec="seconds"))
        )
        self.conn.commit()
        return cur.lastrowid

    def get_report_slides(self, report_id: int):
        """Get all slides for a progress report, ordered by slide_order."""
        cur = self.conn.cursor()
        cur.execute(
            """SELECT id, slide_order, image_data FROM progress_report_slides
               WHERE report_id=? ORDER BY slide_order;""",
            (report_id,)
        )
        return cur.fetchall()

    def get_report_slide(self, slide_id: int):
        """Get a single slide by ID."""
        cur = self.conn.cursor()
        cur.execute(
            "SELECT id, report_id, slide_order, image_data FROM progress_report_slides WHERE id=?;",
            (slide_id,)
        )
        return cur.fetchone()

    def delete_report_slide(self, slide_id: int):
        """Delete a slide image."""
        cur = self.conn.cursor()
        cur.execute("DELETE FROM progress_report_slides WHERE id=?;", (slide_id,))
        self.conn.commit()

    def reorder_report_slides(self, report_id: int, slide_ids: list):
        """Reorder slides for a report. slide_ids should be in the desired order."""
        cur = self.conn.cursor()
        for order, slide_id in enumerate(slide_ids):
            cur.execute(
                "UPDATE progress_report_slides SET slide_order=? WHERE id=? AND report_id=?;",
                (order, slide_id, report_id)
            )
        self.conn.commit()

    # ========== Password / Authentication ==========
    def has_password(self) -> bool:
        """Check if a password has been set for the journal."""
        cur = self.conn.cursor()
        cur.execute("SELECT COUNT(*) as c FROM journal_auth WHERE id=1;")
        return cur.fetchone()["c"] > 0

    def set_password(self, password: str):
        """Set or update the journal password."""
        import hashlib
        import os

        # Generate a random salt
        salt = os.urandom(32).hex()

        # Hash the password with PBKDF2
        password_hash = hashlib.pbkdf2_hmac(
            'sha256',
            password.encode('utf-8'),
            bytes.fromhex(salt),
            100000  # iterations
        ).hex()

        cur = self.conn.cursor()
        now = datetime.now().isoformat(timespec="seconds")

        # Check if password exists
        if self.has_password():
            cur.execute(
                "UPDATE journal_auth SET password_hash=?, salt=?, updated_at=? WHERE id=1;",
                (password_hash, salt, now)
            )
        else:
            cur.execute(
                "INSERT INTO journal_auth (id, password_hash, salt, created_at, updated_at) VALUES (1, ?, ?, ?, ?);",
                (password_hash, salt, now, now)
            )
        self.conn.commit()

    def verify_password(self, password: str) -> bool:
        """Verify if the provided password is correct."""
        import hashlib

        if not self.has_password():
            return True  # No password set, allow access

        cur = self.conn.cursor()
        cur.execute("SELECT password_hash, salt FROM journal_auth WHERE id=1;")
        row = cur.fetchone()

        if not row:
            return True  # No password set

        stored_hash = row["password_hash"]
        salt = row["salt"]

        # Hash the provided password with the stored salt
        password_hash = hashlib.pbkdf2_hmac(
            'sha256',
            password.encode('utf-8'),
            bytes.fromhex(salt),
            100000
        ).hex()

        return password_hash == stored_hash

    def reset_journal(self):
        """Delete all journal data and reset to initial state."""
        cur = self.conn.cursor()

        # Delete all data from all tables
        tables = [
            "progress_report_slides",
            "progress_reports",
            "tlc_spots",
            "tlc_plates",
            "project_publication_files",
            "vector_maps",
            "compound_attachment_meta",
            "compound_attachments",
            "compounds",
            "reagents",
            "compound_hidden_raw_sections",
            "experiment_hidden_raw_sections",
            "raw_file_meta",
            "raw_files",
            "exp_components",
            "refs",
            "experiments",
            "projects",
            "security_questions",
            "journal_auth"
        ]

        for table in tables:
            cur.execute(f"DELETE FROM {table};")

        self.conn.commit()

        # Create default project
        self.create_project("Project A")

    # ========== Security Questions ==========
    def has_security_questions(self) -> bool:
        """Check if security questions have been set."""
        cur = self.conn.cursor()
        cur.execute("SELECT COUNT(*) as c FROM security_questions;")
        return cur.fetchone()["c"] >= 2

    def set_security_questions(self, questions_and_answers: list):
        """
        Set security questions and answers.
        questions_and_answers should be a list of tuples: [(question1, answer1), (question2, answer2)]
        """
        import hashlib
        import os

        cur = self.conn.cursor()

        # Clear existing questions
        cur.execute("DELETE FROM security_questions;")

        # Add new questions
        for question, answer in questions_and_answers:
            # Generate salt and hash for the answer (case-insensitive)
            salt = os.urandom(32).hex()
            answer_lower = answer.lower().strip()
            answer_hash = hashlib.pbkdf2_hmac(
                'sha256',
                answer_lower.encode('utf-8'),
                bytes.fromhex(salt),
                100000
            ).hex()

            cur.execute(
                "INSERT INTO security_questions (question_text, answer_hash, answer_salt, created_at) VALUES (?, ?, ?, ?);",
                (question, answer_hash, salt, datetime.now().isoformat(timespec="seconds"))
            )

        self.conn.commit()

    def get_security_questions(self):
        """Get all security questions (without answers)."""
        cur = self.conn.cursor()
        cur.execute("SELECT id, question_text FROM security_questions ORDER BY id;")
        return cur.fetchall()

    def verify_security_answers(self, answers: list) -> bool:
        """
        Verify security question answers (case-insensitive).
        answers should be a list of tuples: [(question_id, answer), ...]
        """
        import hashlib

        cur = self.conn.cursor()

        for question_id, answer in answers:
            cur.execute(
                "SELECT answer_hash, answer_salt FROM security_questions WHERE id=?;",
                (question_id,)
            )
            row = cur.fetchone()

            if not row:
                return False

            stored_hash = row["answer_hash"]
            salt = row["answer_salt"]

            # Hash the provided answer (case-insensitive)
            answer_lower = answer.lower().strip()
            answer_hash = hashlib.pbkdf2_hmac(
                'sha256',
                answer_lower.encode('utf-8'),
                bytes.fromhex(salt),
                100000
            ).hex()

            if answer_hash != stored_hash:
                return False

        return True

