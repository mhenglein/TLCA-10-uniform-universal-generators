"""Create the source distribution from this checkout with stable order and dates."""
from pathlib import Path
from zipfile import ZipFile, ZipInfo

root = Path(__file__).resolve().parent.parent
sources = sorted(root.glob("*/*.tex"))
support = ["LICENSE", "CITATION.cff", "papers/README.md", "papers/build.sh",
           "papers/package.py", "papers/tlca.sty", "papers/references.bib"]
files = [path.relative_to(root).as_posix() for path in sources] + support
with ZipFile(root / "papers/tlca-10-sources.zip", "w") as archive:
    for path in sorted(files):
        item = ZipInfo("tlca-10/" + path, date_time=(2026, 12, 13, 0, 0, 0))
        item.create_system = 3
        item.external_attr = (0o100755 if path == "papers/build.sh" else 0o100644) << 16
        archive.writestr(item, (root / path).read_bytes())
print(f"Packaged {len(sources)} manuscripts and {len(support)} supporting files.")
