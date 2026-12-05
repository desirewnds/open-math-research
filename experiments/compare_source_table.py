"""Compare against the typeset numbers in the publisher's PDF. Needs pypdf."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import re

from pypdf import PdfReader

ROOT = Path(__file__).resolve().parent.parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("pdf", type=Path, help="publisher PDF for Hindman and Phulara (2013)")
provided = parser.parse_args().pdf
print("Input PDF SHA-256:", hashlib.sha256(provided.read_bytes()).hexdigest())
reader = PdfReader(provided)
if len(reader.pages) != 13:
    raise ValueError("Expected the 13-page Hindman and Phulara article")
page = reader.pages[3]
text = page.extract_text(extraction_mode="layout")
if not re.search(r"84\s+Neil Hindman and Dev Phulara", text) or "Table 3: Values of SP2(a,2)" not in text:
    raise ValueError("Unexpected article, page or table heading")
printed = {}
for line in text.splitlines():
    row = re.match(r"^\s*(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)", line)
    if row:
        values = [int(x) for x in row.groups()]
        for a, threshold in zip(values[::2], values[1::2]):
            if a in printed:
                raise ValueError(f"Repeated parameter in Table 3: {a}")
            printed[a] = threshold
if sorted(printed) != list(range(1, 106)):
    raise ValueError("unexpected structure in Table 3")
# The publisher personalizes PDF wrappers. Identify the mathematical input by every printed cell.
canonical = "".join(f"{a},{n}\n" for a, n in sorted(printed.items())).encode("ascii")
table_digest = hashlib.sha256(canonical).hexdigest()
if table_digest != "1711f3a238d9a3a4f59a8d9bb760fe5ea339a65692ff8c812042f587a3aa6375":
    raise ValueError(f"Table 3 differs from the recorded publisher edition: {table_digest}")
print("Table 3 SHA-256:", table_digest)
experiments = ROOT / "experiments"
cutoffs = {r["a"]: r["N"] for r in json.loads((experiments / "certificates.json").read_text())}
with (experiments / "component-values.csv").open(encoding="ascii", newline="") as stream:
    for row in csv.DictReader(stream):
        a, n = int(row["a"]), int(row["threshold"])
        if a in cutoffs and n != cutoffs[a]:
            raise ValueError(f"formula and graph disagree at a={a}")
        cutoffs[a] = n
print("a,printed_threshold,computed_threshold")
differences = 0
for a, original in sorted(printed.items()):
    if original != cutoffs[a]:
        print(f"{a},{original},{cutoffs[a]}")
        differences += 1
print(f"Compared {len(printed)} rows: {len(printed)-differences} agree, {differences} differ.")

expected = {53: (210675, 219102), 54: (215784, 224532)}
actual = {a: (value, cutoffs[a]) for a, value in printed.items() if value != cutoffs[a]}
if actual != expected:
    raise ValueError(f"Unexpected table differences: {actual}")
