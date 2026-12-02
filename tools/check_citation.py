"""Validate the citation against the fixed official CFF 1.2.0 schema."""
import hashlib
import json
from pathlib import Path
import sys
import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
payload = Path(sys.argv[1]).read_bytes()
if hashlib.sha256(payload).hexdigest() != "0b8d22140da702d766df318dcff3a91af2f39521298dcf36d76315fd99cc169b":
    raise ValueError("Unexpected CFF 1.2.0 schema bytes")
schema = json.loads(payload)
document = yaml.safe_load((ROOT / "CITATION.cff").read_text(encoding="utf-8"))
jsonschema.validate(document, schema)
print("PASS: CITATION.cff satisfies the official CFF 1.2.0 schema")
