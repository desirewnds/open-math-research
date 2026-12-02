"""Build the checked mathematics from source with the pinned Lean distribution."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, help="directory containing lean and lake")
    args = parser.parse_args()
    env = os.environ.copy()
    if args.bin:
        env["PATH"] = str(args.bin.resolve()) + os.pathsep + env["PATH"]
    env.pop("LEAN_PATH", None)
    lake = shutil.which("lake", path=env["PATH"])
    lean = shutil.which("lean", path=env["PATH"])
    if not lake or not lean:
        parser.error("Install the toolchain named in lean/lean-toolchain, or pass --bin.")
    version = subprocess.check_output([lean, "--version"], cwd=LEAN, env=env, text=True).strip()
    pin = (LEAN / "lean-toolchain").read_text().strip().split(":v")[-1]
    if f"version {pin}," not in version:
        raise ValueError(f"Expected Lean {pin}, found {version}")
    print(version, flush=True)

    sources = sorted(LEAN.glob("*.lean"))
    expected = {}
    for source in sources:
        for line_number, line in enumerate(source.read_text(encoding="utf-8-sig").splitlines(), 1):
            if match := re.match(r"^#print axioms (\S+)\s*$", line):
                expected[source.name, line_number] = match[1]
            if re.search(r"\b(?:sorry|admit|native_decide|axiom)\b", line):
                raise ValueError(f"Review forbidden proof escape at {source.name}:{line_number}")
    if not expected:
        raise ValueError("Missing axiom audit")
    registered = {
        (module, name)
        for path in (ROOT / "topics").glob("*/results.json")
        for row in json.loads(path.read_text(encoding="utf-8"))
        for module, name in row["lean"]
    }
    with tempfile.TemporaryDirectory(prefix="math-lean-") as tmp:
        for source in [*sources, LEAN / "lakefile.toml", LEAN / "lake-manifest.json", LEAN / "lean-toolchain"]:
            shutil.copyfile(source, Path(tmp) / source.name)
        run = subprocess.run([lake, "-v", "build"], cwd=tmp, env=env, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
        if run.returncode:
            raise RuntimeError(run.stdout)
        imports = ["import " + mod for mod in sorted({mod for mod, _ in registered})]
        checks = ["#print axioms " + name for _, name in sorted(registered)]
        audit = Path(tmp) / "EditionAudit.lean"
        audit.write_text("\n".join([*imports, "", *checks, ""]), encoding="utf-8")
        edition = subprocess.run([lake, "env", "lean", "--trust=0", audit.name], cwd=tmp, env=env,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
        if edition.returncode:
            raise RuntimeError(edition.stdout)
    if "--trust=0" not in run.stdout:
        raise ValueError("Missing kernel trust flag in actual build")
    pattern = re.compile(r"(?m)^info: .*?([A-Za-z0-9_]+\.lean):(\d+):\d+: '([^'\n]+)' "
                         r"(?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
    audited = {}
    used = set()
    for filename, line, name, axioms in pattern.findall(run.stdout):
        key = filename, int(line)
        if key not in expected:
            continue
        if name != expected[key] and not name.endswith("." + expected[key]):
            raise ValueError(f"Unexpected declaration at {key}: {name}")
        dependencies = {entry.strip() for entry in axioms.split(",") if entry.strip()}
        if dependencies - ALLOWED:
            raise ValueError(f"Unapproved axioms for {name}: {dependencies - ALLOWED}")
        audited[key] = name, dependencies
        used.update(dependencies)
    if audited.keys() != expected.keys():
        raise ValueError(f"Missing audit output for {expected.keys() - audited.keys()}")
    for (filename, line), (name, deps) in sorted(audited.items()):
        print(f"{filename}:{line} {name}  [{', '.join(sorted(deps))}]")
    print(f"PASS: {len(sources)} Lean sources, {len(audited)} transitive axiom reports.")
    declarations = {name for _, name in registered}
    seen = set()
    for name, axioms in re.findall(r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", edition.stdout):
        deps = {item.strip() for item in axioms.split(",") if item.strip()}
        if name not in declarations or deps - ALLOWED:
            raise ValueError(f"Unexpected edition audit: {name} {deps}")
        print(f"register {name}  [{', '.join(sorted(deps))}]")
        seen.add(name)
        used.update(deps)
    if seen != declarations:
        raise ValueError(f"Missing registered declarations: {declarations - seen}")
    print(f"PASS: {len(seen)} fully qualified declarations cited in the theorem register.")
    print("Axioms appearing in that union:", ", ".join(sorted(used)))


if __name__ == "__main__":
    main()
