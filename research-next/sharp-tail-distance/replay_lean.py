"""Compile the two published dependencies and the two local modules from source."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1] / "lean"
NEW = [HERE / "SharpStep.lean", HERE / "GraphBridge.lean"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="executable for the pinned Lean compiler")
    exe = shutil.which(parser.parse_args().lean)
    if not exe:
        parser.error("The Lean executable could not be located")
    exe = str(Path(exe).resolve())
    version = subprocess.check_output([exe, "--version"], text=True).strip()
    pin = (BASE / "lean-toolchain").read_text().strip().split(":v")[-1]
    if f"version {pin}," not in version:
        raise ValueError(version)
    print(version)
    with tempfile.TemporaryDirectory(prefix="sharp-tail-") as temp:
        work = Path(temp)
        env = dict(os.environ, LEAN_PATH=temp)
        for src in [BASE / "SumProduct.lean", BASE / "ComponentThreshold.lean", *NEW]:
            target = work / src.name
            shutil.copyfile(src, target)
            process = subprocess.run([exe, "--trust=0", "-o", src.stem + ".olean", src.name],
                                     cwd=work, env=env, stdout=subprocess.PIPE,
                                     stderr=subprocess.STDOUT, encoding="utf-8")
            if process.returncode:
                raise RuntimeError(process.stdout)
            print(f"built {src.name} with --trust=0")
            if src in NEW:
                code = src.read_text(encoding="utf-8")
                if re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", code):
                    raise ValueError(f"Unfinished proof or unchecked assumption in {src.name}")
                expected = set(re.findall(r"^#print axioms (\w+)$", code, re.MULTILINE))
                found = set()
                for name, axioms in re.findall(
                        r"'SharpTailDistance\.(\w+)' depends on axioms: \[([^\]]*)\]", process.stdout):
                    if set(axioms.split(", ")) != {"propext", "Quot.sound"}:
                        raise ValueError((name, axioms))
                    found.add(name)
                    print(f"  {name}: {axioms}")
                if not expected or found != expected:
                    raise ValueError((expected, found))


if __name__ == "__main__":
    main()
