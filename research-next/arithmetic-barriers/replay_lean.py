"""Clean Lean replay. Supply an absolute path to the pinned toolchain's lean executable."""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1] / "lean"
EARLIER = HERE.parent / "sharp-tail-distance"
MODULES = [
    (BASE, "SumProduct", ["Lean"]),
    (BASE, "ComponentThreshold", ["SumProduct"]),
    (BASE, "LayerBarrier", ["ComponentThreshold"]),
    (BASE, "WindowBarrier", ["LayerBarrier"]),
    (EARLIER, "SharpStep", ["Std"]),
    (EARLIER, "GraphBridge", ["ComponentThreshold", "SharpStep"]),
    (HERE, "GapBarrier", ["WindowBarrier"]),
    (HERE, "SquareSteps", ["WindowBarrier", "GraphBridge"]),
]
EXPECTED = {
    "SumProduct.GapBarrier." + key for key in
    ("gap_of_no_divisor", "uncrossed", "isolated", "lower_of_gap", "threshold_of_divisor_block")
} | {"SumProduct.SquareSteps.step", "SumProduct.SquareSteps.maximal"}


def replay(compiler):
    if (BASE / "lean-toolchain").read_text(encoding="utf-8").strip() != "leanprover/lean4:v4.16.0":
        raise ValueError("toolchain pin changed")
    seen = set()
    local = set()
    with TemporaryDirectory(prefix="barrier-kernel-") as temp:
        work = Path(temp)
        env = dict(os.environ, LEAN_PATH=str(work))

        def run(*args):
            result = subprocess.run([str(compiler), *args], cwd=work, env=env,
                                    capture_output=True, encoding="utf-8", errors="replace")
            if result.returncode or result.stderr or "warning:" in result.stdout.lower():
                raise RuntimeError(result.stdout + result.stderr)
            return result.stdout.strip()

        version = run("--version")
        print(version, flush=True)
        if "version 4.16.0," not in version or "128a1e6b0a82" not in version:
            raise ValueError("unexpected compiler build")
        for folder, name, imports in MODULES:
            filename = name + ".lean"
            source = (folder / filename).read_text(encoding="utf-8")
            if re.findall(r"(?m)^import (.+)$", source) != imports:
                raise ValueError(f"unexpected imports in {filename}")
            if re.search(r"\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide)\b", source):
                raise ValueError(f"inspect source in {filename}")
            shutil.copyfile(folder / filename, work / filename)
            args = ["--trust=0", "-o", name + ".olean", filename]
            print("lean " + " ".join(args), flush=True)
            log = run(*args)
            reports = re.findall(r"(?m)^'([^']+)' depends on axioms: \[([^\]]+)\]$", log)
            if len(reports) != len(re.findall(r"(?m)^#print axioms ", source)):
                raise ValueError("missing axiom report in " + filename + "\n" + log)
            for decl, axioms in reports:
                if decl in seen or set(axioms.split(", ")) - {"propext", "Quot.sound", "Classical.choice"}:
                    raise ValueError((decl, axioms))
                seen.add(decl)
                if folder == HERE:
                    local.add(decl)
                print(f"{decl} [{axioms}]")
            if not (work / (name + ".olean")).is_file():
                raise FileNotFoundError(name + ".olean")
    if local != EXPECTED:
        raise ValueError("missing or additional project declarations")
    print(f"PASS: {len(MODULES)} source modules, {len(seen)} axiom reports, {len(local)} new.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    replay(parser.parse_args().lean.resolve(strict=True))
