"""Replay the recorded arithmetic, using only the Python standard library."""
import argparse
import csv
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile

EXP = Path(__file__).resolve().parents[1] / "experiments"


def run(name, *args):
    result = subprocess.run([sys.executable, "-B", str(EXP / (name + ".py")), *map(str, args)],
                            cwd=EXP, text=True, encoding="utf-8", stdout=subprocess.PIPE, check=True)
    return result.stdout


def rows(text):
    return list(csv.reader(io.StringIO(text)))


def check_table(script, filename, *options):
    recorded = rows((EXP / filename).read_text(encoding="ascii"))
    result = rows(run(script, *options, *[row[0] for row in recorded[1:]]))
    if result != recorded:
        raise ValueError(f"Regenerated table differs: {filename}")
    print(f"PASS: {filename}, {len(result)-1} rows", flush=True)


def check_stream():
    with tempfile.TemporaryFile() as stream:
        subprocess.run([sys.executable, "-B", "explicit_tail_path.py", "--emit"],
                       cwd=EXP, stdout=stream, check=True)
        stream.seek(0)
        checked = subprocess.check_output([sys.executable, "-B", "explicit_tail_path.py", "--verify"],
                                          cwd=EXP, stdin=stream, text=True)
    expected = (EXP / "explicit-tail-path.log").read_text(encoding="utf-8")
    if checked.strip() not in expected:
        raise ValueError("Stream result differs from the recorded path, length or digest")
    print(checked.strip(), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", nargs="?", choices=["core", "full"], default="core")
    args = parser.parse_args()
    print(run("verify_certificates", "certificates.json").strip(), flush=True)
    print(run("verify_layer_cuts", "layer-cuts.csv").strip(), flush=True)
    print(run("parameter_plateaux").strip(), flush=True)
    if args.suite == "core":
        return
    with tempfile.TemporaryDirectory() as tmp:
        cert = Path(tmp) / "certificates.json"
        generated = run("sum_product", "--certificates", cert, "--extra-certificates", 32, 53, 54, 106,
                        "--tail-through", 160, "--extra", 200, 300, 500)
        if rows(generated) != rows((EXP / "component-values.csv").read_text(encoding="ascii")):
            raise ValueError("Component values differ")
        if json.loads(cert.read_text()) != json.loads((EXP / "certificates.json").read_text()):
            raise ValueError("Regenerated certificates differ")
    print("PASS: endpoint table and all finite certificates regenerated", flush=True)
    print(run("layer_cuts", "--check").strip(), flush=True)
    check_table("layer_cuts", "layer-cuts.csv", "--scale", 8)
    check_table("upward_thresholds", "upward-thresholds.csv", "--check-through", 256, "--check-last")
    check_table("critical_cycles", "critical-cycles.csv", "--independent-through", 64)
    expected = (EXP / "critical-window-verification.log").read_text(encoding="utf-8")
    for parameters in ((32, 53, 54), (37,)):
        actual = run("verify_critical_windows", *parameters).strip()
        if actual not in expected:
            raise ValueError(f"Window output differs for {parameters}")
    print("PASS: all 16 window cutoffs plus the explicit 31-cycle", flush=True)
    check_stream()


if __name__ == "__main__":
    main()
