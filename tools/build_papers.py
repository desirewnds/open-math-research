"""Compile four independent manuscripts in fresh directories."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

PAPERS = Path(__file__).resolve().parents[1] / "papers"
NAMES = ("sum-product", "second-order-lower-bound", "upward-paths", "critical-odd-cycles")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", choices=("tectonic", "latexmk"), default="tectonic")
    parser.add_argument("--cached", action="store_true", help="use the local Tectonic bundle cache only")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    binary = shutil.which(args.engine)
    if not binary:
        parser.error(f"Install {args.engine} and add it to PATH")
    if args.cached and args.engine != "tectonic":
        parser.error("--cached is a Tectonic option")
    env = os.environ.copy()
    env.setdefault("SOURCE_DATE_EPOCH", "1796169600")
    for name in NAMES:
        with tempfile.TemporaryDirectory(prefix="math-paper-") as work:
            for src in PAPERS.glob("*.tex"):
                shutil.copyfile(src, Path(work) / src.name)
            if args.engine == "latexmk":
                flags = ["-pdf", "-halt-on-error", "-interaction=nonstopmode"]
            else:
                flags = ["--keep-logs"] + (["--only-cached"] if args.cached else [])
            subprocess.run([binary, *flags, name + ".tex"], cwd=work, env=env, check=True)
            log = (Path(work) / (name + ".log")).read_text(encoding="utf-8", errors="replace")
            if any(s in log for s in ("There were undefined", "multiply-defined labels", "Missing character:")):
                raise ValueError(f"Unresolved references or missing characters in {name}")
            pdf = Path(work) / (name + ".pdf")
            if not pdf.read_bytes().startswith(b"%PDF-"):
                raise ValueError(f"No readable PDF for {name}")
            shutil.copyfile(pdf, args.output / pdf.name)
            print(f"Built {pdf.name}", flush=True)


if __name__ == "__main__":
    main()
