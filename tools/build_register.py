"""Generate the theorem register and evidence matrix, resolving labels against source."""
import argparse
from graphlib import TopologicalSorter
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def locate(path, marker):
    lines = (ROOT / path).read_text(encoding="utf-8-sig").splitlines()
    matches = [n for n, line in enumerate(lines, 1) if marker in line]
    if len(matches) != 1:
        raise ValueError(f"Expected one location for {marker!r} in {path}, found {matches}")
    return matches[0]


def generate():
    register = ["# Theorem register", "",
                "Each identifier denotes a statement with the hypotheses below. All entries belong to the "
                "candidate `0.1.0-rc.1`. A future change in mathematical meaning requires a new identifier or a "
                "versioned erratum. The mathematical sources are fixed by Git tag `v0.1.0-rc.1`. [Notation and open questions]"
                "(topics/sum-product/README.md) · [Verification matrix](verification/COVERAGE.md) · [Papers](papers/README.md)", "",
                "In the growth estimates, $\\delta=1-(1+\\ln\\ln2)/\\ln2$ and "
                "$\\gamma=\\ln(1/\\ln2)/\\ln2$. All unmarked logarithms are natural.", ""]
    register.extend(["For the threshold graph write $H=6a+30$, $K_a$ for the component containing the tail, $m=\\min K_a$, $D=m-2a$, $M=S(a)$, $k=m-a-1$ and $v=a(k+1)$. The balanced-product estimate uses its own interval length $H$.", ""])
    matrix = ["# Verification coverage", "",
              "A row describes the named statement. **L4** means that the stated integer formulation has a "
              "kernel-checked proof and has been compared with the mathematical definition. **L3** means a written "
              "argument was independently reviewed by AI. An experiment tests its recorded inputs. The kernel "
              "column says exactly which part is formal. Human mathematical peer review is outstanding for every "
              "entry. Priority is unconfirmed; the register records the attribution of each claim.", "",
              "[Methods and historical review scope](../governance/METHODS.md) · [Kernel and computation replay]"
              "(README.md) · [Originality investigation](../sources/README.md)", "",
              "| Statement | Written proof | Independent AI review | Lean kernel coverage | Computation |",
              "| --- | --- | --- | --- | --- |"]
    records = []
    for path in sorted((ROOT / "topics").glob("*/results.json")):
        records += json.loads(path.read_text(encoding="utf-8"))
    ids = [r["id"] for r in records]
    if len(set(ids)) != len(ids):
        raise ValueError("Duplicate result identifier")
    all_ids = set(ids)
    graph = TopologicalSorter({r["id"]: r["dependencies"] for r in records})
    tuple(graph.static_order())
    for row in records:
        key = row["id"]
        if not re.fullmatch(r"[A-Z][A-Z0-9]+-[A-Z0-9]+", key) or set(row["dependencies"]) - all_ids:
            raise ValueError(f"Invalid ID or missing proof dependency at {key}")
        proof, mark = row["proof"], row["locator"]
        number = locate(proof, mark)
        if proof.endswith(".md"):
            anchors = re.findall(r'<a id="([^"]+)">', "\n".join(
                (ROOT / proof).read_text(encoding="utf-8").splitlines()[:number]))
            link = proof + "#" + anchors[-1]
        else:
            link = f"{proof}#L{number}"
        urls = []
        for mod, name in row["lean"]:
            file = f"lean/{mod}.lean"
            n = locate(file, "theorem " + name.rsplit(".", 1)[-1] + " ")
            urls.append((name, f"{file}#L{n}"))
        for item in [*row["evidence"], row["review"]]:
            if not (ROOT / item).is_file():
                raise ValueError(f"Missing {item}")
        review_label = "AI review"
        reviewed = row["review"]
        evidence = row["evidence"]
        register.extend([f'<a id="{key.lower()}"></a>', "",
                         f'## {key} · {row["title"]}', "", row["statement"], "",
                         f'[{row["location"]}]({link}) · [{review_label}]({reviewed})'
                         + ''.join(f' · [{Path(p).name}]({p})' for p in evidence), "",
                         f'**{row["level"]}.** {row["formal_scope"]}'
                         + ''.join(f' [{name}]({url})' for name, url in urls), "",
                         "Proof inputs. " + row["proof_inputs"], "",
                         "Attribution. " + row["origin"], ""])
        if row["dependencies"]:
            deps = " · ".join(f"[{v}](#{v.lower()})" for v in row["dependencies"])
            register.extend(["Dependencies in this register: " + deps + ".", ""])
        c = " · ".join(f"[{Path(p).name}](../{p})" for p in evidence) or "—"
        matrix.append(f'| [{key}](../RESULTS.md#{key.lower()}) | [Proof](../{link}) | '
                      f'[Review](../{reviewed}) | {row["formal_scope"]} | {c} |')
    matrix.extend(["", "Independent finite replays, exact sample coverage and raw logs are documented in "
                   "[reproducibility](README.md). A dash means no separate numerical witness is cited for that row.", ""])
    return {"RESULTS.md": "\n".join(register), "verification/COVERAGE.md": "\n".join(matrix)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for file, content in generate().items():
        path = ROOT / file
        data = (content.rstrip() + "\n").encode("utf-8")
        if args.check:
            if path.read_bytes() != data:
                raise ValueError(f"Regenerate {file} using tools/build_register.py")
        else:
            path.write_bytes(data)
    print("PASS: theorem register, dependencies, statement locations and verification matrix")


if __name__ == "__main__":
    main()
