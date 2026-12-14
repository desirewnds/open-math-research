"""Clean Lean replay. Supply an absolute path to the pinned toolchain's lean executable."""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import shutil
import hashlib
import subprocess

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1] / "lean"
MODULES = [
    (BASE, "SumProduct", ["Lean"]),
    (BASE, "ComponentThreshold", ["SumProduct"]),
    (BASE, "LayerBarrier", ["ComponentThreshold"]),
    (BASE, "WindowBarrier", ["LayerBarrier"]),
    (BASE, "SecondaryLower", ["ComponentThreshold"]),
    (HERE, "RouteMath", ["Lean"]),
    (HERE, "RouteGraph", ["RouteMath", "WindowBarrier", "SecondaryLower"]),
    (HERE, "RouteAim", ["RouteGraph"]),
    (HERE, "RouteMesh", ["RouteGraph"]),
    (HERE, "RouteLift", ["RouteMesh", "RouteAim"]),
    (HERE, "RoutePath", ["RouteGraph"]),
    (HERE, "RouteReverse", ["RoutePath"]),
    (HERE, "RouteWindow", ["RouteLift"]),
    (HERE, "RouteExponent", ["RouteReverse"]),
    (HERE, "RouteEquivalence", ["RouteWindow", "RouteExponent"]),
    (HERE, "RouteMaximum", ["RouteEquivalence"]),
    (HERE, "RouteFinite", ["RouteMaximum"]),
    (HERE, "RouteLaunch", ["RouteFinite"]),
    (HERE, "RoutePlateau", ["RouteLaunch"]),
    (HERE, "RouteExample", ["RouteLaunch"]),
]
EXPECTED = {
    "Routes.sq_le",
    "Routes.lt_sq",
    "Routes.floor_div",
    "Routes.fac_pos",
    "Routes.dvd_fac",
    "Routes.divisor_net",
    "Routes.lower_root",
    "Routes.transfer",
    "Routes.hit_mono",
    "Routes.rail_mono",
    "Routes.escape_mono",
    "Routes.secondary_mono",
    "Routes.legal",
    "Routes.edge",
    "Routes.strict_envelope",
    "Routes.choose_target",
    "Routes.choose_centre",
    "Routes.slope_range",
    "Routes.choose_side",
    "Routes.wire",
    "Routes.next_power",
    "Routes.bracket",
    "Routes.size_bound",
    "Routes.scale_bounds",
    "Routes.construct_rail",
    "Routes.cover_to_rail",
    "Routes.cutoff",
    "Routes.run_in_K",
    "Routes.follow",
    "Routes.start_bound",
    "Routes.rail_start",
    "Routes.rail_to_escape",
    "Routes.estimate",
    "Routes.escape_to_secondary",
    "Routes.sharp_floor",
    "Routes.first_location",
    "Routes.ratio_convert",
    "Routes.cover_of_threshold",
    "Routes.secondary_to_cover",
    "Routes.window_mono",
    "Routes.rescale",
    "Routes.divisor_range",
    "Routes.shrink",
    "Routes.scales",
    "Routes.place",
    "Routes.cover_to_window",
    "Routes.window_to_cover",
    "Routes.small_pointwise",
    "Routes.cancel_power",
    "Routes.pointwise_small",
    "Routes.power_iff",
    "Routes.fixed_iff",
    "Routes.close_ratio",
    "Routes.narrow_products",
    "Routes.gaps_to_cover",
    "Routes.threshold_iff_cover",
    "Routes.threshold_iff_divisor",
    "Routes.threshold_iff_products",
    "Routes.threshold_iff_rail",
    "Routes.threshold_iff_escape",
    "Routes.square_member",
    "Routes.neighbours",
    "Routes.maximum_iff",
    "Routes.threshold_iff_maximum",
    "Routes.next_square",
    "Routes.prefix_hit",
    "Routes.quantitative",
    "Routes.from_maximum",
    "Routes.gap_bound",
    "Routes.gaps_from_threshold",
    "Routes.last_step",
    "Routes.escape_launch",
    "Routes.launch_escape",
    "Routes.threshold_iff_launch",
    "Routes.precision_limit",
    "Routes.thin_gap",
    "Routes.consecutive_mid",
    "Routes.square_before",
    "Routes.prefix_upper",
    "Routes.plateau",
    "Routes.first_rise",
    "Routes.sample_steps",
    "Routes.sample_launch",
}


def replay(compiler):
    if (BASE / "lean-toolchain").read_text(encoding="utf-8").strip() != "leanprover/lean4:v4.16.0":
        raise ValueError("toolchain pin changed")
    seen = set()
    local = set()
    with TemporaryDirectory(prefix="product-routes-") as temp:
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
            if folder == HERE:
                declared = {"Routes." + s for s in re.findall(r"(?m)^theorem ([^ {:\n]+)", source)}
                requested = set(re.findall(r"(?m)^#print axioms (.+)$", source))
                if declared != requested:
                    raise ValueError("incomplete local axiom inventory: " + filename)
            digest = hashlib.sha256(source.encode("utf-8")).hexdigest()
            print(f"{filename} sha256(LF)={digest}", flush=True)
            shutil.copyfile(folder / filename, work / filename)
            args = ["--trust=0", "-o", name + ".olean", filename]
            print("lean " + " ".join(args), flush=True)
            log = run(*args)
            reports = re.findall(r"(?m)^'([^']+)' depends on axioms: \[([^\]]+)\]$", log)
            independent = re.findall(r"(?m)^'([^']+)' does not depend on any axioms$", log)
            reports.extend((decl, "") for decl in independent)
            if len(reports) != len(re.findall(r"(?m)^#print axioms ", source)):
                raise ValueError("missing axiom report in " + filename + "\n" + log)
            for decl, axioms in reports:
                if decl in seen or set(filter(None, axioms.split(", "))) - {"propext", "Quot.sound", "Classical.choice"}:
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
