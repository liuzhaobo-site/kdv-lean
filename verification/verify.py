"""Build the paper modules and audit the dependencies of every exported source theorem."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
MAIN = "KdV.paper_obstruction"
COROLLARY = "KdV.paper_fractional_corollary"
PAPER_EXPORTS = (
    MAIN, COROLLARY, "KdV.paper_obstruction_nguyen", "KdV.paper_principal_corollary",
    "KdV.kdVPrincipalGraph_eq_balakrishnan_closure", "KdV.paper_common_radius",
)
RUN_DIR = None
RUN_NUMBER = 0


def run(args):
    global RUN_NUMBER
    proc = subprocess.run(args, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          encoding="utf-8", errors="replace", env=dict(os.environ, NO_COLOR="1"))
    RUN_NUMBER += 1
    (RUN_DIR / f"{RUN_NUMBER:02d}-command.log").write_text(
        "$ " + " ".join(args) + "\n" + proc.stdout +
        f"\nExit code: {proc.returncode}\n", encoding="utf-8")
    if proc.returncode:
        print(proc.stdout)
        raise SystemExit(proc.returncode)
    return proc.stdout


def uncomment(src):
    """Skip nested Lean comments and quoted strings, retaining line boundaries."""
    result = []
    depth = 0
    i = 0
    while i < len(src):
        if src.startswith("/-", i):
            depth += 1
            i += 2
            result.append(" ")
        elif depth and src.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if src[i] == "\n":
                result.append("\n")
            i += 1
        elif src.startswith("--", i):
            i = src.find("\n", i)
            if i < 0:
                break
        elif src[i] == '"':
            i += 1
            while i < len(src) and src[i] != '"':
                i += 2 if src[i] == "\\" else 1
            i += 1
            result.append(" ")
        else:
            result.append(src[i])
            i += 1
    return "".join(result)


def inspect_sources():
    for path in sorted(ROOT.rglob("*.lean")):
        if ".lake" in path.relative_to(ROOT).parts:
            continue
        if re.search(r"\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by|extern|opaque)\b",
                     uncomment(path.read_text("utf-8-sig"))):
            raise SystemExit(f"Unaccepted proof escape in {path.relative_to(ROOT)}")
    files = {}
    for path in sorted((ROOT / "KdV").rglob("*.lean")):
        raw = path.read_bytes()
        src = uncomment(raw.decode("utf-8-sig"))
        if re.search(r"\b(?:sorry|admit|sorryAx|axiom|native_decide)\b", src):
            raise SystemExit(f"Unaccepted declaration or tactic in {path}")
        scopes = []
        names = []
        definitions = []
        for line in src.splitlines():
            line = re.sub(r"^\s*(?:@\[[^\]]*\]\s*)*", "", line)
            opened = re.fullmatch(r"namespace\s+([\w.]+)\s*", line)
            closed = re.fullmatch(r"end\s+([\w.]+)\s*", line)
            decl = re.match(r"(?:(?:protected|public)\s+)*(?:theorem|lemma)\s+([^\s({:]+)", line)
            definition = re.match(r"(?:(?:protected|public|noncomputable)\s+)*(?:def|abbrev|structure)\s+([^\s({:]+)", line)
            if opened:
                scopes.append(opened[1])
            elif closed and scopes and closed[1] == scopes[-1]:
                scopes.pop()
            elif decl:
                names.append(".".join([*scopes, decl[1]]))
            elif definition:
                definitions.append(".".join([*scopes, definition[1]]))
        if scopes:
            raise SystemExit(f"Unclosed namespace inventory for {path}: {scopes}")
        mod = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        files[mod] = {
            "source": path.relative_to(ROOT).as_posix(),
            "sha256": hashlib.sha256(raw).hexdigest(),
            "imports": re.findall(r"^(?:public )?import (KdV\.[\w.]+)", src, re.M),
            "theorems": names,
            "definitions": definitions,
        }
    return files


def main():
    global RUN_DIR
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--require-main", action="store_true",
                        help="additionally require an unconditional theorem of type KdV.Theorem11")
    parser.add_argument("--require-paper", action="store_true",
                        help="require both the unconditional obstruction and the fractional endpoint corollary")
    parser.add_argument("--fetch-cache", action="store_true",
                        help="fetch the pinned cache for imported Mathlib modules before building")
    options = parser.parse_args()
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    RUN_DIR = ROOT / "verification" / "results" / stamp
    RUN_DIR.mkdir(parents=True)
    integrity = json.loads((ROOT / "verification" / "source-integrity.json").read_text())
    for relative, expected in integrity["files"].items():
        actual = hashlib.sha256((ROOT / relative).read_bytes()).hexdigest()
        if actual != expected:
            raise SystemExit(f"Source integrity mismatch: {relative}")
    files = inspect_sources()
    imports = set(re.findall(r"^(?:public )?import (KdV\.[\w.]+)", (ROOT / "KdV.lean").read_text("utf-8"), re.M))
    reachable = set()
    def visit(mod):
        if mod not in reachable:
            reachable.add(mod)
            for dep in files[mod]["imports"]:
                visit(dep)
    for mod in imports:
        visit(mod)
    if set(files) != reachable:
        raise SystemExit(f"Modules missing from KdV.lean: {sorted(set(files) - reachable)}")
    if options.fetch_cache:
        mathlib_imports = set()
        for path in (ROOT / "KdV").rglob("*.lean"):
            mathlib_imports.update(re.findall(r"^(?:public )?import (Mathlib\.[\w.]+)",
                                             uncomment(path.read_text("utf-8-sig")), re.M))
        if not mathlib_imports:
            raise SystemExit("No Mathlib imports found for cache retrieval")
        run(["lake", "exe", "cache", "get", *sorted(mathlib_imports)])
    build = run(["lake", "build"])
    names = [n for entry in files.values() for n in entry["theorems"]]
    definitions = [n for entry in files.values() for n in entry["definitions"]]
    checks = ["import KdV"]
    if MAIN in names:
        checks.append("example : KdV.Theorem11 := " + MAIN)
    if COROLLARY in names:
        checks.append("example : KdV.FractionalCorollary := " + COROLLARY)
    if "KdV.paper_principal_corollary" in names:
        checks.append("""open KdV in
example (L : ℝ) (hc : Critical L) :
    ∃ T₀ > 0, ∀ T, 0 < T → T ≤ T₀ →
      (∀ s : ℝ, ∀ hs : 0 ≤ s, ¬ StrongNull T s (kdVPrincipalInclusion hc s hs) ∧
         ¬ StrongExact T s (kdVPrincipalInclusion hc s hs)) ∧
      IsLeast {s : ℝ | ∃ hs : 0 ≤ s, ¬ StrongNull T s (kdVPrincipalInclusion hc s hs)} 0 :=
  paper_principal_corollary L hc""")
    if "KdV.paper_obstruction_nguyen" in names:
        checks.append("""open KdV in
example (L : ℝ) (hc : Critical L) :
    ∃ T₀ η r c : ℝ, 0 < T₀ ∧ 0 < η ∧ 0 < r ∧ 0 < c ∧
      ∃ ψ : SmoothInput L, testState ψ ≠ 0 ∧ ∀ T, 0 < T → T ≤ T₀ →
      ∀ ρ, 0 < ρ → ρ < r → ∀ u : IntervalL2 T, ‖u‖ < η →
        (∃ y, NguyenSolution (ρ • testState ψ,u) y) ∧
        ∀ y, NguyenSolution (ρ • testState ψ,u) y → c*ρ ≤ ‖y T‖ :=
  paper_obstruction_nguyen L hc""")
    checks.extend("#print axioms " + n for n in names + definitions)
    scratch = ROOT / ".lake" / "audit_exports.lean"
    scratch.write_text("\n".join(checks) + "\n", encoding="utf-8")
    audit = run(["lake", "env", "lean", str(scratch.relative_to(ROOT))])
    rows = {}
    for name, deps in re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", audit):
        rows[name] = [x.strip() for x in deps.split(",") if x.strip()]
    if set(rows) != set(names + definitions):
        raise SystemExit(f"Missing audit rows: {sorted(set(names + definitions) - set(rows))}\n{audit[-1000:]}")
    for name, deps in rows.items():
        if set(deps) - STANDARD:
            raise SystemExit(f"Unexpected axioms: {name} -> {deps}")
    contract = run(["lake", "env", "lean", "verification/statement-audit.lean"])
    contract_rows = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", contract)
    expected_contracts = {"V37Audit.statement", "V37Audit.admissible_length",
                          "V37Audit.right_neumann_test", "V37Audit.actual_nonzero_solution"}
    if {n for n, _ in contract_rows} != expected_contracts:
        raise SystemExit("Missing independent statement or nonvacuity audit output")
    for name, deps in contract_rows:
        if {d.strip() for d in deps.split(",") if d.strip()} - STANDARD:
            raise SystemExit(f"Unexpected independent audit axioms: {name} -> {deps}")
    report = {"lean": run(["lake", "env", "lean", "--version"]).strip(),
              "mathlib": next(p["rev"] for p in json.loads((ROOT / "lake-manifest.json").read_text())["packages"] if p["name"] == "mathlib"),
              "modules": files, "module_count": len(files), "public_theorem_count": len(names),
              "public_definition_count": len(definitions),
              "axioms_by_theorem": {n: rows[n] for n in names},
              "axioms_by_definition": {n: rows[n] for n in definitions},
              "unconditional_main_checked": MAIN in names,
              "unconditional_fractional_corollary_checked": COROLLARY in names,
              "paper_exports_checked": {n: n in names for n in PAPER_EXPORTS},
              "manuscript": json.loads((ROOT / "verification" / "manuscript.json").read_text()),
              "independent_contracts": sorted(expected_contracts),
              "semantic_review": "See verification/AUDIT_REPORT.md; not inferred from compilation."}
    (RUN_DIR / "audit.json").write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(build.strip().splitlines()[-1])
    print(f"{len(files)} modules, {len(names)} public theorems; axiom audit passed.")
    print(f"Unconditional main theorem: {report['unconditional_main_checked']}")
    print(f"Unconditional fractional corollary: {report['unconditional_fractional_corollary_checked']}")
    if (options.require_main or options.require_paper) and MAIN not in names:
        sys.exit("Missing a closed proof of KdV.Theorem11.")
    if options.require_paper:
        missing = [n for n in PAPER_EXPORTS if n not in names]
        if missing:
            sys.exit(f"Missing paper declarations: {missing}")
        print("Required paper exports and independent statement/nonvacuity checks: passed.")
    print(f"Logs and audit data: {RUN_DIR.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
