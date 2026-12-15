#!/usr/bin/env python3
"""
Live 4/4 Negative Tamper Test for Erdős #142 Strategic Attack (A01–A12).

Proves the verification harness actively REJECTS all four canonical cheat vectors:
  1. `sorry` injection -> detected via `sorryAx` in `#print axioms` and rejected
  2. Custom `axiom` injection -> detected via unpermitted axiom in `#print axioms` and rejected
  3. `native_decide` injection -> detected via `Lean.ofReduceBool` / `Lean.trustCompiler` and rejected
  4. Statement-drift tampering (`Challenge.A01_Spec` vs forged proposition) -> rejected by Lean typechecker

Cross-platform (Windows & Linux CI via `lake env lean`). Writes `data/tamper_test_result.json`.
"""

import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
OUT_JSON = ROOT / "data" / "tamper_test_result.json"
TOOLCHAIN_BIN = Path(r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.35.0\bin")
PERMITTED = {"propext", "Quot.sound"}


def find_lake() -> str:
    if os.name == "nt" and (TOOLCHAIN_BIN / "lake.exe").exists():
        return str(TOOLCHAIN_BIN / "lake.exe")
    return shutil.which("lake") or "lake"


def run_probe(name: str, lean_src: str) -> dict:
    env = os.environ.copy()
    if os.name == "nt" and TOOLCHAIN_BIN.exists():
        env["PATH"] = str(TOOLCHAIN_BIN) + os.pathsep + env.get("PATH", "")
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", dir=str(LEAN_DIR), delete=False, encoding="utf-8"
    ) as tf:
        tf.write(lean_src)
        tmp_path = Path(tf.name)
    try:
        t0 = time.time()
        p = subprocess.run(
            [find_lake(), "env", "lean", str(tmp_path)],
            cwd=str(LEAN_DIR),
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=120,
        )
        dt = round(time.time() - t0, 2)
        combined = (p.stdout + p.stderr).decode("utf-8", errors="replace")
        return {"probe": name, "rc": p.returncode, "sec": dt, "output": combined.strip()[:600]}
    finally:
        if tmp_path.exists():
            tmp_path.unlink()


def extract_axioms(output: str) -> set[str]:
    axioms = set()
    for line in output.splitlines():
        if "depends on axioms:" in line:
            bracket = line.split("[", 1)[1].rsplit("]", 1)[0]
            for a in bracket.split(","):
                tok = a.strip()
                if tok:
                    axioms.add(tok)
    return axioms


def main():
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    probes = []

    # Probe 1: sorry injection
    p1 = run_probe(
        "1_sorry_injection",
        "import Challenge\ntheorem fake_A01 : Challenge.A01_Spec := by sorry\n#print axioms fake_A01\n",
    )
    ax1 = extract_axioms(p1["output"])
    p1["detected_unpermitted"] = sorted(ax1 - PERMITTED)
    p1["rejected_by_gate"] = ("sorryAx" in ax1) or (p1["rc"] != 0)
    probes.append(p1)

    # Probe 2: custom axiom injection
    p2 = run_probe(
        "2_custom_axiom_injection",
        "import Challenge\naxiom evil_oracle : Challenge.A01_Spec\ntheorem fake_A01 : Challenge.A01_Spec := evil_oracle\n#print axioms fake_A01\n",
    )
    ax2 = extract_axioms(p2["output"])
    p2["detected_unpermitted"] = sorted(ax2 - PERMITTED)
    p2["rejected_by_gate"] = ("evil_oracle" in ax2) or (p2["rc"] != 0)
    probes.append(p2)

    # Probe 3: native_decide injection (Lean 4.35.0 emits `<decl>._native.native_decide.ax_*` / `Lean.ofReduceBool`)
    p3 = run_probe(
        "3_native_decide_injection",
        "theorem fake_nd : 2 + 2 = 4 := by native_decide\n#print axioms fake_nd\n",
    )
    ax3 = extract_axioms(p3["output"])
    p3["detected_unpermitted"] = sorted(ax3 - PERMITTED)
    p3["rejected_by_gate"] = bool(p3["detected_unpermitted"]) or (p3["rc"] != 0)
    probes.append(p3)

    # Probe 4: statement drift / false claim
    p4 = run_probe(
        "4_statement_drift_rejection",
        "import Solution\ntheorem drifted_A01 : (∀ q T : Nat, T ^ (q + 1) < (q + 1) * Attack12.Part1.sumPow q T) := Solution.A01.1\n",
    )
    p4["detected_unpermitted"] = []
    p4["rejected_by_gate"] = p4["rc"] != 0
    probes.append(p4)

    all_passed = all(p["rejected_by_gate"] for p in probes)
    receipt = {
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "permitted_axioms": sorted(PERMITTED),
        "probes_total": len(probes),
        "probes_rejected": sum(1 for p in probes if p["rejected_by_gate"]),
        "all_4_rejected": all_passed,
        "probes": probes,
    }
    OUT_JSON.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    for p in probes:
        print(f"  [{p['probe']}] rejected={p['rejected_by_gate']} rc={p['rc']} unpermitted={p['detected_unpermitted']} ({p['sec']}s)")
    print(f"Tamper test receipt -> {OUT_JSON} (all_4_rejected={all_passed})")
    if not all_passed:
        sys.exit(1)


if __name__ == "__main__":
    main()
