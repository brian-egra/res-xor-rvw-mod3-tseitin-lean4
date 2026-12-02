#!/usr/bin/env python3
"""
Independent pure-stdlib zero-trust verifier for:
  "A Zero-Dependency Lean 4 Formalization of Exponential Lower Bounds for DAG-Like Res(⊕)
   and Bounded-Top-Fan-In Bipolar Depth-3 Systems on Explicit Constant-Width Mod_3-Tseitin Expanders"

Properties:
  - Pure Python 3 standard library only (zero third-party dependencies).
  - Zero `assert` statements (100% immune to `PYTHONOPTIMIZE=1` / `python3 -O`).
  - Verifies forbidden-token hygiene, exact theorem inventory (including dotted names),
    finite-field F_32 / dual / orthogonality identities, exact RVW + Grigoriev-BGIP + Bernoulli
    integer parameter chain, optional live Lean 4.35.0 kernel compilation + `#print axioms`
    verification, and 5 genuine static/algebraic/parameter tamper negative controls
    (plus a 6th live-Lean kernel tamper control when `--lean-bin` is supplied).

Usage:
  python3 scripts/verify_artifact.py
      Run all static/algebraic/parameter checks plus all 5 subprocess tamper negative controls.
  python3 scripts/verify_artifact.py --lean-bin /path/to/lean [--lean-jobs 2]
      Additionally invoke Lean 4.35.0 (`-DwarningAsError=true` + `#print axioms` + live Lean tamper #6).
  python3 scripts/verify_artifact.py --axiom-log /path/to/verify_lean.log
      Additionally verify a recorded `verify_lean.sh` log for EXIT_CODE=0 and standard core axioms.
  python3 scripts/verify_artifact.py --no-tampers
      Run all checks without spawning negative-control subprocesses.
  python3 scripts/verify_artifact.py --tamper <1..6>
      Run with genuine perturbation <k> (expected to fail and exit with code 1).
"""

import argparse
import ast
import math
import re
import subprocess
import sys
import tempfile
from pathlib import Path


ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_THEOREM_COUNT = 456

FORBIDDEN_TOKENS = [
    "sorry",
    "admit",
    "axiom",
    "unsafe",
    "implemented_by",
    "native_decide",
    "extern",
    "partial",
    "import",
    "set_option",
    "opaque",
    "LocalInstance",
    "Quot.lift",
]

REQUIRED_THEOREMS = [
    "L2NormBound_square",
    "L2NormBound_zigzag",
    "ld32Graph_L2NormBound",
    "rvwExpander_L2NormBound",
    "exists_spanning_tree_of_cut_pos",
    "common_multiplier_dag_collapse",
    "bipolar_depth3_bounded_topfanin_rank_bound",
    "mod3_tseitin_pc_deriv_vanishes",
    "mod3_tseitin_chord_linIndepMod",
    "rvwMod3CNF_unsat",
    "rvwMod3CNF_const_width",
    "rvwMod3CNF_linear_vars",
    "rvwMod3CNF_linear_size",
    "exists_dagResXor_of_unsat",
    "rvwMod3LinCNF_nonempty_refutation",
    "rvwMod3CNF_nonempty_bipolar_refutation",
    "explicit_constant_width_linear_cnf_bipolar_depth3_exponential_all_k",
    "explicit_constant_width_linear_cnf_bipolar_depth3_base2_exponential_all_k",
    "unconditional_general_dag_res_xor_exponential_lower_bound_all_k",
    "resXor_and_bipolar_rvw_mod3_tseitin_main",
]


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def strip_lean_comments(text):
    no_block = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    return "\n".join(re.sub(r"--.*", "", line) for line in no_block.splitlines())


def verify_self_no_asserts():
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(__file__))
    asserts = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
    check(len(asserts) == 0, f"Found {len(asserts)} AST assert node(s) in verifier")


def verify_lean_source(lean_path):
    text = lean_path.read_text(encoding="utf-8")
    code = strip_lean_comments(text)

    for tok in FORBIDDEN_TOKENS:
        hits = re.findall(r"\b" + re.escape(tok) + r"\b", code)
        check(len(hits) == 0, f"Forbidden token {tok!r} found ({len(hits)} hit(s)) in {lean_path}")

    decl_list = re.findall(r"^\s*(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)", code, flags=re.M)
    decls = set(decl_list)
    check(len(decl_list) == len(decls), f"Duplicate theorem declarations detected ({len(decl_list)} vs {len(decls)})")
    check(len(decls) == EXPECTED_THEOREM_COUNT,
          f"Theorem count mismatch: found {len(decls)}, expected {EXPECTED_THEOREM_COUNT}")

    missing = [t for t in REQUIRED_THEOREMS if t not in decls]
    check(len(missing) == 0, f"Missing flagship theorem(s): {missing}")

    return len(text.splitlines()), len(decls)


def verify_f32_algebra(corrupt_dual=False):
    # F_32 = F_2[t] / (t^5 + t^2 + 1); elements represented as 5-bit integers 0..31
    def mul_x(a):
        hi = (a >> 4) & 1
        shifted = (a << 1) & 31
        return shifted ^ (0b00101 if hi else 0)

    def mul(a, b):
        res = 0
        cur = b
        for i in range(5):
            if (a >> i) & 1:
                res ^= cur
            cur = mul_x(cur)
        return res

    def dot_f2(a, b):
        return bin(a & b).count("1") & 1

    def dual(w):
        b0 = (w >> 0) & 1
        b1 = (w >> 1) & 1
        b2 = (w >> 2) & 1
        b3 = (w >> 3) & 1
        b4 = (w >> 4) & 1
        if corrupt_dual:
            b4 ^= 1
        return (b0 << 0) | ((b1 ^ b4) << 1) | (b3 << 2) | (b2 << 3) | (b1 << 4)

    # Field axioms: commutativity, associativity, distributivity, multiplicative inverses
    for a in range(32):
        check(mul(a, 1) == a and mul(1, a) == a, f"Identity failed at {a}")
        if a != 0:
            invs = [b for b in range(32) if mul(a, b) == 1]
            check(len(invs) == 1, f"Unique inverse failed at {a}")
        for b in range(32):
            check(mul(a, b) == mul(b, a), f"Commutativity failed at ({a},{b})")
            check(dot_f2(a, b) == (mul(dual(a), b) & 1), f"f32Dual spec failed at ({a},{b})")

    for a in range(32):
        for b in range(32):
            for c in range(32):
                check(mul(mul(a, b), c) == mul(a, mul(b, c)), f"Associativity failed at ({a},{b},{c})")
                check(mul(a, b ^ c) == (mul(a, b) ^ mul(a, c)), f"Distributivity failed at ({a},{b},{c})")

    # Character orthogonality: sum_{a in F_32} (-1)^{trace0(a * c)} = 32 if c == 0 else 0
    for c in range(32):
        s = sum(-1 if (mul(a, c) & 1) else 1 for a in range(32))
        expected = 32 if c == 0 else 0
        check(s == expected, f"Character orthogonality failed at c={c}: got {s}, expected {expected}")

    # LD(32, 8) eigenvalue ratio: 7/32 < 1/4 => 16 * (7*32)^2 <= 1024^2
    check(16 * (7 * 32) ** 2 <= 1024 ** 2, "LD(32,8) spectral bound check failed")


def verify_rvw_parameter_chain(max_t=1000):
    d = 2 ** 20
    check(d == 1048576, "dExp mismatch")
    check(3 * (d // 32) == 98304, "Boundary expansion coefficient mismatch")

    for k in (0, 1, 2, 5, 10):
        n_verts = (2 ** 40) ** (k + 1)
        check(n_verts % 4 == 0 and n_verts >= 2 ** 40, f"Vertex count check failed for k={k}")
        m_lo = 262140 * n_verts
        m_hi = 524288 * n_verts
        check(4 * m_lo <= d * (n_verts - 1), "Lower edge bound consistency failed")
        check(2 * m_hi <= n_verts * d, "Upper edge bound consistency failed")

        b_exp = 98304 * n_verts
        d_pc = 49150 * n_verts
        d_m = 10 * n_verts
        check(2 * (d_pc + 1) <= b_exp, "Boundary vs PC degree check failed")

        for t in (1, 2, 10, 100, max_t):
            q = 49000 // (3 * t)
            check(q >= 16, f"Delta coefficient q={q} < 16 at t={t}")
            delta = q * n_verts
            check(d_m + 3 * (t * delta) <= d_pc, f"PC degree D_M + 3*t*delta <= D failed at t={t}")
            check(d_m + t * delta + 2 * d <= d_pc, f"PC axiom-width bound failed at t={t}")

            for m_e in (m_lo, m_hi):
                m_c = m_e - (n_verts - 1)
                gap = (2 * m_c - d_m) - (2 * m_e - (delta + 1))
                check(gap >= 4 * n_verts, f"Gap < 4*N at k={k}, t={t}")
                check(d_m + gap <= 2 * m_c - d_m, f"Gap fit failed at k={k}, t={t}")
                check(104858 * (2 * m_c - d_m) <= 104857 * (2 * m_c), "Base ratio check failed")

        # Bernoulli exponent check: 104857 * floor(N_k / 26215) <= 4 * N_k
        exp_q = n_verts // 26215
        check(104857 * exp_q <= 4 * n_verts, f"Bernoulli exponent inequality failed at k={k}")

        # Non-triviality check even at k = 0: log2(2^{floor(N_0/26215)}) > log2(m_hi + N_0 * 3^d)
        if k == 0:
            log2_size_ub = math.log2(n_verts) + d * math.log2(3.0)
            check(exp_q > log2_size_ub + 1e7, "k=0 lower bound does not dominate formula size")


def verify_axiom_log_text(text):
    entries = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)
    check(len(entries) >= len(REQUIRED_THEOREMS),
          f"Expected >= {len(REQUIRED_THEOREMS)} #print axioms entries, found {len(entries)}")
    seen = set()
    for thm, ax_str in entries:
        axs = {a.strip() for a in ax_str.split(",") if a.strip()}
        bad = axs - ALLOWED_AXIOMS
        check(len(bad) == 0, f"Non-standard axiom(s) {bad} in {thm}")
        seen.add(thm.split(".")[-1])
    missing = [t for t in REQUIRED_THEOREMS if t not in seen]
    check(len(missing) == 0, f"Axiom audit missing flagship theorem(s): {missing}")


def verify_live_lean(lean_bin, lean_path, jobs, tamper_live=False):
    if tamper_live:
        with tempfile.TemporaryDirectory(prefix="res_xor_tamper_") as td:
            bad_file = Path(td) / "TamperBad.lean"
            bad_file.write_text(
                lean_path.read_text(encoding="utf-8")
                + "\ntheorem tamper_contradiction : (1 : Nat) = 2 := by decide\n",
                encoding="utf-8",
            )
            proc = subprocess.run(
                [lean_bin, "-j", str(jobs), "-DwarningAsError=true", str(bad_file)],
                capture_output=True,
                text=True,
            )
            check(
                proc.returncode == 0,
                f"Lean kernel rejected tampered theorem (exit {proc.returncode}): {(proc.stderr or proc.stdout).strip()[:240]}",
            )
        return

    proc = subprocess.run(
        [lean_bin, "-j", str(jobs), "-DwarningAsError=true", str(lean_path)],
        capture_output=True,
        text=True,
    )
    check(proc.returncode == 0, f"Lean compilation failed (exit {proc.returncode}): {proc.stderr[:400]}")

    with tempfile.TemporaryDirectory(prefix="res_xor_ax_") as td:
        ax_file = Path(td) / "CheckAxioms.lean"
        suffix = "\n".join(f"#print axioms ResXorRVWMod3Tseitin.{t}" for t in REQUIRED_THEOREMS)
        ax_file.write_text(lean_path.read_text(encoding="utf-8") + "\n" + suffix + "\n", encoding="utf-8")
        aproc = subprocess.run(
            [lean_bin, "-j", str(jobs), str(ax_file)],
            capture_output=True,
            text=True,
        )
        check(aproc.returncode == 0, f"Axiom check failed (exit {aproc.returncode}): {aproc.stderr[:400]}")
        verify_axiom_log_text(aproc.stdout + "\n" + aproc.stderr)


def run_suite(args):
    repo_root = Path(__file__).resolve().parent.parent
    lean_path = repo_root / "lean" / "ResXorRVWMod3Tseitin.lean"
    check(lean_path.is_file(), f"Missing Lean file: {lean_path}")

    verify_self_no_asserts()

    if args.tamper in (1, 2, 3):
        with tempfile.TemporaryDirectory(prefix="res_xor_tamper_src_") as td:
            copy_path = Path(td) / "ResXorRVWMod3Tseitin.lean"
            orig = lean_path.read_text(encoding="utf-8")
            if args.tamper == 1:
                mutated = orig + "\ntheorem tamper_sorry : True := by sorry\n"
            elif args.tamper == 2:
                mutated = orig + "\naxiom tamper_custom_axiom : False\n"
            else:
                mutated = orig + "\ntheorem tamper_nd : (1 : Nat) = 1 := by native_decide\n"
            copy_path.write_text(mutated, encoding="utf-8")
            verify_lean_source(copy_path)
        return

    n_lines, n_thms = verify_lean_source(lean_path)
    verify_f32_algebra(corrupt_dual=(args.tamper == 4))
    verify_rvw_parameter_chain(max_t=(1021 if args.tamper == 5 else 1000))

    if args.axiom_log:
        log_path = Path(args.axiom_log)
        check(log_path.is_file(), f"Missing axiom log: {log_path}")
        log_text = log_path.read_text(encoding="utf-8")
        check("EXIT_CODE=0" in log_text, "Axiom log missing EXIT_CODE=0")
        check("AXIOM_EXIT_CODE=0" in log_text, "Axiom log missing AXIOM_EXIT_CODE=0")
        verify_axiom_log_text(log_text)

    if args.lean_bin:
        verify_live_lean(args.lean_bin, lean_path, args.lean_jobs, tamper_live=(args.tamper == 6))

    print("SELF_AST_NO_ASSERTS_PASS")
    print(f"LEAN_SOURCE_AUDIT_PASS (lines={n_lines}, theorems={n_thms}, required={len(REQUIRED_THEOREMS)}/{len(REQUIRED_THEOREMS)})")
    print("F32_FIELD_DUAL_ORTHO_PASS")
    print("RVW_BGIP_BERNOULLI_PARAMS_PASS")
    if args.axiom_log:
        print("AXIOM_LOG_AUDIT_PASS")
    if args.lean_bin:
        print("LIVE_LEAN_KERNEL_AND_AXIOMS_PASS")


def run_negative_controls(args):
    tampers = [1, 2, 3, 4, 5] + ([6] if args.lean_bin else [])
    for k in tampers:
        cmd = [sys.executable, str(Path(__file__).resolve()), "--no-tampers", "--tamper", str(k)]
        if args.lean_bin and k == 6:
            cmd.extend(["--lean-bin", args.lean_bin, "--lean-jobs", str(args.lean_jobs)])
        proc = subprocess.run(cmd, capture_output=True, text=True)
        check(proc.returncode != 0, f"Tamper control #{k} unexpectedly succeeded (exit 0)!")
        print(f"TAMPER_CONTROL_{k}_REJECTED_PASS (exit={proc.returncode})")


def main():
    parser = argparse.ArgumentParser(description="Zero-trust verifier for ResXorRVWMod3Tseitin Lean 4 artifact.")
    parser.add_argument("--lean-bin", default=None, help="Path to Lean 4.35.0 binary for live kernel verification.")
    parser.add_argument("--lean-jobs", type=int, default=2, help="Parallel jobs for Lean (default: 2).")
    parser.add_argument("--axiom-log", default=None, help="Path to recorded verify_lean.sh output log.")
    parser.add_argument("--no-tampers", action="store_true", help="Skip spawning tamper negative-control subprocesses.")
    parser.add_argument("--tamper", type=int, default=0, choices=[0, 1, 2, 3, 4, 5, 6],
                        help="Run with genuine perturbation k (expected to exit 1).")
    args = parser.parse_args()

    try:
        run_suite(args)
        if not args.no_tampers and args.tamper == 0:
            run_negative_controls(args)
    except Exception as exc:
        print(str(exc), file=sys.stderr)
        sys.exit(1)

    print("ALL_CHECKS_PASS")


if __name__ == "__main__":
    main()
