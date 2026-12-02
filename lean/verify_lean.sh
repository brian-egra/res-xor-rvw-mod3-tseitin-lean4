#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_FILE="${SCRIPT_DIR}/ResXorRVWMod3Tseitin.lean"
LEAN_BIN="${1:-${LEAN_BIN:-lean}}"
JOBS="${LEAN_JOBS:-2}"

if ! command -v "${LEAN_BIN}" >/dev/null 2>&1; then
  echo "ERROR: Lean binary not found: ${LEAN_BIN}" >&2
  exit 1
fi

echo "=== Lean Version ==="
"${LEAN_BIN}" --version

echo "=== Forbidden Token Audit (Comment-Stripped Code) ==="
python3 - "${LEAN_FILE}" << 'PYEOF'
import re, sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
no_block = re.sub(r"/-.*?-/", " ", text, flags=re.S)
no_comments = "\n".join(re.sub(r"--.*", "", line) for line in no_block.splitlines())
forbidden = [
    "sorry", "admit", "axiom", "unsafe", "implemented_by",
    "native_decide", "extern", "partial", "import",
    "set_option", "opaque", "LocalInstance", "Quot.lift"
]
bad = []
for tok in forbidden:
    hits = re.findall(r"\b" + re.escape(tok) + r"\b", no_comments)
    if hits:
        bad.append((tok, len(hits)))
if bad:
    print(f"ERROR: Forbidden tokens detected: {bad}", file=sys.stderr)
    sys.exit(1)
print("ZERO_FORBIDDEN_TOKENS_PASS")
PYEOF

echo "=== Kernel Compilation (-DwarningAsError=true, -j ${JOBS}) ==="
START_NS=$(python3 -c 'import time; print(time.time_ns())')
set +e
"${LEAN_BIN}" -j "${JOBS}" -DwarningAsError=true "${LEAN_FILE}"
RC=$?
set -e
END_NS=$(python3 -c 'import time; print(time.time_ns())')
ELAPSED=$(python3 -c "print(f'{(${END_NS} - ${START_NS}) / 1e9:.2f}s')")
echo "ELAPSED=${ELAPSED}"
echo "EXIT_CODE=${RC}"
if [ "${RC}" -ne 0 ]; then
  exit "${RC}"
fi

echo "=== #print axioms Audit ==="
TMP_AX="$(mktemp /tmp/res_xor_rvw_axioms_XXXXXX.lean)"
trap 'rm -f "${TMP_AX}"' EXIT
cat "${LEAN_FILE}" > "${TMP_AX}"
cat << 'EOF' >> "${TMP_AX}"

#print axioms ResXorRVWMod3Tseitin.L2NormBound_square
#print axioms ResXorRVWMod3Tseitin.L2NormBound_zigzag
#print axioms ResXorRVWMod3Tseitin.ld32Graph_L2NormBound
#print axioms ResXorRVWMod3Tseitin.rvwExpander_L2NormBound
#print axioms ResXorRVWMod3Tseitin.exists_spanning_tree_of_cut_pos
#print axioms ResXorRVWMod3Tseitin.common_multiplier_dag_collapse
#print axioms ResXorRVWMod3Tseitin.bipolar_depth3_bounded_topfanin_rank_bound
#print axioms ResXorRVWMod3Tseitin.mod3_tseitin_pc_deriv_vanishes
#print axioms ResXorRVWMod3Tseitin.mod3_tseitin_chord_linIndepMod
#print axioms ResXorRVWMod3Tseitin.rvwMod3CNF_unsat
#print axioms ResXorRVWMod3Tseitin.rvwMod3CNF_const_width
#print axioms ResXorRVWMod3Tseitin.rvwMod3CNF_linear_vars
#print axioms ResXorRVWMod3Tseitin.rvwMod3CNF_linear_size
#print axioms ResXorRVWMod3Tseitin.exists_dagResXor_of_unsat
#print axioms ResXorRVWMod3Tseitin.rvwMod3LinCNF_nonempty_refutation
#print axioms ResXorRVWMod3Tseitin.rvwMod3CNF_nonempty_bipolar_refutation
#print axioms ResXorRVWMod3Tseitin.explicit_constant_width_linear_cnf_bipolar_depth3_exponential_all_k
#print axioms ResXorRVWMod3Tseitin.explicit_constant_width_linear_cnf_bipolar_depth3_base2_exponential_all_k
#print axioms ResXorRVWMod3Tseitin.unconditional_general_dag_res_xor_exponential_lower_bound_all_k
#print axioms ResXorRVWMod3Tseitin.resXor_and_bipolar_rvw_mod3_tseitin_main
EOF

set +e
AX_OUT="$("${LEAN_BIN}" -j "${JOBS}" "${TMP_AX}" 2>&1)"
AX_RC=$?
set -e
printf '%s\n' "${AX_OUT}"
echo "AXIOM_EXIT_CODE=${AX_RC}"
if [ "${AX_RC}" -ne 0 ]; then
  exit "${AX_RC}"
fi

python3 - "${AX_OUT}" << 'PYEOF'
import re, sys
out = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
entries = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out)
if len(entries) != 20:
    print(f"ERROR: Expected 20 #print axioms blocks, found {len(entries)}", file=sys.stderr)
    sys.exit(1)
for thm, ax_str in entries:
    axs = {a.strip() for a in ax_str.split(",") if a.strip()}
    bad = axs - allowed
    if bad:
        print(f"ERROR: Non-standard axiom(s) {bad} in {thm}", file=sys.stderr)
        sys.exit(1)
print("STANDARD_CORE_AXIOMS_ONLY_PASS (20/20 flagship theorems)")
PYEOF
