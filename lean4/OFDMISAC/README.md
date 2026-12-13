# Lean companion proofs for three OFDM-ISAC manuscripts

**Scope.** These files certify selected results. The strongest new result is a proof of periodic VISML optimality and **all equality cases** for finite square QAM. The three manuscripts still have unformalized claims. Existing filenames ending in `Complete` and theorem names beginning with `TS` are retained for import compatibility.

| Manuscript and claim | Lean entry point | Status |
| --- | --- | --- |
| [1. CP-free OFDM](../../papers/cp_free_ofdm_isac_paper.tex) - IDFT unitarity, maximum of the autocorrelation objective, EISL comparisons for `N >= 2` | [`TS1_cp_free_ofdm_eisl_complete_resolution`](Paper1_CPFreeComplete.lean) | **Proved** for `cpFreeL4Mat` and `eislMat` |
| 1. Weighted lag maximum and exact IDFT value | `idft_maximizes_lagEnergy` | **Proved** for `K N = 0` and `K` nonincreasing on lags 1 through N |
| 1. Householder versus OFDM with guard 1 | `L1_6_householder_G1_beats_ofdm_all_N` | **Proved** for the scalar formulas, strict for `N >= 3` |
| 1. Truncated-DFT identity, all equality cases, general insufficient guard, random delay-Doppler reduction, landscape and finite-SNR tradeoff | - | **Not covered** |
| [2. Ranging CRB](../../papers/cp_ofdm_crb_conjecture1_paper.tex) - Fisher matrix identities, two-ring moments, profile counts and ratio `214/221`, rearrangement | [`L2_1` through `L2_5`](Paper2_RangingCRBComplete.lean) | **Proved** for the specified formulas and states |
| 2. Zero dispersion exactly for permutation matrices | `dispersion_zero_iff_permutation` | **Proved** for doubly stochastic matrices and distinct frequencies |
| 2. Zero dispersion exactly on the OFDM orbit, equality of conditional averages on that orbit | [`zero_iff_ofdm`, `conditional_mean_at_zero`](RangingEquality.lean) | **Proved** for distinct frequencies. The average uses a uniform finite alphabet, a power-based cost and a power-based event of positive probability |
| 2. Ordering, size, constants and strict dispersion threshold | `TS2_ranging_crb_complete_dichotomy` | **Assumed** in the two remainder inequalities. `ts2_mixed_witness` supplies an example |
| 2. Off-orbit conditional expectation comparison, finite counterexample from waveforms, large-N probability bounds and equality for the regularized objective | - | **Not covered** |
| [3. VISML](../../papers/ofdm_visml_conjecture_paper.tex) - actual periodic variance and all minimizers for uniform square QAM, `L >= 3`, `N >= 2` | [`square_qam_periodic_visml`](FinitePACF.lean) | **Proved** from the normalized grid, including `N = 2, 3, 4, 5` |
| 3. Finite-alphabet periodic criterion | `finite_gap`, `finite_minimum`, `finite_eq_iff` | **Proved** under unit power and quarter-turn symmetry. Equality characterization uses two strict moment inequalities |
| 3. Algebraic periodic variance expression | [`pacf_eq_iff_phasePermutation`, `qam_pacf_minimizers`](Paper3_VISMLComplete.lean) | **Proved** for `pacfVarTotal` under the stated moment conditions |
| 3. Aperiodic QPSK tables, phase comparisons and leading coefficients | `L3_3`, `L3_4`, `L3_5` | **Proved** for the displayed sums and scalar expressions |
| 3. General four-term Hoeffding identity, continuous distributions, global aperiodic elimination | - | **Not covered** |

<details>
<summary>Manuscript index by LaTeX label (10 + 21 + 26 statements)</summary>

The rows below group related statements. "Partial" means only the indicated part is proved here. "Not covered" refers to these companion files. A conjecture label records a question posed in the text.

| Paper 1 | Coverage |
| --- | --- |
| `thm:main_ofdm` | Partial. `TS1` proves attainment and the inequality for the reduced functional. The orbit classification remains open in these files. |
| `lem:key`, `thm:2d_all_N` | Partial. `P_NL_nonneg` and `idft_maximizes_lagEnergy` prove the prefix inequality and the weighted maximum after reduction. |
| `thm:householder` | Partial. `L1_6` compares two formulas. |
| `thm:phase`, `thm:guard_exact`, `thm:2d_eisl` | Not covered. General guard analysis, exact small cases and the ambiguity reduction. |
| `thm:infogeo`, `thm:finite_snr`, `thm:landscape` | Not covered. Rate, curvature and landscape results. |

| Paper 2 | Coverage |
| --- | --- |
| `conj:liu`, `lem:L1_crb` | The full conjecture is not formalized. `L2_1` proves the delay-independent Fisher identities and exhibits the inverse column under its hypotheses. |
| `thm:R1a`, `thm:R1b` | Partial. `L2_2` proves moment and coefficient inequalities. `L2_3` proves finite counts, a column test and a ratio. |
| `lem:L1_resolvent`, `thm:F2_delta2`, `lem:M3`, `thm:F2_delta3`, `thm:F3_delta3` | Not covered. Resolvent, second- and third-order analysis. |
| `lem:F5_bridge`, `thm:F5_rosetta`, `thm:F5_main` | Not covered. Continuum limit and multi-target curvature. |
| `lem:F6_L1`, `lem:F6_L2` | Partial. `L2_4` and `L2_5` give rearrangement and squared Lipschitz estimates. The full smooth pairing bound is missing. |
| `lem:F6_L3`, `lem:F6_L4`, `thm:F6_rem` | Not covered. Matrix moments, exchangeability and higher-order remainders. |
| `thm:main`, `lem:F7_tail`, `thm:R7`, `cor:R7` | Partial. `TS2` compares terms given size and tail hypotheses. `conditional_mean_at_zero` proves on-orbit equality for finite uniform symbols and power-based events and costs. The regularization, concentration and off-orbit bounds remain unproved. |

| Paper 3 | Coverage |
| --- | --- |
| `thm:v1_hoeffding`, `cor:v1_sc` | Not covered in general. The algebraic expression has finite regression tests. |
| `thm:v1_opt`, `cor:v1_qam` | `finite_gap` proves a finite quarter-turn symmetric case. `square_qam_periodic_visml` proves the full finite square-QAM minimizer statement. The general H0 case and continuous limits remain. |
| `cor:v1_psk`, `thm:v1_counter` | Partial. `L3_2` includes a QPSK pair calculation and failure of the two sufficient moment conditions. The latter alone does not prove suboptimality. |
| `lem:v2_sym`, `thm:v2_n2`, `thm:v2_n2_qam`, `thm:v2_n3_qpsk`, `thm:v2_n34_cpsk` | Partial. `L3_3` proves finite QPSK sums and scalar constant-modulus comparisons. The general classifications remain. |
| `prop:v2_h1`, `thm:v3_h1`, `lem:v3_Q`, `lem:v3_stat`, `thm:v3_h4` | Not covered. Aperiodic projections, phase dependence, stationarity and scaling. |
| `thm:v3_phase`, `thm:v4b_closed` | Partial. `L3_4` compares explicit phase expressions and specializes the OFDM terms at Gaussian moments. |
| `thm:v4a_collapse`, `thm:v4a_stat`, `prop:v4a_torus`, `lem:v4b_entries` | Not covered. Evaluator, stationarity, Hessian and tensor entries. |
| `thm:v4b_elim`, `cor:v4b_waveforms` | Partial. `L3_5` proves leading coefficient estimates and thresholds. |
| `prop:v4b_obstruction`, `conj:phase_ramp` | Not covered. Obstructions and the phase-ramp conjecture. |

</details>

## What to check in the statements

- **Paper 1.** The value attained by IDFT is `(2*N^2 + 1)/(6*N)`. The proof starts from a sum of squared autocorrelations. Deriving this expression from the Fourier model and deriving EISL from random symbols are separate steps.
- **Paper 2.** The manuscript gives finite counterexamples to Conjecture 1. A proof of the unrestricted inequality for all dimensions would conflict with those counterexamples. The goal for the original objective at large N is the bound in `cor:R7`, with a tail term. The Lean inequalities compare its scalar terms. In [RangingEquality.lean](RangingEquality.lean), the proof uses the squared magnitudes of the entries of `Q = U^H F^H`. Equality on the OFDM orbit follows by permuting all input words. This leaves the identification of the particular CRB function and truncation event to the manuscript. In the witness, the uniform matrix at `N = 5` has dispersion 10 and threshold 5. A permutation has dispersion zero and cannot meet a strict nonnegative threshold.
- **Paper 3.** In `OFDMISAC.Paper3.FinitePACF`, the sample space consists of all words of length N from an L by L grid, with equal weights. The proof computes the radial moments through order eight and uses a first-order projection to bound `N^2 * Var(sum_i |(F U s)_i|^4)`. Equality holds exactly for `U = IDFT * P`, where each column of P has a single unit-modulus entry in a distinct row. This proof is independent of the four-term formula. The `N >= 6` condition in `TS3` belongs to the strict aperiodic phase comparison. The corresponding expressions tie at 3, 4 and 5 for the applicable parity.

## Regression checks

[CheckHadamard.lean](CheckHadamard.lean) compares `pacfVarTotal` to integer sums over QPSK words for two real unitary matrices. The third and fourth terms use **ordered distinct indices** as in `thm:v1_hoeffding`. Restricting the order within pairs while keeping the coefficients undercounts the variance.

| Matrix | Words | Earlier restricted sum | Ordered sum and direct variance |
| --- | ---: | ---: | ---: |
| 3 by 3 reflection | 64 | 448/243 | 512/243 |
| Normalized 4 by 4 Hadamard | 256 | 3 | 15/2 |

[CheckDefinitions.lean](CheckDefinitions.lean) uses 40 definitional equalities (`rfl`) to compare shared definitions with the four imported certificates in [the parent directory](../). The eight existing certificates are unchanged.

## Reproduce with Lean and Mathlib v4.35.0

From a Mathlib checkout at tag `v4.35.0` on Linux or macOS with Bash, set `ISAC` to this directory's absolute path. The commands put compiled modules in a fresh temporary directory.

```bash
set -eu
ISAC=/absolute/path/to/ofdm-isac-open-problems/lean4/OFDMISAC
OUT="$(mktemp -d)"
lake exe cache get
lake env bash -eu -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  d="$2"
  for name in OFDMAllNSOSComplete OFDMCRBEndToEnd OFDMVISMLConjecture OFDMVISMLEndToEnd
  do
    lean -R "$d/.." -o "$1/$name.olean" "$d/../$name.lean"
  done
  for name in Paper1_CPFreeComplete Paper2_RangingCRBComplete Paper3_VISMLComplete
  do
    lean -R "$d" -o "$1/$name.olean" "$d/$name.lean"
  done
  lean -R "$d" "$d/RangingEquality.lean"
  lean -R "$d" "$d/FinitePACF.lean"
  lean -R "$d" "$d/CheckHadamard.lean"
  lean -R "$d" "$d/CheckDefinitions.lean"
' _ "$OUT" "$ISAC"
```

The seven Lean files in this directory contain 39 `#print axioms` queries (9, 8, 8, 4, 7, 3 and 0 in compilation order). Check for successful exits and dependencies drawn only from `propext`, `Classical.choice` and `Quot.sound`. The four parent modules print their own checks separately.
