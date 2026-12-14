# Lean companion proofs for three OFDM-ISAC manuscripts

**Scope.** These files prove selected results from the three manuscripts. They include the sharp rectangular Fourier bound with all equality cases, unconditional and conditional ranging counterexamples, and all periodic VISML minimizers for finite square QAM. The table lists the remaining gaps. Earlier `Complete` filenames and `TS` theorem names are retained for import compatibility.

| Manuscript and claim | Lean entry point | Status |
| --- | --- | --- |
| [1. CP-free OFDM](../../papers/cp_free_ofdm_isac_paper.tex) - sharp Fourier bound and all maximizers | [`sharp_bound_and_orbit`](FourierOrbit.lean) | **Proved** for every unitary matrix with `N >= 2`. The equality orbit includes a common linear phase ramp, column permutation and individual phases |
| 1. Zero padding, Parseval and the actual truncated DFT | [`fourth_eq_cpFreeL4Mat`](FourierBridge.lean) | **Proved** for arbitrary complex matrices with `N > 0` |
| 1. Mean aperiodic sidelobe energy and IDFT optimality | [`expected_eisl_eq`, `idft_minimizes_expected_eisl`](ExpectedEISL.lean) | **Proved** for finite independent identically distributed symbols with zero first and second complex moments and unit power. Optimality uses `mu4 <= 2` |
| 1. Weighted lag maximum and exact IDFT value | `idft_maximizes_lagEnergy` | **Proved** for `K N = 0` and `K` nonincreasing on lags 1 through N |
| 1. Householder versus OFDM with guard 1 | `L1_6_householder_G1_beats_ofdm_all_N` | **Proved** for the scalar formulas, strict for `N >= 3` |
| 1. General insufficient guard, random delay-Doppler reduction, landscape and finite-SNR tradeoff | - | **Not covered** |
| [2. Ranging CRB](../../papers/cp_ofdm_crb_conjecture1_paper.tex) - finite product law, mean Fisher matrix, conditioning event and inverse-trace cost | [`mean_power`](SymbolLaw.lean), [`mean_fisher`, `accepted_invertible`](RangingProbability.lean) | **Proved** for the specified physical design and weighted finite alphabet. Invertibility on the event uses a nonsingular reference and `rho < 1` |
| 2. Conjecture 1 over all dimensions | [`LiuComparison`, `not_liu_comparison`](RangingTarget.lean) | **Refuted** by the one-target, five-subcarrier QPSK example |
| 2. Theorem R1b for every `z1 < rho < 1` | [`truncation_paradox`](QPSKFisher.lean), [`physical_counterexample`](RangingTarget.lean) | **Proved** from the waveform. Acceptance probability `3/8`, conditional ratio `214/221` |
| 2. Single-target positive definiteness and exact inverse entry | [`spread_criterion`](RangingSpread.lean), [`physical_pos_iff`, `physical_cost`](SingleTarget.lean) | **Proved** for nonnegative power, nonzero complex gain and positive noise variance. At least two bins must carry positive power |
| 2. Theorem R1a for every finite `N >= 4` | [`small_parameters`, `two_ring_refutation`](TwoRingRefutation.lean) | **Proved** with a uniform two-ring QPSK alphabet and an alternative explicit unitary family. The comparison is unconditional and holds for all single-target parameters |
| 2. Two-ring moments and rearrangement | [`L2_2`, `L2_4`, `L2_5`](Paper2_RangingCRBComplete.lean) | **Proved** for the statements in that file |
| 2. Zero dispersion exactly for permutation matrices | `dispersion_zero_iff_permutation` | **Proved** for doubly stochastic matrices and distinct frequencies |
| 2. Zero dispersion and equality on the OFDM orbit | [`zero_iff_ofdm`](RangingEquality.lean), [`conditional_crb_at_zero`](RangingProbability.lean) | **Proved** for the normalized frequency grid and positive conditioning mass, including nonuniform symbol probabilities |
| 2. Ordering, size, constants and strict dispersion threshold | `TS2_ranging_crb_complete_dichotomy` | **Assumed** in the two remainder inequalities. `ts2_mixed_witness` supplies an example |
| 2. Specific block construction and coefficient asymptotics in the proof of R1a, large-N tail bounds and regularized global optimality | - | **Not covered** |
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
| `thm:main_ofdm` | Proved. `sharp_bound_and_orbit` gives the exact bound and both directions of equality. `orbit_unitary` proves that all matrices in this family are unitary. |
| `lem:key` | Partial. `prefix_rigidity` proves the prefix bound and its equality condition. The specific coefficient identity in the displayed three-square decomposition is separate. |
| `thm:2d_all_N` | Partial. `idft_maximizes_lagEnergy` proves the weighted maximum after reduction. |
| `thm:householder` | Partial. `L1_6` compares two formulas. |
| `thm:phase`, `thm:guard_exact`, `thm:2d_eisl` | Not covered. General guard analysis, exact small cases and the ambiguity reduction. |
| `thm:infogeo`, `thm:finite_snr`, `thm:landscape` | Not covered. Rate, curvature and landscape results. |

| Paper 2 | Coverage |
| --- | --- |
| `conj:liu` | Refuted. `not_liu_comparison` specializes the physical comparison to a fully specified counterexample. |
| `lem:L1_crb` | Proved. `delay_independent`, `spread_centered`, `spread_pairwise`, `spread_criterion`, `physical_pos_iff` and `physical_cost` give delay invariance, the variance formulas, positive definiteness and the delay CRB. |
| `thm:R1a` | Proved. `two_ring_refutation` establishes the existence statement using a rank-one rotation. The proof takes two successive limits for each fixed N. |
| `thm:R1b` | Proved for the full stated threshold interval. `accept_profile` uses the Euclidean operator norm. `truncation_paradox` computes both conditional means. |
| `lem:L1_resolvent`, `thm:F2_delta2`, `lem:M3`, `thm:F2_delta3`, `thm:F3_delta3` | Not covered. Resolvent, second- and third-order analysis. |
| `lem:F5_bridge`, `thm:F5_rosetta`, `thm:F5_main` | Not covered. Continuum limit and multi-target curvature. |
| `lem:F6_L1`, `lem:F6_L2` | Partial. `L2_4` and `L2_5` give rearrangement and squared Lipschitz estimates. The full smooth pairing bound is missing. |
| `lem:F6_L3`, `lem:F6_L4`, `thm:F6_rem` | Not covered. Matrix moments, exchangeability and higher-order remainders. |
| `thm:main`, `lem:F7_tail`, `thm:R7`, `cor:R7` | Partial. `TS2` compares terms given size and tail hypotheses. `conditional_crb_at_zero` proves on-orbit equality in the weighted finite model. The regularization, concentration and off-orbit bounds remain unproved. |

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

- **Paper 1.** [FourierBridge](FourierBridge.lean) splits the squared Fourier magnitude into positive and negative lags. Unitarity gives the exact factor `1/(2*N)`. For `mu4 < 2`, `eisl_order_iff` reverses the ordering of the two objectives. [SymbolMoments](SymbolMoments.lean) derives the fourth moment of a linear form and the second moment of input energy. [ExpectedEISL](ExpectedEISL.lean) then averages over every word, starting from the positive nonzero lags of the transmitted signal. The attained fourth-power sum is `(2*N^2 + 1)/(6*N)`.
- **Equality in Paper 1.** [ColumnRigidity](ColumnRigidity.lean) uses the even and odd prefix squares to force constant magnitude, then first-lag equality to force a geometric progression in each column. [FourierOrbit](FourierOrbit.lean) uses orthogonality to recover all N distinct relative slopes. `Orbit` is the entrywise form of `D(theta) * IDFT * Pi * Phi` with `0 <= theta < 2*pi`. The reverse direction checks unitarity and invariance of every lag magnitude.
- **Paper 2.** [SymbolLaw](SymbolLaw.lean) uses product weights. [RangingProbability](RangingProbability.lean) builds the complex Jacobian and `J = sum_n w_n C_n`. It uses the spectral norm of `Jbar^-1 (J - Jbar)` and the delay trace of `J^-1`. The comparison requires both conditioning probabilities to be positive. [RangingTarget](RangingTarget.lean) verifies that the single-target coordinates preserve the matrix, operator norm, event, cost and conditional objective.
- **Unconditional counterexample (R1a).** [TwoRingAlphabet](TwoRingAlphabet.lean) verifies the eight distinct normalized symbols, their equal masses and all moment assumptions. [TwoRingModulator](TwoRingModulator.lean) defines `U = IDFT * (I + alpha * J)`, where J is the all-ones matrix and `alpha = ((1 + i*t)/(1 - i*t) - 1)/N`. This rotates the constant direction and fixes its orthogonal complement. [TwoRingSupport](TwoRingSupport.lean) shows that for sufficiently small positive t every word with at least one outer letter has two active output bins even at inner radius zero. [TwoRingGap](TwoRingGap.lean) multiplies each reciprocal variance by the squared radius. Only all-inner words survive the mixed limit. At zero rotation, OFDM retains at least one additional strictly positive term. Continuity and finiteness give a strict gap for small positive t, then sufficiently small positive inner radius. [TwoRingRefutation](TwoRingRefutation.lean) transfers it to the full physical cost. Both parameters may depend on N and are chosen before the delay, gain and noise variance.
- **Conditional counterexample (R1b).** [QPSKWords](QPSKWords.lean) proves unitarity of the modulator and reduces 1024 equiprobable words to 256 states, each repeated four times. [QPSKSpectrum](QPSKSpectrum.lean) proves the radical threshold is in `(0,1)` and bounds the special profile from above. A column of norm greater than one excludes every remaining non-flat profile. [QPSKFisher](QPSKFisher.lean) derives the inverse entries, proves the event classification and averages the accepted costs. There are 64 flat states and 32 accepted non-flat states. The off-orbit example addresses the unrestricted finite comparison. Large-N claims for fixed alphabets, regularization and the tail estimate in `cor:R7` are separate.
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
  for name in Paper1_CPFreeComplete Paper2_RangingCRBComplete Paper3_VISMLComplete \
              RangingEquality SymbolLaw SymbolMoments FourierBridge ExpectedEISL \
              ColumnRigidity FourierOrbit RangingProbability QPSKWords \
              QPSKSpectrum QPSKFisher RangingTarget RangingSpread SingleTarget \
              TwoRingAlphabet TwoRingModulator TwoRingSupport TwoRingGap TwoRingRefutation
  do
    lean -R "$d" -o "$1/$name.olean" "$d/$name.lean"
  done
  lean -R "$d" "$d/FinitePACF.lean"
  lean -R "$d" "$d/CheckHadamard.lean"
  lean -R "$d" "$d/CheckDefinitions.lean"
' _ "$OUT" "$ISAC"
```

The 25 Lean files in this directory contain 118 `#print axioms` queries. Check for successful exits and dependencies drawn only from `propext`, `Classical.choice` and `Quot.sound`. The four parent modules print their own checks separately.
