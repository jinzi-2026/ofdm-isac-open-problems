# Lean companion proofs for three OFDM-ISAC manuscripts

**Scope.** The [statement index](#statement-index) covers 58 statements, including two unresolved conjectures. A row marked **Proved** refers to the statement in that row. The companion is incomplete. Earlier `Complete` filenames are retained for import compatibility.

> **Correction for review in [Paper 1](../../papers/cp_free_ofdm_isac_paper.tex#L246).** The equality clause after the prefix sum-of-squares formula fails for arbitrary real vectors. At `N = 3`, `L = 1`, `x = (1,1,-1)`, all magnitudes equal one but the two adjacent products cancel. The displayed weight sum is `8/3` and the squared norm is `3`, so `P = 8`. [SignedPrefix](SignedPrefix.lean) checks this even for arbitrary weights with that sum. For real inputs the exact condition is `x[n] = x[0] * q^n` with `q = 1` or `q = -1`. For nonnegative inputs it is constant magnitude. The unitary-matrix conclusion survives.

| Manuscript and claim | Lean entry point | Status |
| --- | --- | --- |
| [1. CP-free OFDM](../../papers/cp_free_ofdm_isac_paper.tex) - exact orbit | [FourierOrbit](FourierOrbit.lean) | Sharp rectangular Fourier bound and all optimizers for N >= 2 |
| 1. Weighted ambiguity, volume and duality | [AmbiguityPlane](AmbiguityPlane.lean), [AmbiguityVolume](AmbiguityVolume.lean) | Finite independent symbols for the expectation. Any signal for volume at P >= N, separable windows and duality |
| 1. Equality under monotone weighting | [WeightedOrbit](WeightedOrbit.lean), [WindowedAmbiguity](WindowedAmbiguity.lean) | The exact orbit for real even kernels with K(1) > 0, including truncated delay bands |
| [2. Ranging CRB](../../papers/cp_ofdm_crb_conjecture1_paper.tex) - counterexamples | [TwoRingRefutation](TwoRingRefutation.lean), [RangingTarget](RangingTarget.lean) | Unconditional existence at every finite N >= 4. Conditional QPSK ratio 214/221 at N = 5 |
| 2. Single-target resolvent and second-order gap | [SingleResolvent](SingleResolvent.lean), [SharpConstants](SharpConstants.lean) | Exact reduction at all orders and asymptotic sharpness of both second-order constants |
| 2. Smooth coupling | [MatrixCoupling](MatrixCoupling.lean), [GridCoupling](GridCoupling.lean) | Both F6 coupling inequalities follow from Lipschitz estimates. Higher-order remainders remain |
| [3. VISML](../../papers/ofdm_visml_conjecture_paper.tex) - periodic finite square QAM | [FinitePACF](FinitePACF.lean) | Minimum and all minimizers for L >= 3, N >= 2 |
| 3. Periodic and aperiodic orthogonal decomposition | [Hoeffding](Hoeffding.lean), [QuarticLayers](QuarticLayers.lean) | Exact finite-law decomposition and product moments. The printed collapse is incomplete |
| 3. Aperiodic symmetry and PSK | [MixedMoments](MixedMoments.lean), [AperiodicSymmetry](AperiodicSymmetry.lean) | Equal variance for any two finite PSK orders at least five. The uniform circle case remains |

## Statement index

Every theorem, lemma, proposition, corollary and conjecture environment in the three TeX files has one row, including the unlabelled landscape conjecture. **Finite laws** restricts a probability statement to finite alphabets. **Partial** identifies the specific part proved. **Open** marks an author conjecture unresolved here. **Not covered** refers to these companion proofs. Rows count statements of different sizes and do not measure the share of mathematical work completed.

### Paper 1

| Claim | Status | Lean evidence and scope |
| --- | --- | --- |
| [`thm:main_ofdm`](../../papers/cp_free_ofdm_isac_paper.tex#L71) | Proved | [`sharp_bound_and_orbit`](FourierOrbit.lean#L216), [`orbit_unitary`](FourierOrbit.lean#L146), [`expected_eisl_eq`](ExpectedEISL.lean#L110), [`fourth_eq_cpFreeL4Mat`](FourierBridge.lean#L221). Sharp bound for the actual rectangular Fourier matrix and both directions of the equality classification. |
| [`lem:key`](../../papers/cp_free_ofdm_isac_paper.tex#L86) | Partial | [`prefix_sos`](Paper1_CPFreeComplete.lean#L657). An alternative prefix decomposition proves nonnegativity. The printed three-square coefficients are separate. |
| [`thm:infogeo`](../../papers/cp_free_ofdm_isac_paper.tex#L140) | Not covered | High-SNR expansion, Fisher curvature and the frontier. |
| [`thm:finite_snr`](../../papers/cp_free_ofdm_isac_paper.tex#L149) | Not covered | Finite-SNR tradeoff and low-SNR expansion. |
| [`thm:phase`](../../papers/cp_free_ofdm_isac_paper.tex#L204) | Partial | [`truncated_dft_maximum`](FourierBridge.lean#L251). The case M = 2N only. General guards and the insufficient-guard comparison remain. |
| [`thm:householder`](../../papers/cp_free_ofdm_isac_paper.tex#L215) | Partial | [`L1_6_householder_G1_beats_ofdm_all_N`](Paper1_CPFreeComplete.lean#L1483). Scalar comparison for G = 1. The waveform formula and certified upper bound remain. |
| [`thm:guard_exact`](../../papers/cp_free_ofdm_isac_paper.tex#L223) | Not covered | Exact small-dimensional extrema and the real subspace theorem. |
| [`thm:2d_eisl`](../../papers/cp_free_ofdm_isac_paper.tex#L237) | Finite laws | [`plane_reduction`](AmbiguityPlane.lean#L58), [`separable`](AmbiguityPlane.lean#L130), [`duality`](AmbiguityPlane.lean#L89), [`doppler_dual`](AmbiguityPlane.lean#L158), [`volume`](AmbiguityVolume.lean#L54), [`expected_quadratic`](QuadraticForms.lean#L71). Weighted expectation for finite product laws. The two deterministic identities are unrestricted in the signal. See also volume in AmbiguityVolume. |
| [`thm:2d_all_N`](../../papers/cp_free_ofdm_isac_paper.tex#L246) | False clause | [`any_weights`](SignedPrefix.lean#L26), [`abs_only_false`](SignedPrefix.lean#L34), [`signed_equality`](SignedPrefix.lean#L69), [`nonnegative_equality`](SignedPrefix.lean#L136), [`prefix_sos`](Paper1_CPFreeComplete.lean#L657), [`lag_maximum`](WeightedOrbit.lean#L67), [`doppler_maximum`](WindowedAmbiguity.lean#L112), [`band_maximum`](WindowedAmbiguity.lean#L137), [`delay_maximum`](WindowedAmbiguity.lean#L126). The real equality clause fails. The corrected criterion, scaled SOS, monotone bounds and matrix orbit are proved. No assertion about specific named kernels without the monotonicity hypothesis. |
| [`thm:landscape`](../../papers/cp_free_ofdm_isac_paper.tex#L275) | Not covered | Local curvature, spectral gap and N = 2 landscape. |
| [Unlabelled conjecture](../../papers/cp_free_ofdm_isac_paper.tex#L283) | Open | Unlabelled benign-landscape conjecture for N >= 3. |

### Paper 2

| Claim | Status | Lean evidence and scope |
| --- | --- | --- |
| [`conj:liu`](../../papers/cp_ofdm_crb_conjecture1_paper.tex#L109) | Refuted | [`not_liu_comparison`](RangingTarget.lean#L163). The unrestricted comparison fails for the stated single-target QPSK instance. |
| [`lem:L1_crb`](../../papers/cp_ofdm_crb_conjecture1_paper.tex#L141) | Proved | [`delay_independent`](SingleTarget.lean#L38), [`physical_pos_iff`](SingleTarget.lean#L123), [`physical_cost`](SingleTarget.lean#L132), [`spread_centered`](RangingSpread.lean#L44), [`spread_pairwise`](RangingSpread.lean#L50). Positive definiteness, delay invariance and inverse entry. RangingSpread supplies the dispersion identities. |
| [`thm:R1a`](../../papers/cp_ofdm_crb_conjecture1_paper.tex#L159) | Proved | [`two_ring_refutation`](TwoRingRefutation.lean#L89). Existence for every finite N >= 4 via a rank-one rotation. The paper's particular block construction is separate. |
| [`thm:R1b`](../../papers/cp_ofdm_crb_conjecture1_paper.tex#L201) | Proved | [`truncation_paradox`](QPSKFisher.lean#L221), [`physical_counterexample`](RangingTarget.lean#L142). Full threshold interval, both event probabilities and the conditional ratio. |
| [`lem:L1_resolvent`](../../papers/cp_ofdm_crb_conjecture1_paper.tex#L243) | Proved | [`all_orders`](SingleResolvent.lean#L127), [`mean_cost`](SingleResolvent.lean#L189), [`square`](SingleResolvent.lean#L145), [`cube`](SingleResolvent.lean#L148), [`schur`](SingleResolvent.lean#L154). All orders in physical coordinates. The inverse formula uses two positive bins, nonzero gain and positive noise. |
| [`thm:F2_delta2`](../../papers/cp_ofdm_crb_conjecture1_paper.tex#L254) | Proved | [`physical_gap`](SingleResolvent.lean#L203), [`second_order`](SingleResolvent.lean#L218), [`realizable`](SharpConstants.lean#L120), [`sharp_constants`](SharpConstants.lean#L147), [`grid_stats`](SecondOrderGap.lean#L27), [`fluctuation_gap`](PowerFluctuations.lean#L107). Finite product laws, actual trace, both constants and noise scaling. SharpConstants proves both limits with explicit unitary families. |
| [`lem:M3`](../../papers/cp_ofdm_crb_conjecture1_paper.tex#L273) | Not covered | Third-order moment tensor. |
| [`thm:F2_delta3`](../../papers/cp_ofdm_crb_conjecture1_paper.tex#L284) | Not covered | The cubic resolvent entry is available. The uniform third-order dominance estimate remains. |
| [`thm:F3_delta3`](../../papers/cp_ofdm_crb_conjecture1_paper.tex#L312) | Not covered | General multi-target third-order bound. |
| [`lem:F5_bridge`](../../papers/cp_ofdm_crb_conjecture1_paper.tex#L348) | Not covered | Continuum positivity and convergence. |
| [`thm:F5_rosetta`](../../papers/cp_ofdm_crb_conjecture1_paper.tex#L369) | Not covered | Block Schur identity and vanishing criterion. |
| [`thm:F5_main`](../../papers/cp_ofdm_crb_conjecture1_paper.tex#L390) | Not covered | Multi-target curvature positivity and genericity. |
| [`lem:F6_L1`](../../papers/cp_ofdm_crb_conjecture1_paper.tex#L439) | Proved | [`F6_L1`](MatrixCoupling.lean#L96), [`sampled`](GridCoupling.lean#L94). The sampled Lipschitz bound suffices for all four inequalities. The diagonal and total errors have coefficient 2 L1^2. |
| [`lem:F6_L2`](../../papers/cp_ofdm_crb_conjecture1_paper.tex#L450) | Proved | [`lipschitz_pairing`](GridCoupling.lean#L80), [`F6_L2`](GridCoupling.lean#L111). Assumes a sorted doubly stochastic coupling and Lipschitz samples. The estimate uses the smaller coefficient L1 L. |
| [`lem:F6_L3`](../../papers/cp_ofdm_crb_conjecture1_paper.tex#L460) | Not covered | Fourth moments of the regularized matrix perturbations. |
| [`lem:F6_L4`](../../papers/cp_ofdm_crb_conjecture1_paper.tex#L475) | Not covered | Exchangeable swap estimate. |
| [`thm:F6_rem`](../../papers/cp_ofdm_crb_conjecture1_paper.tex#L488) | Not covered | Uniform higher-order remainder. |
| [`thm:main`](../../papers/cp_ofdm_crb_conjecture1_paper.tex#L510) | Partial | [`conditional_crb_at_zero`](RangingProbability.lean#L121). Equality on the orbit. The TS2 comparisons assume remainder bounds. The regularized large-N theorem remains. |
| [`lem:F7_tail`](../../papers/cp_ofdm_crb_conjecture1_paper.tex#L539) | Not covered | Uniform exponential concentration. |
| [`thm:R7`](../../papers/cp_ofdm_crb_conjecture1_paper.tex#L553) | Not covered | Exponential equivalence of conditional and regularized objectives. |
| [`cor:R7`](../../papers/cp_ofdm_crb_conjecture1_paper.tex#L567) | Partial | [`conditional_crb_at_zero`](RangingProbability.lean#L121). Conditional equality at zero dispersion only. Global comparison remains. |

### Paper 3

| Claim | Status | Lean evidence and scope |
| --- | --- | --- |
| [`thm:v1_hoeffding`](../../papers/ofdm_visml_conjecture_paper.tex#L128) | Partial | [`four_layers`](QuarticLayers.lean#L66), [`periodic_mean`](QuarticLayers.lean#L82), [`periodic_visml`](QuarticLayers.lean#L133), [`moment_formula`](Hoeffding.lean#L166), [`layers_orthogonal`](Hoeffding.lean#L122). Finite laws, mean and four orthogonal components with exact product moments. Identification with the printed invariants and their collapse remains. |
| [`cor:v1_sc`](../../papers/ofdm_visml_conjecture_paper.tex#L159) | Not covered | General single-carrier closed form. |
| [`thm:v1_opt`](../../papers/ofdm_visml_conjecture_paper.tex#L168) | Partial | [`finite_gap`](FinitePACF.lean#L350), [`finite_minimum`](FinitePACF.lean#L371), [`finite_eq_iff`](FinitePACF.lean#L381). Uniform finite quarter-turn symmetric case. General H0 remains. |
| [`cor:v1_qam`](../../papers/ofdm_visml_conjecture_paper.tex#L190) | Partial | [`square_qam_periodic_visml`](FinitePACF.lean#L635). Every finite square QAM grid with L >= 3, N >= 2. The continuous square and disk remain. |
| [`cor:v1_psk`](../../papers/ofdm_visml_conjecture_paper.tex#L207) | Partial | [`L3_2_pacf_constellations_witness_and_counterexample`](Paper3_VISMLComplete.lean#L412). QPSK pair calculation. General minimizer classification remains. |
| [`thm:v1_counter`](../../papers/ofdm_visml_conjecture_paper.tex#L228) | Partial | [`L3_2_pacf_constellations_witness_and_counterexample`](Paper3_VISMLComplete.lean#L412). Failure of the sufficient moment conditions alone does not prove suboptimality. |
| [`lem:v2_sym`](../../papers/ofdm_visml_conjecture_paper.tex#L247) | Finite laws | [`left_symmetry`](AperiodicSymmetry.lean#L89), [`column_permutation`](AperiodicSymmetry.lean#L116), [`phase_invariance`](AperiodicSymmetry.lean#L75), [`psk_universality`](AperiodicSymmetry.lean#L48), [`variance_match`](MixedMoments.lean#L130). Both symmetries and all pairs of finite PSK orders at least five. Comparison with uniform circle measure remains. |
| [`thm:v2_n2`](../../papers/ofdm_visml_conjecture_paper.tex#L260) | Partial | [`L3_3_aacf_qpsk_N2_N3_both_sides_matrix_refutation`](Paper3_VISMLComplete.lean#L760). Selected QPSK finite sums. The general U(2) identity and classification remain. |
| [`thm:v2_n2_qam`](../../papers/ofdm_visml_conjecture_paper.tex#L282) | Not covered | All square-QAM U(2) cases. |
| [`thm:v2_n3_qpsk`](../../papers/ofdm_visml_conjecture_paper.tex#L299) | Partial | [`L3_3_aacf_qpsk_N2_N3_both_sides_matrix_refutation`](Paper3_VISMLComplete.lean#L760). Finite QPSK sums. The complete waveform counterexample remains. |
| [`thm:v2_n34_cpsk`](../../papers/ofdm_visml_conjecture_paper.tex#L311) | Partial | [`psk_universality`](AperiodicSymmetry.lean#L48). Universality among finite PSK alphabets only. Explicit N = 3,4 refutations remain. |
| [`prop:v2_h1`](../../papers/ofdm_visml_conjecture_paper.tex#L328) | Partial | [`aperiodic_visml`](QuarticLayers.lean#L128). The aperiodic orthogonal decomposition is available. The explicit order-one polynomial remains. |
| [`thm:v3_h1`](../../papers/ofdm_visml_conjecture_paper.tex#L348) | Not covered | Aperiodic first-component optimality. |
| [`lem:v3_Q`](../../papers/ofdm_visml_conjecture_paper.tex#L374) | Not covered | Phase dependence and circulant eigenvalues. |
| [`lem:v3_stat`](../../papers/ofdm_visml_conjecture_paper.tex#L390) | Not covered | Stationarity of the plain IDFT. |
| [`thm:v3_phase`](../../papers/ofdm_visml_conjecture_paper.tex#L398) | Partial | [`L3_4_aacf_phase_ramp_law_and_gaussian_collapse`](Paper3_VISMLComplete.lean#L802). Scalar phase comparisons including strict inequality for N >= 6. The general waveform formula remains. |
| [`thm:v3_h4`](../../papers/ofdm_visml_conjecture_paper.tex#L432) | Not covered | Fourth-component vanishing and second-component scaling. |
| [`thm:v4a_collapse`](../../papers/ofdm_visml_conjecture_paper.tex#L528) | Not covered | Collapsed cubic-time evaluator. |
| [`thm:v4a_stat`](../../papers/ofdm_visml_conjecture_paper.tex#L578) | Not covered | Stationarity for phase ramps. |
| [`prop:v4a_torus`](../../papers/ofdm_visml_conjecture_paper.tex#L603) | Not covered | Hessian on the phase torus. |
| [`lem:v4b_entries`](../../papers/ofdm_visml_conjecture_paper.tex#L655) | Not covered | Closed tensor entries on the IDFT. |
| [`thm:v4b_closed`](../../papers/ofdm_visml_conjecture_paper.tex#L678) | Partial | [`L3_4_aacf_phase_ramp_law_and_gaussian_collapse`](Paper3_VISMLComplete.lean#L802). Specialization of the scalar expression at Gaussian moments. |
| [`thm:v4b_elim`](../../papers/ofdm_visml_conjecture_paper.tex#L745) | Partial | [`L3_5_aacf_global_elimination_deduction_chain`](Paper3_VISMLComplete.lean#L898). Leading coefficient estimates and thresholds. The all-N elimination theorem remains. |
| [`cor:v4b_waveforms`](../../papers/ofdm_visml_conjecture_paper.tex#L789) | Not covered | Comparisons with specific competing waveforms. |
| [`prop:v4b_obstruction`](../../papers/ofdm_visml_conjecture_paper.tex#L801) | Not covered | Obstructions from low-order components. |
| [`conj:phase_ramp`](../../papers/ofdm_visml_conjecture_paper.tex#L815) | Open | Global optimality inside the narrow collar. |

## What to check in the statements

- **Paper 1.** [FourierBridge](FourierBridge.lean) splits the squared Fourier magnitude into positive and negative lags. Unitarity gives the exact factor `1/(2*N)`. For `mu4 < 2`, `eisl_order_iff` reverses the ordering of the two objectives. [SymbolMoments](SymbolMoments.lean) derives the fourth moment of a linear form and the second moment of input energy. [ExpectedEISL](ExpectedEISL.lean) then averages over every word, starting from the positive nonzero lags of the transmitted signal. The attained fourth-power sum is `(2*N^2 + 1)/(6*N)`.
- **Equality in Paper 1.** [ColumnRigidity](ColumnRigidity.lean) uses the even and odd prefix squares to force constant magnitude, then first-lag equality to force a geometric progression in each column. [FourierOrbit](FourierOrbit.lean) uses orthogonality to recover all N distinct relative slopes. `Orbit` is the entrywise form of `D(theta) * IDFT * Pi * Phi` with `0 <= theta < 2*pi`. The reverse direction checks unitarity and invariance of every lag magnitude.
- **Paper 2.** [SymbolLaw](SymbolLaw.lean) uses product weights. [RangingProbability](RangingProbability.lean) builds the complex Jacobian and `J = sum_n w_n C_n`. It uses the spectral norm of `Jbar^-1 (J - Jbar)` and the delay trace of `J^-1`. The comparison requires both conditioning probabilities to be positive. [RangingTarget](RangingTarget.lean) verifies that the single-target coordinates preserve the matrix, operator norm, event, cost and conditional objective.
- **Unconditional counterexample (R1a).** [TwoRingAlphabet](TwoRingAlphabet.lean) verifies the eight distinct normalized symbols, their equal masses and all moment assumptions. [TwoRingModulator](TwoRingModulator.lean) defines `U = IDFT * (I + alpha * J)`, where J is the all-ones matrix and `alpha = ((1 + i*t)/(1 - i*t) - 1)/N`. This rotates the constant direction and fixes its orthogonal complement. [TwoRingSupport](TwoRingSupport.lean) shows that for sufficiently small positive t every word with at least one outer letter has two active output bins even at inner radius zero. [TwoRingGap](TwoRingGap.lean) multiplies each reciprocal variance by the squared radius. Only all-inner words survive the mixed limit. At zero rotation, OFDM retains at least one additional strictly positive term. Continuity and finiteness give a strict gap for small positive t, then sufficiently small positive inner radius. [TwoRingRefutation](TwoRingRefutation.lean) transfers it to the full physical cost. Both parameters may depend on N and are chosen before the delay, gain and noise variance.
- **Conditional counterexample (R1b).** [QPSKWords](QPSKWords.lean) proves unitarity of the modulator and reduces 1024 equiprobable words to 256 states, each repeated four times. [QPSKSpectrum](QPSKSpectrum.lean) proves the radical threshold is in `(0,1)` and bounds the special profile from above. A column of norm greater than one excludes every remaining non-flat profile. [QPSKFisher](QPSKFisher.lean) derives the inverse entries, proves the event classification and averages the accepted costs. There are 64 flat states and 32 accepted non-flat states. The off-orbit example addresses the unrestricted finite comparison. Large-N claims for fixed alphabets, regularization and the tail estimate in `cor:R7` are separate.
- **Paper 3.** In `OFDMISAC.Paper3.FinitePACF`, the sample space consists of all words of length N from an L by L grid, with equal weights. The proof computes the radial moments through order eight and uses a first-order projection to bound `N^2 * Var(sum_i |(F U s)_i|^4)`. Equality holds exactly for `U = IDFT * P`, where each column of P has a single unit-modulus entry in a distinct row. This proof is independent of the four-term formula. The `N >= 6` condition in `TS3` belongs to the strict aperiodic phase comparison. The corresponding expressions tie at 3, 4 and 5 for the applicable parity.

- **Signed delays.** [QuadraticForms](QuadraticForms.lean) evaluates the second moment of a general complex quadratic form. In [AmbiguityPlane](AmbiguityPlane.lean), both time indices refer to actual samples. The integer difference selects the delay without wraparound. At full weight, character orthogonality needs only P >= N. The kernel identification in `doppler_maximum` is required only inside the signed delay support. K(N) is the zero boundary in Abel summation. A strict drop forces one full prefix to attain equality, which already determines the orbit.
- **Single-target perturbations.** [PowerFluctuations](PowerFluctuations.lean) compares second moments of weighted powers with the IDFT baseline. [SecondOrderGap](SecondOrderGap.lean) evaluates the centered grid statistics and bounds the scalar gap. [SingleResolvent](SingleResolvent.lean) identifies this quantity with the expectation of the actual order-two trace difference, including the noise and gain factor. The inversion formula requires at least two active bins. [SharpConstants](SharpConstants.lean) uses frequency transforms of the form `(3 I + 4 i P)/5`. Swapping the two extreme bins gives the limit `36/pi^2` and swapping the first two gives `468/pi^2`. The limits use a fixed symbol law with fourth moment below two.
- **Finite-law variance.** [Hoeffding](Hoeffding.lean) centers individual coordinates of product terms. Distinct subsets of centered coordinates are orthogonal. A quartic term involves at most four coordinates, so the statistic minus its mean splits into four layers. [QuarticLayers](QuarticLayers.lean) applies this to rectangular transforms and recovers the aperiodic power sum via Parseval. [MixedMoments](MixedMoments.lean) proves that mixed moments through bidegree (4,4) determine the variance. [AperiodicSymmetry](AperiodicSymmetry.lean) proves those moments agree for all finite PSK orders at least five.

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
              ColumnRigidity FourierOrbit SignedPrefix WeightedOrbit \
              QuadraticForms AmbiguityPlane AmbiguityVolume WindowedAmbiguity \
              Hoeffding QuarticLayers MixedMoments AperiodicSymmetry \
              GridCoupling MatrixCoupling PowerFluctuations SecondOrderGap \
              RangingProbability QPSKWords \
              QPSKSpectrum QPSKFisher RangingTarget RangingSpread SingleTarget \
              SingleResolvent SharpConstants \
              TwoRingAlphabet TwoRingModulator TwoRingSupport TwoRingGap TwoRingRefutation
  do
    lean -R "$d" -o "$1/$name.olean" "$d/$name.lean"
  done
  lean -R "$d" "$d/FinitePACF.lean"
  lean -R "$d" "$d/CheckHadamard.lean"
  lean -R "$d" "$d/CheckDefinitions.lean"
' _ "$OUT" "$ISAC"
```

The 41 Lean files in this directory contain 178 `#print axioms` queries. Check for successful exits and dependencies drawn only from `propext`, `Classical.choice` and `Quot.sound`. The four parent modules print their own checks separately.
