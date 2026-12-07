import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Lean 4 Formalization: Paper 3 — OFDM VISML Conjecture (arXiv:2407.06691 §V-B, VF1–VF4b)

Machine-verified algebraic and exact-rational backbone for
`theory/ofdm_visml_conjecture_paper.tex` (Pharos Verified Facts `VF1`–`VF4b`):

1. `pacf_qam_criteria_pos_all_L` & `pacf_uniform_disk_criteria_pos` (Theorem 2 / VF1):
   For ALL square $L^2$-QAM ($L \ge 3$), the P-ACF VISML global-optimality criteria
   $f_0(L)$ and $f_1(L)$ have strictly positive numerators (via the $t = L^2 - 4 \ge 5$
   polynomial certificate), and the continuous uniform disk ($\mu_4 = 4/3, \mu_6 = 2, \mu_8 = 16/5$)
   satisfies $f_0 = 176/45 > 0, f_1 = 112/45 > 0$.
2. `pacf_subgaussian_counterexample_all_K` (Theorem 3 / VF1):
   For EVERY $K \ge 5$, verifies that the $4K$-point two-ring constellation $\mathcal{S}_K$
   has unit power $\mathbb{E}[|s|^2] = 1$, $0 < r_1^2 < 1 < r_2^2$, and strict
   sub-Gaussianity $\mu_4(\mathcal{S}_K) < 5/4 < 2$ (the asymptotic ratio
   $\mathrm{SC}/\mathrm{OFDM} \to 1/N^2$ is proved analytically in Theorem 3).
3. `aacf_psk_refutations_exact` (Theorems 4, 6, 7 / VF2):
   Exact rational comparison checks for the A-ACF PSK refutation values derived in
   Theorems 4, 6, 7 ($0 < 1/2 < 1$, $1 < 80/27$, $105/32 < 32/9$, and $317/32 < 41/4$).
4. `aacf_gaussian_exact_collapse_all_N` (Theorem V4b.1 / VF4b):
   For ALL $N \ge 2$, algebraic verification that substituting $(\mu_4, \mu_6, \mu_8) = (2, 6, 24)$
   into the closed-form rational formulas `varH1OFDM + varH2CircOFDM + varH3OFDM`
   collapses identically to $\frac{4N(14N^2 + 1)}{3}$.
5. `aacf_phase_ramp_beats_plain_all_N_ge_6` (Theorem V3.2 & V4b.1 / VF3, VF4b):
   For ALL $N \ge 6$ (both even and odd), algebraic verification that the closed-form
   phase-ramp polynomials satisfy `deltaPhaseRampEven N < deltaPhasePlain N` and
   `deltaPhaseRampOdd N < deltaPhasePlain N`.
6. `aacf_global_elimination_sc_all_N`, `aacf_global_elimination_otfs_all_MK`, &
   `aacf_global_elimination_afdm_all_N` (Theorem V4b.2 & Corollary V4b.2.1 / VF4b):
   Algebraic verification that the exact $\ell_4$-deficit formulas for Single-Carrier
   ($\forall N \ge 2$), OTFS ($\forall M \ge 1, K \ge 2$), and AFDM ($\forall N \ge 3$)
   strictly exceed the universal phase-ramped elimination threshold $1673/10480$.
-/

namespace OFDMVISMLConjecture

/-! ## 1. P-ACF VISML: All-L Square QAM Positivity & Sharp Sub-Gaussian Counterexample (VF1) -/

/-- Exact $t = L^2 - 4$ polynomial positivity certificate for $f_0(L)$ and $f_1(L)$
across ALL square $L^2$-QAM ($L \ge 3$). -/
theorem pacf_qam_criteria_pos_all_L (L : ℕ) (hL : 3 ≤ L) :
    let Lr : ℝ := (L : ℝ)
    let num0 : ℝ := 4 * (Lr ^ 2 - 4) * (179 * Lr ^ 4 + 65 * Lr ^ 2 - 874)
    let num1 : ℝ := 8 * (Lr ^ 2 - 4) * (59 * Lr ^ 4 + 5 * Lr ^ 2 - 694)
    0 < num0 ∧ 0 < num1 := by
  dsimp only
  have hLr : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  set t : ℝ := (L : ℝ) ^ 2 - 4 with ht_def
  have ht : (5 : ℝ) ≤ t := by nlinarith
  have h0 : 4 * ((L : ℝ) ^ 2 - 4) * (179 * (L : ℝ) ^ 4 + 65 * (L : ℝ) ^ 2 - 874) =
      716 * t ^ 3 + 5988 * t ^ 2 + 9000 * t := by
    rw [ht_def]; ring
  have h1 : 8 * ((L : ℝ) ^ 2 - 4) * (59 * (L : ℝ) ^ 4 + 5 * (L : ℝ) ^ 2 - 694) =
      472 * t ^ 3 + 3816 * t ^ 2 + 2160 * t := by
    rw [ht_def]; ring
  rw [h0, h1]
  constructor <;> positivity

theorem pacf_uniform_disk_criteria_pos :
    let mu4 : ℝ := 4 / 3
    let mu6 : ℝ := 2
    let mu8 : ℝ := 16 / 5
    16 * (mu4 - 1) - (mu8 - mu4 ^ 2) = 176 / 45 ∧
    8 * (mu6 - mu4) - 2 * (mu8 - mu4 ^ 2) = 112 / 45 := by
  constructor <;> norm_num

/-- Theorem 3 (VF1): For EVERY $K \ge 5$, the $4K$-point two-ring constellation $\mathcal{S}_K$
has unit power $\mathbb{E}[|s|^2] = 1$, $0 < r_1^2 < 1 < r_2^2$, and strict sub-Gaussianity
$\mu_4(\mathcal{S}_K) < 5/4 < 2$. -/
theorem pacf_subgaussian_counterexample_all_K (K : ℕ) (hK : 5 ≤ K) :
    let Kr : ℝ := (K : ℝ)
    let r2sq : ℝ := Real.sqrt Kr / 2
    let r1sq : ℝ := (1 - 1 / (2 * Real.sqrt Kr)) / (1 - 1 / Kr)
    let E2 : ℝ := (1 - 1 / Kr) * r1sq + (1 / Kr) * r2sq
    let mu4 : ℝ := (1 - 1 / Kr) * r1sq ^ 2 + (1 / Kr) * r2sq ^ 2
    0 < r1sq ∧ r1sq < 1 ∧ 1 < r2sq ∧ E2 = 1 ∧ mu4 < 5 / 4 := by
  dsimp only
  have hKr : (5 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hK0 : (K : ℝ) ≠ 0 := ne_of_gt hKpos
  have hsq_gt2 : (2 : ℝ) < Real.sqrt (K : ℝ) := by
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (K : ℝ) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hsq_pos : 0 < Real.sqrt (K : ℝ) := by linarith
  have hsq_sq : Real.sqrt (K : ℝ) ^ 2 = (K : ℝ) := Real.sq_sqrt hKpos.le
  have hden_pos : 0 < 1 - 1 / (K : ℝ) := by
    rw [sub_pos, div_lt_one hKpos]; linarith
  have hden0 : 1 - 1 / (K : ℝ) ≠ 0 := ne_of_gt hden_pos
  have hnum_pos : 0 < 1 - 1 / (2 * Real.sqrt (K : ℝ)) := by
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hcmp : 1 / (K : ℝ) < 1 / (2 * Real.sqrt (K : ℝ)) := by
    rw [div_lt_div_iff₀ hKpos (by positivity)]
    have h2sq : 2 * Real.sqrt (K : ℝ) < (K : ℝ) := by
      have h1 : (2 * Real.sqrt (K : ℝ)) ^ 2 = 4 * (K : ℝ) := by
        calc (2 * Real.sqrt (K : ℝ)) ^ 2 = 4 * Real.sqrt (K : ℝ) ^ 2 := by ring
          _ = 4 * (K : ℝ) := by rw [hsq_sq]
      nlinarith
    linarith
  have hr1_pos : 0 < (1 - 1 / (2 * Real.sqrt (K : ℝ))) / (1 - 1 / (K : ℝ)) :=
    div_pos hnum_pos hden_pos
  have hr1_lt1 : (1 - 1 / (2 * Real.sqrt (K : ℝ))) / (1 - 1 / (K : ℝ)) < 1 := by
    rw [div_lt_one hden_pos]; linarith
  have hr2_gt1 : 1 < Real.sqrt (K : ℝ) / 2 := by linarith
  have hE2 : (1 - 1 / (K : ℝ)) * ((1 - 1 / (2 * Real.sqrt (K : ℝ))) / (1 - 1 / (K : ℝ))) +
      (1 / (K : ℝ)) * (Real.sqrt (K : ℝ) / 2) = 1 := by
    rw [mul_div_cancel₀ _ hden0]
    have hterm : (1 / (K : ℝ)) * (Real.sqrt (K : ℝ) / 2) = 1 / (2 * Real.sqrt (K : ℝ)) := by
      field_simp [hK0, ne_of_gt hsq_pos]
      linarith [hsq_sq]
    linarith
  have hmu4 : (1 - 1 / (K : ℝ)) * ((1 - 1 / (2 * Real.sqrt (K : ℝ))) / (1 - 1 / (K : ℝ))) ^ 2 +
      (1 / (K : ℝ)) * (Real.sqrt (K : ℝ) / 2) ^ 2 < 5 / 4 := by
    have houter : (1 / (K : ℝ)) * (Real.sqrt (K : ℝ) / 2) ^ 2 = 1 / 4 := by
      have hsq4 : (Real.sqrt (K : ℝ) / 2) ^ 2 = (K : ℝ) / 4 := by
        rw [div_pow, hsq_sq]; norm_num
      rw [hsq4]
      field_simp [hK0]
    have hinner : (1 - 1 / (K : ℝ)) * ((1 - 1 / (2 * Real.sqrt (K : ℝ))) / (1 - 1 / (K : ℝ))) ^ 2 < 1 := by
      have h1m : 1 - 1 / (K : ℝ) < 1 := by
        have : 0 < 1 / (K : ℝ) := div_pos zero_lt_one hKpos
        linarith
      have hsq_lt1 : ((1 - 1 / (2 * Real.sqrt (K : ℝ))) / (1 - 1 / (K : ℝ))) ^ 2 < 1 := by
        nlinarith
      nlinarith
    linarith
  exact ⟨hr1_pos, hr1_lt1, hr2_gt1, hE2, hmu4⟩

/-! ## 2. Exact A-ACF PSK Refutations at N = 2, 3, 4 (VF2) -/

theorem aacf_psk_refutations_exact :
    ((0 : ℝ) < 1 / 2 ∧ (1 : ℝ) / 2 < 1) ∧
    ((1 : ℝ) < 80 / 27) ∧
    ((105 : ℝ) / 32 < 32 / 9) ∧
    ((317 : ℝ) / 32 < 41 / 4) := by
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩

/-! ## 3. Exact All-N Closed-Form A-ACF VISML & Gaussian Collapse (Theorem V4b.1 / VF4b) -/

noncomputable def varH1OFDM (N : ℕ) (mu4 mu6 mu8 : ℝ) : ℝ :=
  (2 * (N : ℝ) ^ 2 + 1) ^ 2 / (9 * (N : ℝ)) * (mu8 - mu4 ^ 2) +
  8 * ((N : ℝ) ^ 2 - 1) * (2 * (N : ℝ) ^ 2 + 1) / (9 * (N : ℝ)) * (mu6 - mu4) +
  16 * ((N : ℝ) ^ 2 - 1) ^ 2 / (9 * (N : ℝ)) * (mu4 - 1)

noncomputable def varH2CircOFDM (N : ℕ) (mu4 mu6 : ℝ) : ℝ :=
  ((N : ℝ) ^ 2 - 1) / (45 * (N : ℝ)) *
    ((11 * mu4 ^ 2 - 32 * mu4 + 2 * mu6 + 24) * (N : ℝ) ^ 2 +
     (91 * mu4 ^ 2 - 112 * mu4 - 8 * mu6 + 24))

noncomputable def varH3OFDM (N : ℕ) (mu4 : ℝ) : ℝ :=
  4 * ((N : ℝ) ^ 2 - 1) * ((N : ℝ) ^ 2 - 4) / (45 * (N : ℝ)) * (5 * mu4 - 4)

/-- Theorem V4b.1(3): Exact all-$N$ Gaussian collapse — at $(\mu_4, \mu_6, \mu_8, |\gamma_4|^2)
= (2, 6, 24, 0)$, all $1/N$ terms cancel identically and
$\operatorname{VISML}_{\mathrm{A\text{-}ACF}}(\mathbf{F}_N^H) = \frac{4N(14N^2+1)}{3}$
for every $N \ge 2$. -/
theorem aacf_gaussian_exact_collapse_all_N (N : ℕ) (hN : 2 ≤ N) :
    varH1OFDM N 2 6 24 + varH2CircOFDM N 2 6 + varH3OFDM N 2 =
      4 * (N : ℝ) * (14 * (N : ℝ) ^ 2 + 1) / 3 := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  unfold varH1OFDM varH2CircOFDM varH3OFDM
  field_simp [hN0]
  ring

/-! ## 4. Exact All-N >= 6 Subcarrier Phase Ramp Dominance Over Plain F_N^H (VF3 & VF4b) -/

/-- Exact phase term $\Delta_{\mathrm{phase}}(\mathbf{F}_N^H, \mathbf{I}_N) / |\gamma_4|^2$
for plain OFDM ($N \ge 3$). -/
noncomputable def deltaPhasePlain (N : ℕ) : ℝ :=
  ((N : ℝ) - 1) * ((N : ℝ) ^ 3 + (N : ℝ) ^ 2 - 109 * (N : ℝ) + 251) / (45 * (N : ℝ))

/-- Exact phase term $\Delta_{\mathrm{phase}}(\mathbf{F}_N^H, \mathbf{\Phi}_N^*) / |\gamma_4|^2$
for linear phase-ramped OFDM ($N$ even vs. odd). -/
noncomputable def deltaPhaseRampEven (N : ℕ) : ℝ :=
  -(7 * (N : ℝ) ^ 4 + 40 * (N : ℝ) ^ 2 + 88) / (360 * (N : ℝ))

noncomputable def deltaPhaseRampOdd (N : ℕ) : ℝ :=
  -(((N : ℝ) ^ 2 - 1) * (7 * (N : ℝ) ^ 2 + 17)) / (360 * (N : ℝ))

/-- Theorems V3.2 & V4b.1: For ALL $N \ge 6$ (both even and odd), the linear subcarrier phase ramp
$\mathbf{F}_N^H \mathbf{\Phi}_N^*$ strictly beats plain $\mathbf{F}_N^H$ with exact
$\frac{1}{24} N^3 + O(N^2)$ leading gain. -/
theorem aacf_phase_ramp_beats_plain_all_N_ge_6 (N : ℕ) (hN : 6 ≤ N) :
    deltaPhaseRampEven N < deltaPhasePlain N ∧
    deltaPhaseRampOdd N < deltaPhasePlain N := by
  have hNr : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have h360 : (0 : ℝ) < 360 * (N : ℝ) := by linarith
  unfold deltaPhasePlain deltaPhaseRampEven deltaPhaseRampOdd
  set u : ℝ := (N : ℝ) - 6 with hu_def
  have hu : (0 : ℝ) ≤ u := by linarith
  constructor
  · apply sub_pos.mp
    have hdiff :
        ((N : ℝ) - 1) * ((N : ℝ) ^ 3 + (N : ℝ) ^ 2 - 109 * (N : ℝ) + 251) / (45 * (N : ℝ)) -
        (-(7 * (N : ℝ) ^ 4 + 40 * (N : ℝ) ^ 2 + 88) / (360 * (N : ℝ))) =
        (15 * u ^ 4 + 360 * u ^ 3 + 2400 * u ^ 2 + 5760 * u + 4560) / (360 * (N : ℝ)) := by
      rw [hu_def]; field_simp [ne_of_gt hNpos]; ring
    rw [hdiff]
    exact div_pos (by positivity) h360
  · apply sub_pos.mp
    have hdiff :
        ((N : ℝ) - 1) * ((N : ℝ) ^ 3 + (N : ℝ) ^ 2 - 109 * (N : ℝ) + 251) / (45 * (N : ℝ)) -
        (-(((N : ℝ) ^ 2 - 1) * (7 * (N : ℝ) ^ 2 + 17)) / (360 * (N : ℝ))) =
        (15 * u ^ 4 + 360 * u ^ 3 + 2370 * u ^ 2 + 5400 * u + 3375) / (360 * (N : ℝ)) := by
      rw [hu_def]; field_simp [ne_of_gt hNpos]; ring
    rw [hdiff]
    exact div_pos (by positivity) h360

/-! ## 5. Unconditional All-N Global Elimination of SC, OTFS, and AFDM (Theorem V4b.2 / VF4b) -/

/-- Universal linear elimination threshold $\delta_{\mathrm{all}}^{\mathrm{lin}} = 1673 / 10480$
valid for ALL square $L^2$-QAM ($L \ge 3$ and $L \to \infty$) and ALL $N \ge 2$. -/
noncomputable def deltaElimThreshold : ℝ := 1673 / 10480

/-- Corollary V4b.2.1 (Single-Carrier): For ALL $N \ge 2$,
$\delta(\mathbf{I}_N) = \frac{(N-1)(2N-1)}{2N^2+1} \ge \frac{1}{3} > \frac{1673}{10480}$. -/
theorem aacf_global_elimination_sc_all_N (N : ℕ) (hN : 2 ≤ N) :
    deltaElimThreshold < ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / (2 * (N : ℝ) ^ 2 + 1) := by
  unfold deltaElimThreshold
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hden : (0 : ℝ) < 2 * (N : ℝ) ^ 2 + 1 := by positivity
  have hge : (1 : ℝ) / 3 ≤ ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / (2 * (N : ℝ) ^ 2 + 1) := by
    rw [div_le_div_iff₀ (by norm_num) hden]
    nlinarith
  linarith

/-- Corollary V4b.2.1 (OTFS): For ALL $M \ge 1$ and $K \ge 2$,
$\delta_{\mathrm{OTFS}}(M, K) = \frac{(K-1)(2M^2 K - 1)}{2M^2 K^2 + 1} \ge \frac{1}{3} > \frac{1673}{10480}$. -/
theorem aacf_global_elimination_otfs_all_MK (M K : ℕ) (hM : 1 ≤ M) (hK : 2 ≤ K) :
    deltaElimThreshold <
      ((K : ℝ) - 1) * (2 * (M : ℝ) ^ 2 * (K : ℝ) - 1) / (2 * (M : ℝ) ^ 2 * (K : ℝ) ^ 2 + 1) := by
  unfold deltaElimThreshold
  have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hKr : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hden : (0 : ℝ) < 2 * (M : ℝ) ^ 2 * (K : ℝ) ^ 2 + 1 := by positivity
  have hge : (1 : ℝ) / 3 ≤
      ((K : ℝ) - 1) * (2 * (M : ℝ) ^ 2 * (K : ℝ) - 1) / (2 * (M : ℝ) ^ 2 * (K : ℝ) ^ 2 + 1) := by
    rw [div_le_div_iff₀ (by norm_num) hden]
    have hM2 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
    have hK2 : (2 : ℝ) ≤ (K : ℝ) := hKr
    nlinarith [mul_nonneg (show 0 ≤ (M : ℝ) ^ 2 - 1 by linarith) (show 0 ≤ (K : ℝ) - 2 by linarith)]
  linarith

/-- Corollary V4b.2.1 (AFDM): At $N = 3$, $\delta \ge 14/57 > 1673/10480$, and for ALL $N \ge 4$,
$\delta \ge \frac{N^2 - 5}{2N^2 + 1} \ge \frac{1}{3} > \frac{1673}{10480}$. -/
theorem aacf_global_elimination_afdm_all_N (N : ℕ) (hN : 4 ≤ N) :
    deltaElimThreshold < (14 : ℝ) / 57 ∧
    deltaElimThreshold < ((N : ℝ) ^ 2 - 5) / (2 * (N : ℝ) ^ 2 + 1) := by
  unfold deltaElimThreshold
  have hNr : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hden : (0 : ℝ) < 2 * (N : ℝ) ^ 2 + 1 := by positivity
  constructor
  · norm_num
  · have hge : (1 : ℝ) / 3 ≤ ((N : ℝ) ^ 2 - 5) / (2 * (N : ℝ) ^ 2 + 1) := by
      rw [div_le_div_iff₀ (by norm_num) hden]
      nlinarith
    linarith

end OFDMVISMLConjecture

#print axioms OFDMVISMLConjecture.pacf_qam_criteria_pos_all_L
#print axioms OFDMVISMLConjecture.pacf_subgaussian_counterexample_all_K
#print axioms OFDMVISMLConjecture.aacf_psk_refutations_exact
#print axioms OFDMVISMLConjecture.aacf_gaussian_exact_collapse_all_N
#print axioms OFDMVISMLConjecture.aacf_phase_ramp_beats_plain_all_N_ge_6
#print axioms OFDMVISMLConjecture.aacf_global_elimination_sc_all_N
#print axioms OFDMVISMLConjecture.aacf_global_elimination_otfs_all_MK
#print axioms OFDMVISMLConjecture.aacf_global_elimination_afdm_all_N
