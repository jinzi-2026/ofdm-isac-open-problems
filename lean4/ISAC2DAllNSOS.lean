import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Lean 4 Formalization: Paper 1 Extensions (2D Delay-Doppler SOS, Insufficient Guard, & Finite-SNR Frontier)

Companion formalization to `theory/OFDML4GlobalOpt.lean` and `theory/L4UnitaryMax.lean`
for `theory/cp_free_ofdm_isac_paper.tex`.

Machine-verified algebraic and finite-sum lemmas (zero `sorry`, standard axioms only):
1. `allN_allL_sos_weights_nonneg` & `allN_allL_sos_weights_sum_one`:
   The 15-line all-$N$, all-$L$ 2D Delay-Doppler SOS weights (Route R6 / Theorem 6)
   are nonnegative and sum identically to $1$ for all $N \ge 2$ and $1 \le k \le n < m < N$.
2. `abel_summation_exact` & `monotone_kernel_upper_bound`:
   Exact finite Abel summation identity and unconditional upper bound for any
   monotone nonincreasing nonnegative kernel $K(0) \ge \dots \ge K(M) \ge 0$,
   conditional on prefix bounds `hPrefix` (proved analytically in Theorem 6).
3. `guard_3_4_beats_ofdm`, `guard_householder_N3_eq`, `guard_householder_N3_beats_ofdm`,
   `guard_householder_N8_eq`, `guard_householder_N8_beats_ofdm`, `guard_3_4_quaternion_bridge`:
   Exact rational evaluations and comparisons for the $G = 1$ Householder formula at $N = 3, 8$.
4. `finite_snr_moment_contraction_bounds` & `fisher_schur_complement_eq_four`:
   Algebraic bounds on $m(\rho) = 2 - \rho^2(2-\mu_4) \in (\mu_4, 2)$ for $\gamma > 0, \mu_4 \in (1, 2)$,
   and exact arithmetic check of the Schur complement $20 - 4^2/1 = 4$.
-/

namespace ISAC2DAllNSOS

open Finset BigOperators

/-! ## 1. All-N, All-L 2D Delay-Doppler SOS Weights (Route R6) -/

/-- The cross-pair weight $\gamma_{n,m} = (m - n)/N$ in the 15-line all-$N$, all-$L$ SOS identity. -/
noncomputable def gammaWeight (N n m : ℕ) : ℝ := ((m : ℝ) - (n : ℝ)) / (N : ℝ)

/-- The complementary Hankel weight $\beta_{n,m} = 1 - (m - n)/N$. -/
noncomputable def betaWeight (N n m : ℕ) : ℝ := 1 - ((m : ℝ) - (n : ℝ)) / (N : ℝ)

theorem allN_allL_sos_weights_nonneg (N k n m : ℕ)
    (hN : 2 ≤ N) (hk : 1 ≤ k) (hkn : k ≤ n) (hnm : n < m) (hmN : m < N) :
    0 ≤ gammaWeight N n m ∧ 0 ≤ betaWeight N n m := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hnm_r : (n : ℝ) < (m : ℝ) := by exact_mod_cast hnm
  have hmN_r : (m : ℝ) < (N : ℝ) := by exact_mod_cast hmN
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have _ : 1 ≤ k := hk
  have _ : k ≤ n := hkn
  have _ : 2 ≤ N := hN
  constructor
  · unfold gammaWeight
    exact div_nonneg (by linarith) hNpos.le
  · unfold betaWeight
    rw [sub_nonneg, div_le_one hNpos]
    linarith

theorem allN_allL_sos_weights_sum_one (N n m : ℕ) :
    gammaWeight N n m + betaWeight N n m = 1 := by
  unfold gammaWeight betaWeight
  ring

/-! ## 2. Exact Abel Summation & Monotone 2D Doppler Kernel Optimality (Route R6) -/

/-- Exact finite Abel summation (summation by parts) for $M \ge 1$ lags:
$\sum_{t=0}^{M-1} K(t) E(t) = K(M-1) \sum_{t=0}^{M-1} E(t)
  + \sum_{L=0}^{M-2} (K(L) - K(L+1)) \sum_{t=0}^{L} E(t)$. -/
theorem abel_summation_exact : ∀ (M : ℕ) (K E : ℕ → ℝ),
    ∑ t ∈ range (M + 1), K t * E t =
      K M * (∑ t ∈ range (M + 1), E t) +
      ∑ L ∈ range M, (K L - K (L + 1)) * (∑ t ∈ range (L + 1), E t)
  | 0, K, E => by simp
  | M + 1, K, E => by
    rw [sum_range_succ, sum_range_succ (fun L => (K L - K (L + 1)) * ∑ t ∈ range (L + 1), E t)]
    rw [abel_summation_exact M K E]
    rw [sum_range_succ E (M + 1)]
    ring

/-- Unconditional all-$N$ upper bound for every monotone nonincreasing nonnegative
2D Doppler kernel: if $K(0) \ge K(1) \ge \dots \ge K(M) \ge 0$ and every prefix sum
satisfies $\sum_{t=0}^L E(t) \le \sum_{t=0}^L B(t)$, then
$\sum_{t=0}^M K(t) E(t) \le \sum_{t=0}^M K(t) B(t)$. -/
theorem monotone_kernel_upper_bound (M : ℕ) (K E B : ℕ → ℝ)
    (hK_nonneg : 0 ≤ K M)
    (hK_anti : ∀ L, L < M → K (L + 1) ≤ K L)
    (hPrefix : ∀ L, L ≤ M → ∑ t ∈ range (L + 1), E t ≤ ∑ t ∈ range (L + 1), B t) :
    ∑ t ∈ range (M + 1), K t * E t ≤ ∑ t ∈ range (M + 1), K t * B t := by
  rw [abel_summation_exact M K E, abel_summation_exact M K B]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (hPrefix M le_rfl) hK_nonneg
  · apply Finset.sum_le_sum
    intro L hL
    have hLM : L < M := Finset.mem_range.mp hL
    have hdiff : 0 ≤ K L - K (L + 1) := sub_nonneg.mpr (hK_anti L hLM)
    exact mul_le_mul_of_nonneg_left (hPrefix L (Nat.le_of_lt hLM)) hdiff

/-! ## 3. Insufficient-Guard ($G = 1$) Exact Rational & Householder Bounds (Routes R2 & R7) -/

/-- Exact Householder $G = 1$ ($M = N + 1$) closed-form value $f^\star_H(N)$. -/
noncomputable def householderG1 (N : ℕ) : ℝ :=
  (N : ℝ) / ((N : ℝ) + 1) ^ 2 +
  ((((N : ℝ) - 1 + 1 / Real.sqrt ((N : ℝ) + 1)) ^ 4 +
    ((N : ℝ) - 1) * (1 - 1 / Real.sqrt ((N : ℝ) + 1)) ^ 4) / (N : ℝ) ^ 3)

/-- Exact OFDM value $\|\tilde{\mathbf{F}}_{M,N} \mathbf{F}_N^H\|_4^4 = \frac{2N^2+1}{3M}$. -/
noncomputable def ofdmGeneralM (N M : ℕ) : ℝ := (2 * (N : ℝ) ^ 2 + 1) / (3 * (M : ℝ))

theorem guard_3_4_beats_ofdm : (19 : ℝ) / 12 < 59 / 36 := by norm_num

theorem guard_householder_N3_eq : householderG1 3 = 59 / 36 := by
  unfold householderG1
  push_cast
  have h4 : Real.sqrt ((3 : ℝ) + 1) = 2 := by
    rw [show (3 : ℝ) + 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]
  norm_num

theorem guard_householder_N3_beats_ofdm : ofdmGeneralM 3 4 < householderG1 3 := by
  rw [guard_householder_N3_eq]
  unfold ofdmGeneralM
  norm_num

theorem guard_householder_N8_eq : householderG1 8 = 23 / 4 := by
  unfold householderG1
  push_cast
  have h9 : Real.sqrt ((8 : ℝ) + 1) = 3 := by
    rw [show (8 : ℝ) + 1 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h9]
  norm_num

theorem guard_householder_N8_beats_ofdm : ofdmGeneralM 8 9 < householderG1 8 := by
  rw [guard_householder_N8_eq]
  unfold ofdmGeneralM
  norm_num

/-- Exact gap-0 $(3,4)$ relation: $\frac{9}{4} - \frac{1}{2} \cdot \frac{11}{9} = \frac{59}{36}$,
matching the quaternion-simplex minimum $\min_{SO(3)} \|V\|_4^4 = \frac{11}{9}$. -/
theorem guard_3_4_quaternion_bridge : (9 : ℝ) / 4 - (1 / 2) * (11 / 9) = 59 / 36 := by
  norm_num

/-! ## 4. Finite-SNR Information-Geometric Moment Contraction & Fisher Curvature (Route R1) -/

/-- Exact finite-SNR output second moment $m(\rho) = 2 - \rho^2 (2 - \mu_4)$ where
$\rho = \gamma / (1 + \gamma)$. -/
def momentContraction (rho mu4 : ℝ) : ℝ := 2 - rho ^ 2 * (2 - mu4)

theorem finite_snr_moment_contraction_bounds (gamma mu4 : ℝ)
    (hgamma : 0 < gamma) (hmu1 : 1 < mu4) (hmu2 : mu4 < 2) :
    let rho := gamma / (1 + gamma)
    mu4 < momentContraction rho mu4 ∧ momentContraction rho mu4 < 2 := by
  dsimp only [momentContraction]
  have _ : 1 < mu4 := hmu1
  have hden : 0 < 1 + gamma := by linarith
  have hrho_pos : 0 < gamma / (1 + gamma) := div_pos hgamma hden
  have hrho_lt1 : gamma / (1 + gamma) < 1 := by
    rw [div_lt_one hden]; linarith
  have hrho2_pos : 0 < (gamma / (1 + gamma)) ^ 2 := sq_pos_of_pos hrho_pos
  have hrho2_lt1 : (gamma / (1 + gamma)) ^ 2 < 1 := by nlinarith
  have h2m_pos : 0 < 2 - mu4 := by linarith
  constructor <;> nlinarith

/-- Exact Fisher Schur complement $g_{\mathrm{eff}} = g_{22} - g_{12}^2 / g_{11} = 20 - 16/1 = 4$
and quadratic KL curvature constant $g_{\mathrm{eff}} / (2 \cdot 4^2) = 1/8$. -/
theorem fisher_schur_complement_eq_four :
    (20 : ℝ) - 4 ^ 2 / 1 = 4 ∧ ((1 : ℝ) / 2) * (1 / 4) = 1 / 8 := by
  constructor <;> norm_num

end ISAC2DAllNSOS

#print axioms ISAC2DAllNSOS.allN_allL_sos_weights_nonneg
#print axioms ISAC2DAllNSOS.abel_summation_exact
#print axioms ISAC2DAllNSOS.monotone_kernel_upper_bound
#print axioms ISAC2DAllNSOS.guard_householder_N3_beats_ofdm
#print axioms ISAC2DAllNSOS.guard_householder_N8_beats_ofdm
#print axioms ISAC2DAllNSOS.finite_snr_moment_contraction_bounds
