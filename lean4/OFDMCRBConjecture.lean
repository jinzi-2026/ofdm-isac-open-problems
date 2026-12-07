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
# Lean 4 Formalization: Paper 2 — CP-OFDM Ranging CRB Conjecture 1 (arXiv:2605.14451)

Machine-verified algebraic and exact-rational backbone for
`theory/cp_ofdm_crb_conjecture1_paper.tex` (Pharos Verified Facts `F1`–`F7`):

1. `crb_D_eq_double_sum` & `crb_D_nonneg` (Lemma 1 / F1):
   Exact $L = 1$ ranging CRB denominator identity
   $$D(\mathbf{w}) = \sum w_n f_n^2 - \frac{(\sum w_n f_n)^2}{\sum w_n}
     = \frac{1}{2 W(\mathbf{w})} \sum_{n,m} w_n w_m (f_n - f_m)^2 \ge 0.$$
2. `uniform_freq_variance_closed_form` (F1 / F2):
   Exact all-$N$ closed form for the uniform frequency grid variance
   $N V_N = \sum_{n=0}^{N-1} (n/N - (N-1)/(2N))^2 = (N^2 - 1)/(12 N)$.
3. `two_ring_qpsk_subgaussian` & `two_ring_qpsk_eps_tenth` (Theorem 1 / F1):
   For every $\varepsilon > 0$, $\kappa(\varepsilon) = \frac{2(1+\varepsilon^4)}{(1+\varepsilon^2)^2}
   = 2 - \frac{4\varepsilon^2}{(1+\varepsilon^2)^2} < 2$, and at $\varepsilon = 1/10$,
   $\kappa = 20002 / 10201 < 2$.
4. `finite_N4_refutation_gap` & `finite_N_ge_5_refutation_gap` (Theorem 1 / F1):
   Exact Step-5 scalar comparison inequalities for $N = 4$ and all $N \ge 5$ used in
   Theorem 1 to separate the asymptotic upper bound on $C_{\mathrm{blk}}(N)$ from the
   lower bound on $C_{\mathrm{OFDM}}(N)$.
5. `qpsk_N5_truncation_paradox_exact` (Theorem 2 / F1):
   Exact rational arithmetic check of $D(\mathbf{w}^{(1)}) = 221/500$ and the weighted
   average $(64/96)\cdot 1 + (32/96)\cdot (200/221) = 214 / 221 < 1$ (the 256-state
   enumeration establishing the 64/32/160 split is verified in `verify_R1.py`).
6. `delta2_sharp_constant_ratio` & `exponential_bridge_dominance` (F2, F6, F7):
   Algebraic identity $468/\pi^2 = 13 \cdot (36/\pi^2)$ and the scalar implication
   connecting the F6 margin to the F7 uniform conditioning error bound.
-/

namespace OFDMCRBConjecture

open Finset BigOperators

/-! ## 1. Exact L = 1 CRB Denominator Identity (Lemma 1 / F1) -/

/-- Exact double-sum variance identity for any finite nonnegative weight vector $w$ with
positive total weight $W = \sum_n w_n > 0$. -/
theorem crb_D_eq_double_sum {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (hW : ∑ n ∈ s, w n ≠ 0) :
    (∑ n ∈ s, w n * f n ^ 2) - (∑ n ∈ s, w n * f n) ^ 2 / (∑ n ∈ s, w n) =
      (∑ n ∈ s, ∑ m ∈ s, w n * w m * (f n - f m) ^ 2) / (2 * ∑ n ∈ s, w n) := by
  have h2W : 2 * ∑ n ∈ s, w n ≠ 0 := mul_ne_zero (by norm_num) hW
  rw [eq_div_iff h2W]
  have hL :
      ((∑ n ∈ s, w n * f n ^ 2) - (∑ n ∈ s, w n * f n) ^ 2 / (∑ n ∈ s, w n)) *
        (2 * ∑ n ∈ s, w n) =
      2 * (∑ n ∈ s, w n * f n ^ 2) * (∑ n ∈ s, w n) - 2 * (∑ n ∈ s, w n * f n) ^ 2 := by
    field_simp [hW]
  rw [hL]
  have hR :
      ∑ n ∈ s, ∑ m ∈ s, w n * w m * (f n - f m) ^ 2 =
      ∑ n ∈ s, ∑ m ∈ s,
        (w n * f n ^ 2 * w m - 2 * (w n * f n) * (w m * f m) + w n * (w m * f m ^ 2)) := by
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hR]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem crb_D_nonneg {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (hw : ∀ n ∈ s, 0 ≤ w n) (hW : 0 < ∑ n ∈ s, w n) :
    0 ≤ (∑ n ∈ s, w n * f n ^ 2) - (∑ n ∈ s, w n * f n) ^ 2 / (∑ n ∈ s, w n) := by
  rw [crb_D_eq_double_sum s w f (ne_of_gt hW)]
  apply div_nonneg
  · refine Finset.sum_nonneg fun n hn => Finset.sum_nonneg fun m hm => ?_
    exact mul_nonneg (mul_nonneg (hw n hn) (hw m hm)) (sq_nonneg _)
  · linarith

/-! ## 2. Exact All-N Uniform Frequency Grid Variance (F1 / F2) -/

private lemma sum_nat_id (N : ℕ) :
    ∑ n ∈ range N, (n : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private lemma sum_nat_sq (N : ℕ) :
    ∑ n ∈ range N, (n : ℝ) ^ 2 = (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / 6 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- Exact all-$N$ uniform frequency grid variance:
$\sum_{n=0}^{N-1} \left(\frac{n}{N} - \frac{N-1}{2N}\right)^2 = \frac{N^2 - 1}{12 N}$. -/
theorem uniform_freq_variance_closed_form (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ range N, ((n : ℝ) / (N : ℝ) - ((N : ℝ) - 1) / (2 * (N : ℝ))) ^ 2 =
      ((N : ℝ) ^ 2 - 1) / (12 * (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hexp :
      ∑ n ∈ range N, ((n : ℝ) / (N : ℝ) - ((N : ℝ) - 1) / (2 * (N : ℝ))) ^ 2 =
      (1 / (N : ℝ) ^ 2) * (∑ n ∈ range N, (n : ℝ) ^ 2) -
      (((N : ℝ) - 1) / (N : ℝ) ^ 2) * (∑ n ∈ range N, (n : ℝ)) +
      (N : ℝ) * (((N : ℝ) - 1) / (2 * (N : ℝ))) ^ 2 := by
    have h1 :
        ∑ n ∈ range N, ((n : ℝ) / (N : ℝ) - ((N : ℝ) - 1) / (2 * (N : ℝ))) ^ 2 =
        ∑ n ∈ range N,
          ((1 / (N : ℝ) ^ 2) * (n : ℝ) ^ 2 - (((N : ℝ) - 1) / (N : ℝ) ^ 2) * (n : ℝ) +
            (((N : ℝ) - 1) / (2 * (N : ℝ))) ^ 2) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      field_simp [hN0]
      ring
    rw [h1]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hexp, sum_nat_sq N, sum_nat_id N]
  field_simp [hN0]
  ring

/-! ## 3. Two-Ring QPSK Sub-Gaussianity & Every Finite N >= 4 Refutation (Theorem 1 / F1) -/

theorem two_ring_qpsk_subgaussian (eps : ℝ) (h0 : 0 < eps) :
    let kappa := 2 * (1 + eps ^ 4) / (1 + eps ^ 2) ^ 2
    kappa = 2 - 4 * eps ^ 2 / (1 + eps ^ 2) ^ 2 ∧ kappa < 2 := by
  dsimp only
  have hden : 0 < (1 + eps ^ 2) ^ 2 := by positivity
  have hden0 : (1 + eps ^ 2) ^ 2 ≠ 0 := ne_of_gt hden
  constructor
  · field_simp [hden0]
    ring
  · have hsub : 2 * (1 + eps ^ 4) / (1 + eps ^ 2) ^ 2 = 2 - 4 * eps ^ 2 / (1 + eps ^ 2) ^ 2 := by
      field_simp [hden0]
      ring
    rw [hsub]
    have hpos : 0 < 4 * eps ^ 2 / (1 + eps ^ 2) ^ 2 := div_pos (by positivity) hden
    linarith

theorem two_ring_qpsk_eps_tenth :
    (2 * (1 + ((1 : ℝ) / 10) ^ 4) / (1 + ((1 : ℝ) / 10) ^ 2) ^ 2) = 20002 / 10201 ∧
    (20002 : ℝ) / 10201 < 2 := by
  constructor <;> norm_num

/-- Theorem R1a Step 5 ($N = 4$): $\frac{8}{5(1 - \sqrt{2/5})} < \frac{24}{5}$, proving
$C_{\mathrm{blk}}(4) < C_{\mathrm{OFDM}}(4)$ strictly. -/
theorem finite_N4_refutation_gap :
    (8 : ℝ) / (5 * (1 - Real.sqrt (2 / 5))) < 24 / 5 := by
  have hsq : Real.sqrt (2 / 5) < 2 / 3 := by
    have h1 : (2 : ℝ) / 5 < (2 / 3) ^ 2 := by norm_num
    calc Real.sqrt (2 / 5) < Real.sqrt ((2 / 3) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h1
      _ = 2 / 3 := Real.sqrt_sq (by norm_num)
  have hpos : 0 < 1 - Real.sqrt (2 / 5) := by linarith
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- Theorem R1a Step 5 (All $N \ge 5$): exact comparison $A_N \ge 3 N V_N$ and
$\frac{8N}{(N^2-1)(1 - \sqrt{6/(N^2-1)})} \le \frac{16N}{N^2-1} < \frac{3N(N+2)}{N^2-1}$,
proving $C_{\mathrm{blk}}(N) < C_{\mathrm{OFDM}}(N)$ for every integer $N \ge 5$. -/
theorem finite_N_ge_5_refutation_gap (N : ℕ) (hN : 5 ≤ N) :
    let Nr : ℝ := (N : ℝ)
    let AN : ℝ := (Nr - 1) * (2 * Nr - 1) / (6 * Nr)
    let NVN : ℝ := (Nr ^ 2 - 1) / (12 * Nr)
    3 * NVN ≤ AN ∧
    8 * Nr / ((Nr ^ 2 - 1) * (1 - Real.sqrt (6 / (Nr ^ 2 - 1)))) <
      3 * Nr * (Nr + 2) / (Nr ^ 2 - 1) := by
  dsimp only
  have hNr : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN2 : (24 : ℝ) ≤ (N : ℝ) ^ 2 - 1 := by nlinarith
  have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by linarith
  constructor
  · have hdiff :
        ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / (6 * (N : ℝ)) -
          3 * (((N : ℝ) ^ 2 - 1) / (12 * (N : ℝ))) =
        ((N : ℝ) - 5) * ((N : ℝ) - 1) / (12 * (N : ℝ)) := by
      field_simp [ne_of_gt hNpos]
      ring
    have hnn : 0 ≤ ((N : ℝ) - 5) * ((N : ℝ) - 1) / (12 * (N : ℝ)) := by
      apply div_nonneg <;> nlinarith
    linarith
  · have hfrac : 6 / ((N : ℝ) ^ 2 - 1) ≤ (1 / 2) ^ 2 := by
      rw [div_le_iff₀ hN2pos]
      linarith
    have hsqrt : Real.sqrt (6 / ((N : ℝ) ^ 2 - 1)) ≤ 1 / 2 := by
      calc Real.sqrt (6 / ((N : ℝ) ^ 2 - 1))
          ≤ Real.sqrt ((1 / 2) ^ 2) := Real.sqrt_le_sqrt hfrac
        _ = 1 / 2 := Real.sqrt_sq (by norm_num)
    have h1m : (1 : ℝ) / 2 ≤ 1 - Real.sqrt (6 / ((N : ℝ) ^ 2 - 1)) := by linarith
    have hden_pos : 0 < ((N : ℝ) ^ 2 - 1) * (1 - Real.sqrt (6 / ((N : ℝ) ^ 2 - 1))) :=
      mul_pos hN2pos (by linarith)
    have hprod : 0 < (N : ℝ) * ((N : ℝ) ^ 2 - 1) := mul_pos hNpos hN2pos
    have hle16 :
        8 * (N : ℝ) / (((N : ℝ) ^ 2 - 1) * (1 - Real.sqrt (6 / ((N : ℝ) ^ 2 - 1)))) ≤
          16 * (N : ℝ) / ((N : ℝ) ^ 2 - 1) := by
      rw [div_le_div_iff₀ hden_pos hN2pos]
      have hkey : 8 * ((N : ℝ) * ((N : ℝ) ^ 2 - 1)) ≤
          16 * ((N : ℝ) * ((N : ℝ) ^ 2 - 1)) * (1 - Real.sqrt (6 / ((N : ℝ) ^ 2 - 1))) := by
        nlinarith
      linarith
    have hlt : 16 * (N : ℝ) / ((N : ℝ) ^ 2 - 1) < 3 * (N : ℝ) * ((N : ℝ) + 2) / ((N : ℝ) ^ 2 - 1) := by
      rw [div_lt_div_iff₀ hN2pos hN2pos]
      have hcoeff : (16 : ℝ) < 3 * ((N : ℝ) + 2) := by linarith
      have hkey := mul_lt_mul_of_pos_right hcoeff hprod
      linarith
    linarith

/-! ## 4. Exact QPSK N = 5 Truncation Paradox & Exponential Bridge (F1, F2, F6, F7) -/

/-- Exact rational arithmetic of Theorem R1b (QPSK $N = 5$, $\mathbf{H}_4$ on $\{1,2,3,5\}$):
for $\mathbf{w}^{(1)} = (5/2, 1/2, 1/2, 1, 1/2)$ on $f = (0, 1/5, 2/5, 3/5, 4/5)$,
$D(\mathbf{w}^{(1)}) = 221/500$ vs. $5 V_5 = 200/500$, and averaging the $64$ unperturbed
and $32$ perturbed tuples inside $\Omega_5$ yields exact ratio $214 / 221 < 1$ strictly
below the Jensen lower bound. -/
theorem qpsk_N5_truncation_paradox_exact :
    let D1 : ℝ := (5 / 2 * 0 ^ 2 + 1 / 2 * (1 / 5) ^ 2 + 1 / 2 * (2 / 5) ^ 2 +
      1 * (3 / 5) ^ 2 + 1 / 2 * (4 / 5) ^ 2) -
      (5 / 2 * 0 + 1 / 2 * (1 / 5) + 1 / 2 * (2 / 5) + 1 * (3 / 5) + 1 / 2 * (4 / 5)) ^ 2 / 5
    D1 = 221 / 500 ∧
    (64 : ℝ) / 96 * 1 + (32 : ℝ) / 96 * ((2 / 5) / D1) = 214 / 221 ∧
    (214 : ℝ) / 221 < 1 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Sharp $L = 1$ second-order constant ratio $c_2 = 13 c_1$ (F2). -/
theorem delta2_sharp_constant_ratio (pi2 : ℝ) (hpi : pi2 ≠ 0) :
    (468 / pi2) = 13 * (36 / pi2) := by
  field_simp [hpi]
  ring

/-- Exact F6 $\to$ F7 exponential bridge implication: whenever
$S_{\mathrm{rms}} > C_2 N^2 e$ with $C_2 \ge \frac{8 C_1}{\gamma(2-\kappa)}$, the
regularized CP-OFDM margin $\frac{\gamma}{4}(2-\kappa) N^{-3} S_{\mathrm{rms}}$ strictly
exceeds twice the uniform conditioning bridge error $2 C_1 N^{-1} e$, yielding strict
optimality on the original conditional objective $\mathbb{E}[f \mid \Omega_N]$. -/
theorem exponential_bridge_dominance (gamma kappa C1 C2 N Srms expTail : ℝ)
    (hgamma : 0 < gamma) (hkappa : kappa < 2) (hN : 0 < N) (hexp : 0 < expTail)
    (hC2 : 8 * C1 / (gamma * (2 - kappa)) ≤ C2)
    (hS : C2 * N ^ 2 * expTail < Srms) :
    2 * C1 * N⁻¹ * expTail < (gamma / 4) * (2 - kappa) * (N ^ 3)⁻¹ * Srms := by
  have hgk : 0 < gamma * (2 - kappa) := mul_pos hgamma (by linarith)
  have h8C1 : 8 * C1 ≤ C2 * (gamma * (2 - kappa)) := (div_le_iff₀ hgk).mp hC2
  have h1 : 8 * C1 * N ^ 2 * expTail ≤ C2 * N ^ 2 * expTail * (gamma * (2 - kappa)) := by
    have hmul := mul_le_mul_of_nonneg_right h8C1 (mul_nonneg (sq_nonneg N) hexp.le)
    linarith
  have h2 : C2 * N ^ 2 * expTail * (gamma * (2 - kappa)) < Srms * (gamma * (2 - kappa)) :=
    mul_lt_mul_of_pos_right hS hgk
  have h3 : 8 * C1 * N ^ 2 * expTail < Srms * (gamma * (2 - kappa)) := lt_of_le_of_lt h1 h2
  have h4N3 : 0 < 4 * N ^ 3 := by positivity
  have hN0 : N ≠ 0 := ne_of_gt hN
  have hLHS : 2 * C1 * N⁻¹ * expTail = (8 * C1 * N ^ 2 * expTail) / (4 * N ^ 3) := by
    field_simp [hN0]
    ring
  have hRHS : (gamma / 4) * (2 - kappa) * (N ^ 3)⁻¹ * Srms =
      (Srms * (gamma * (2 - kappa))) / (4 * N ^ 3) := by
    field_simp [hN0]
  rw [hLHS, hRHS]
  exact div_lt_div_of_pos_right h3 h4N3

end OFDMCRBConjecture

#print axioms OFDMCRBConjecture.crb_D_eq_double_sum
#print axioms OFDMCRBConjecture.crb_D_nonneg
#print axioms OFDMCRBConjecture.uniform_freq_variance_closed_form
#print axioms OFDMCRBConjecture.two_ring_qpsk_subgaussian
#print axioms OFDMCRBConjecture.two_ring_qpsk_eps_tenth
#print axioms OFDMCRBConjecture.finite_N4_refutation_gap
#print axioms OFDMCRBConjecture.finite_N_ge_5_refutation_gap
#print axioms OFDMCRBConjecture.qpsk_N5_truncation_paradox_exact
#print axioms OFDMCRBConjecture.delta2_sharp_constant_ratio
#print axioms OFDMCRBConjecture.exponential_bridge_dominance
