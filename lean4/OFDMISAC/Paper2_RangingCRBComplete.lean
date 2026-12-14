import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# CP-OFDM ranging: Fisher information and CRB inequalities

**Scope.** These are companion results, not a proof of the entire manuscript.
They refer to the ranging manuscript and the existing CRB certificates.
The finite example is separate from the large-N estimate. The latter assumes
the stated ordering, dispersion and tail bounds. See TS2 for the full hypotheses.
-/

namespace OFDMISAC.Paper2

open Finset BigOperators

/-! ## 1. Signal-Derivative Multi-Subcarrier FIM, Delay Invariance & Double-Sum CRB (`L2_1`) -/

/-- Double-sum CRB frequency-dispersion denominator $D(w, f) = \sum_n w_n f_n^2 - (\sum_n w_n f_n)^2 / (\sum_n w_n)$. -/
noncomputable def crbDenomD (N : ℕ) (w f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ range N, w n * f n ^ 2) - (∑ n ∈ range N, w n * f n) ^ 2 / (∑ n ∈ range N, w n)

/-- Single-subcarrier real-part signal gradient $\nabla_{(\tau_1,\beta_a,\beta_b)} \operatorname{Re}(\beta_1 e^{-j 2\pi f_n \tau_1})$. -/
noncomputable def gradReSignal (tau1 ba bb fn : ℝ) : Fin 3 → ℝ
  | 0 => 2 * Real.pi * fn * (-ba * Real.sin (2 * Real.pi * fn * tau1) + bb * Real.cos (2 * Real.pi * fn * tau1))
  | 1 => Real.cos (2 * Real.pi * fn * tau1)
  | 2 => Real.sin (2 * Real.pi * fn * tau1)

/-- Single-subcarrier imaginary-part signal gradient $\nabla_{(\tau_1,\beta_a,\beta_b)} \operatorname{Im}(\beta_1 e^{-j 2\pi f_n \tau_1})$. -/
noncomputable def gradImSignal (tau1 ba bb fn : ℝ) : Fin 3 → ℝ
  | 0 => 2 * Real.pi * fn * (-bb * Real.sin (2 * Real.pi * fn * tau1) - ba * Real.cos (2 * Real.pi * fn * tau1))
  | 1 => -Real.sin (2 * Real.pi * fn * tau1)
  | 2 => Real.cos (2 * Real.pi * fn * tau1)

/-- A $3 \times 3$ multi-subcarrier Fisher Information Matrix entry $[\mathbf{J}(\mathbf{w})]_{i, j}$. -/
noncomputable def fimEntry (N : ℕ) (sigmaSq tau1 ba bb : ℝ) (w f : ℕ → ℝ) (i j : Fin 3) : ℝ :=
  (2 / sigmaSq) * ∑ n ∈ range N, w n *
    (gradReSignal tau1 ba bb (f n) i * gradReSignal tau1 ba bb (f n) j +
     gradImSignal tau1 ba bb (f n) i * gradImSignal tau1 ba bb (f n) j)

/-- From the exact trigonometric signal derivatives across all $N$ subcarriers:
1. Every entry of $\mathbf{J}(\mathbf{w})$ is strictly independent of target delay $\tau_1$;
2. $D(\mathbf{w}, \mathbf{f}) = \frac{1}{2 W} \sum_{n,m} w_n w_m (f_n - f_m)^2 \ge 0$;
3. The explicit inverse column $\mathbf{v}$ solves $\mathbf{J}(\mathbf{w}) \mathbf{v} = \mathbf{e}_0$ with
   ranging CRB $v_0 = \frac{\sigma^2}{8 \pi^2 (\beta_a^2 + \beta_b^2) D(\mathbf{w}, \mathbf{f})}$. -/
theorem L2_1_multi_subcarrier_fim_schur_crb (N : ℕ) (sigmaSq tau1 ba bb : ℝ) (w f : ℕ → ℝ)
    (hsigma : 0 < sigmaSq) (hbeta : ba ^ 2 + bb ^ 2 ≠ 0)
    (hw : ∀ n ∈ range N, 0 ≤ w n) (hW : 0 < ∑ n ∈ range N, w n)
    (hD : crbDenomD N w f ≠ 0) :
    let W := ∑ n ∈ range N, w n
    let S1 := ∑ n ∈ range N, w n * f n
    let D := crbDenomD N w f
    let v0 := sigmaSq / (8 * Real.pi ^ 2 * (ba ^ 2 + bb ^ 2) * D)
    let v1 := -(2 * Real.pi * bb * S1 / W) * v0
    let v2 := (2 * Real.pi * ba * S1 / W) * v0
    (D = (∑ n ∈ range N, ∑ m ∈ range N, w n * w m * (f n - f m) ^ 2) / (2 * W)) ∧
    (0 ≤ D) ∧
    (fimEntry N sigmaSq tau1 ba bb w f 0 0 * v0 +
      fimEntry N sigmaSq tau1 ba bb w f 0 1 * v1 +
      fimEntry N sigmaSq tau1 ba bb w f 0 2 * v2 = 1) ∧
    (fimEntry N sigmaSq tau1 ba bb w f 1 0 * v0 +
      fimEntry N sigmaSq tau1 ba bb w f 1 1 * v1 +
      fimEntry N sigmaSq tau1 ba bb w f 1 2 * v2 = 0) ∧
    (fimEntry N sigmaSq tau1 ba bb w f 2 0 * v0 +
      fimEntry N sigmaSq tau1 ba bb w f 2 1 * v1 +
      fimEntry N sigmaSq tau1 ba bb w f 2 2 * v2 = 0) := by
  dsimp only
  set W : ℝ := ∑ n ∈ range N, w n with hW_def
  set S1 : ℝ := ∑ n ∈ range N, w n * f n with hS1_def
  set S2 : ℝ := ∑ n ∈ range N, w n * f n ^ 2 with hS2_def
  have hW0 : W ≠ 0 := ne_of_gt hW
  have hsig0 : sigmaSq ≠ 0 := ne_of_gt hsigma
  have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hD_dbl : crbDenomD N w f =
      (∑ n ∈ range N, ∑ m ∈ range N, w n * w m * (f n - f m) ^ 2) / (2 * W) := by
    unfold crbDenomD
    rw [← hW_def, ← hS1_def, ← hS2_def]
    have h2W : 2 * W ≠ 0 := mul_ne_zero (by norm_num) hW0
    rw [eq_div_iff h2W]
    have hL : (S2 - S1 ^ 2 / W) * (2 * W) = 2 * S2 * W - 2 * S1 ^ 2 := by
      field_simp [hW0]
    rw [hL, hW_def, hS1_def, hS2_def]
    have hR : ∑ n ∈ range N, ∑ m ∈ range N, w n * w m * (f n - f m) ^ 2 =
        ∑ n ∈ range N, ∑ m ∈ range N,
          (w n * f n ^ 2 * w m - 2 * (w n * f n) * (w m * f m) + w n * (w m * f m ^ 2)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hR]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hD_nn : 0 ≤ crbDenomD N w f := by
    rw [hD_dbl]
    apply div_nonneg
    · refine Finset.sum_nonneg fun n hn => Finset.sum_nonneg fun m hm => ?_
      exact mul_nonneg (mul_nonneg (hw n hn) (hw m hm)) (sq_nonneg _)
    · linarith
  have hJ00 : fimEntry N sigmaSq tau1 ba bb w f 0 0 =
      (2 / sigmaSq) * (4 * Real.pi ^ 2 * (ba ^ 2 + bb ^ 2) * S2) := by
    unfold fimEntry
    congr 1
    rw [hS2_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold gradReSignal gradImSignal
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * f n * tau1)
    linear_combination 4 * Real.pi ^ 2 * w n * f n ^ 2 * (ba ^ 2 + bb ^ 2) * hcs
  have hJ01 : fimEntry N sigmaSq tau1 ba bb w f 0 1 = (2 / sigmaSq) * (2 * Real.pi * bb * S1) := by
    unfold fimEntry
    congr 1
    rw [hS1_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold gradReSignal gradImSignal
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * f n * tau1)
    linear_combination 2 * Real.pi * bb * w n * f n * hcs
  have hJ10 : fimEntry N sigmaSq tau1 ba bb w f 1 0 = (2 / sigmaSq) * (2 * Real.pi * bb * S1) := by
    unfold fimEntry
    congr 1
    rw [hS1_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold gradReSignal gradImSignal
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * f n * tau1)
    linear_combination 2 * Real.pi * bb * w n * f n * hcs
  have hJ02 : fimEntry N sigmaSq tau1 ba bb w f 0 2 = (2 / sigmaSq) * (-2 * Real.pi * ba * S1) := by
    unfold fimEntry
    congr 1
    rw [hS1_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold gradReSignal gradImSignal
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * f n * tau1)
    linear_combination -2 * Real.pi * ba * w n * f n * hcs
  have hJ20 : fimEntry N sigmaSq tau1 ba bb w f 2 0 = (2 / sigmaSq) * (-2 * Real.pi * ba * S1) := by
    unfold fimEntry
    congr 1
    rw [hS1_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold gradReSignal gradImSignal
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * f n * tau1)
    linear_combination -2 * Real.pi * ba * w n * f n * hcs
  have hJ11 : fimEntry N sigmaSq tau1 ba bb w f 1 1 = (2 / sigmaSq) * W := by
    unfold fimEntry gradReSignal gradImSignal
    rw [hW_def]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * f n * tau1)
    linear_combination w n * hcs
  have hJ22 : fimEntry N sigmaSq tau1 ba bb w f 2 2 = (2 / sigmaSq) * W := by
    unfold fimEntry gradReSignal gradImSignal
    rw [hW_def]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * f n * tau1)
    linear_combination w n * hcs
  have hJ12 : fimEntry N sigmaSq tau1 ba bb w f 1 2 = 0 := by
    unfold fimEntry gradReSignal gradImSignal
    have hz : ∑ n ∈ range N, w n *
        (Real.cos (2 * Real.pi * f n * tau1) * Real.sin (2 * Real.pi * f n * tau1) +
         -Real.sin (2 * Real.pi * f n * tau1) * Real.cos (2 * Real.pi * f n * tau1)) = 0 :=
      Finset.sum_eq_zero fun _ _ => by ring
    rw [hz, mul_zero]
  have hJ21 : fimEntry N sigmaSq tau1 ba bb w f 2 1 = 0 := by
    unfold fimEntry gradReSignal gradImSignal
    have hz : ∑ n ∈ range N, w n *
        (Real.sin (2 * Real.pi * f n * tau1) * Real.cos (2 * Real.pi * f n * tau1) +
         Real.cos (2 * Real.pi * f n * tau1) * -Real.sin (2 * Real.pi * f n * tau1)) = 0 :=
      Finset.sum_eq_zero fun _ _ => by ring
    rw [hz, mul_zero]
  rw [hJ00, hJ01, hJ02, hJ10, hJ11, hJ12, hJ20, hJ21, hJ22]
  have hden8 : 8 * Real.pi ^ 2 * (ba ^ 2 + bb ^ 2) * crbDenomD N w f ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi0)) hbeta) hD
  have hD_def : crbDenomD N w f = S2 - S1 ^ 2 / W := rfl
  refine ⟨hD_dbl, hD_nn, ?_, ?_, ?_⟩
  · rw [hD_def] at hD hden8 ⊢
    have hS2W : S2 * W - S1 ^ 2 ≠ 0 := by
      intro h0
      apply hD
      field_simp [hW0]
      linarith
    field_simp [hsig0, hW0, hden8, hS2W]
    ring
  · field_simp [hsig0, hW0, hden8]
    ring
  · field_simp [hsig0, hW0, hden8]
    ring

/-! ## 2. Two-ring QPSK moments and finite-N coefficient inequalities (L2_2) -/

/-- Exact kurtosis $\kappa(\varepsilon) = \frac{2(1+\varepsilon^4)}{(1+\varepsilon^2)^2}$ of 8-point two-ring QPSK $\mathcal{S}_\varepsilon$. -/
noncomputable def twoRingKurtosis (eps : ℝ) : ℝ :=
  2 * (1 + eps ^ 4) / (1 + eps ^ 2) ^ 2

/-- Power and kurtosis identities, a positive separation constant, and coefficient
comparisons at N = 4 and N ≥ 5. The negative fourth powers correspond to phases
rotated by π/4. This statement uses scalars and does not construct the random vector. -/
theorem L2_2_two_ring_qpsk_finite_N_refutation (eps : ℝ) (heps0 : 0 < eps) (N : ℕ) (hN : 5 ≤ N) :
    let cSq := 2 / (1 + eps ^ 2)
    ((4 * (cSq * eps ^ 2) + 4 * (cSq * 1)) / 8 = 1) ∧
    (twoRingKurtosis eps = 2 - 4 * eps ^ 2 / (1 + eps ^ 2) ^ 2 ∧ twoRingKurtosis eps < 2) ∧
    ((4 * (cSq ^ 2 * (-eps ^ 4)) + 4 * (cSq ^ 2 * (-1))) / 8 = -twoRingKurtosis eps) ∧
    (0 < (2 - Real.sqrt 2) / 2) ∧
    ((8 : ℝ) / (5 * (1 - Real.sqrt (2 / 5))) < 24 / 5) ∧
    (8 * (N : ℝ) / (((N : ℝ) ^ 2 - 1) * (1 - Real.sqrt (6 / ((N : ℝ) ^ 2 - 1)))) <
      3 * (N : ℝ) * ((N : ℝ) + 2) / ((N : ℝ) ^ 2 - 1)) := by
  dsimp only
  have h1p : 0 < 1 + eps ^ 2 := by positivity
  have h1p_ne : 1 + eps ^ 2 ≠ 0 := ne_of_gt h1p
  have hpow1 : (4 * (2 / (1 + eps ^ 2) * eps ^ 2) + 4 * (2 / (1 + eps ^ 2) * 1)) / 8 = 1 := by
    field_simp [h1p_ne]
    ring
  have hkurt_eq : twoRingKurtosis eps = 2 - 4 * eps ^ 2 / (1 + eps ^ 2) ^ 2 := by
    unfold twoRingKurtosis
    field_simp [h1p_ne]
    ring
  have hkurt_lt : twoRingKurtosis eps < 2 := by
    rw [hkurt_eq]
    have hpos : 0 < 4 * eps ^ 2 / (1 + eps ^ 2) ^ 2 := div_pos (by positivity) (by positivity)
    linarith
  have hpseudo4 :
      (4 * ((2 / (1 + eps ^ 2)) ^ 2 * (-eps ^ 4)) + 4 * ((2 / (1 + eps ^ 2)) ^ 2 * (-1))) / 8 =
      -twoRingKurtosis eps := by
    unfold twoRingKurtosis
    field_simp [h1p_ne]
    ring
  have hanti : 0 < (2 - Real.sqrt 2) / 2 := by
    have hs2 : Real.sqrt 2 < 2 := by
      calc Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 2 := Real.sqrt_sq (by norm_num)
    linarith
  have hN4_gap : (8 : ℝ) / (5 * (1 - Real.sqrt (2 / 5))) < 24 / 5 := by
    have hsq : Real.sqrt (2 / 5) < 2 / 3 := by
      calc Real.sqrt (2 / 5) < Real.sqrt ((2 / 3) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 2 / 3 := Real.sqrt_sq (by norm_num)
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hN5_gap :
      8 * (N : ℝ) / (((N : ℝ) ^ 2 - 1) * (1 - Real.sqrt (6 / ((N : ℝ) ^ 2 - 1)))) <
      3 * (N : ℝ) * ((N : ℝ) + 2) / ((N : ℝ) ^ 2 - 1) := by
    have hNr : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
    have hfrac : 6 / ((N : ℝ) ^ 2 - 1) ≤ (1 / 2) ^ 2 := by
      rw [div_le_iff₀ hN2pos]
      nlinarith
    have hsqrt : Real.sqrt (6 / ((N : ℝ) ^ 2 - 1)) ≤ 1 / 2 := by
      calc Real.sqrt (6 / ((N : ℝ) ^ 2 - 1))
          ≤ Real.sqrt ((1 / 2) ^ 2) := Real.sqrt_le_sqrt hfrac
        _ = 1 / 2 := Real.sqrt_sq (by norm_num)
    have hden_pos : 0 < ((N : ℝ) ^ 2 - 1) * (1 - Real.sqrt (6 / ((N : ℝ) ^ 2 - 1))) :=
      mul_pos hN2pos (by linarith)
    have hprod : 0 < (N : ℝ) * ((N : ℝ) ^ 2 - 1) := mul_pos hNpos hN2pos
    have hle16 :
        8 * (N : ℝ) / (((N : ℝ) ^ 2 - 1) * (1 - Real.sqrt (6 / ((N : ℝ) ^ 2 - 1)))) ≤
        16 * (N : ℝ) / ((N : ℝ) ^ 2 - 1) := by
      rw [div_le_div_iff₀ hden_pos hN2pos]
      nlinarith
    have hlt : 16 * (N : ℝ) / ((N : ℝ) ^ 2 - 1) < 3 * (N : ℝ) * ((N : ℝ) + 2) / ((N : ℝ) ^ 2 - 1) := by
      rw [div_lt_div_iff₀ hN2pos hN2pos]
      have hcoeff : (16 : ℝ) < 3 * ((N : ℝ) + 2) := by linarith
      have hmul := mul_lt_mul_of_pos_right hcoeff hprod
      linarith
    linarith
  exact ⟨hpow1, ⟨hkurt_eq, hkurt_lt⟩, hpseudo4, hanti, hN4_gap, hN5_gap⟩

/-! ## 3. State counts and the N = 5 truncation ratio (L2_3) -/

def qpskRe : Fin 4 → ℤ
  | 0 => 1 | 1 => 0 | 2 => -1 | 3 => 0

def qpskIm : Fin 4 → ℤ
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => -1

def H4Int : Fin 4 → Fin 4 → ℤ
  | 0, 0 => 1  | 0, 1 => -1 | 0, 2 => 1  | 0, 3 => -1
  | 1, 0 => 1  | 1, 1 => 1  | 1, 2 => -1 | 1, 3 => -1
  | 2, 0 => 1  | 2, 1 => 1  | 2, 2 => 1  | 2, 3 => 1
  | 3, 0 => 1  | 3, 1 => -1 | 3, 2 => -1 | 3, 3 => 1

abbrev QPSK4 := Fin 4 × Fin 4 × Fin 4 × Fin 4

def rowPow4 (st : QPSK4) (r : Fin 4) : ℤ :=
  let (a, b, c, d) := st
  let re := H4Int r 0 * qpskRe a + H4Int r 1 * qpskRe b + H4Int r 2 * qpskRe c + H4Int r 3 * qpskRe d
  let im := H4Int r 0 * qpskIm a + H4Int r 1 * qpskIm b + H4Int r 2 * qpskIm c + H4Int r 3 * qpskIm d
  re * re + im * im

def w4Vec (st : QPSK4) : Fin 5 → ℤ
  | 0 => rowPow4 st 0 | 1 => rowPow4 st 1 | 2 => rowPow4 st 2 | 3 => 4 | 4 => rowPow4 st 3

def dS1_20 (st : QPSK4) : ℤ :=
  0 * w4Vec st 0 + 1 * w4Vec st 1 + 2 * w4Vec st 2 + 3 * w4Vec st 3 + 4 * w4Vec st 4 - 40

def dS2_100 (st : QPSK4) : ℤ :=
  0 * w4Vec st 0 + 1 * w4Vec st 1 + 4 * w4Vec st 2 + 9 * w4Vec st 3 + 16 * w4Vec st 4 - 120

def isUnperturbed (st : QPSK4) : Bool :=
  w4Vec st 0 == 4 && w4Vec st 1 == 4 && w4Vec st 2 == 4 && w4Vec st 3 == 4 && w4Vec st 4 == 4

def isW1 (st : QPSK4) : Bool :=
  w4Vec st 0 == 10 && w4Vec st 1 == 2 && w4Vec st 2 == 2 && w4Vec st 3 == 4 && w4Vec st 4 == 2

def colNormGtOneCert (st : QPSK4) : Bool :=
  let a := dS1_20 st
  let b := dS2_100 st
  let c0 := (5 * b - 10 * a) ^ 2 + 9 * (4 * b - 12 * a) ^ 2
  let c2 := 4721 * a ^ 2
  decide (40000 < c0) || decide (1638400 < c2)

def sumFin4 (f : Fin 4 → Nat) : Nat := f 0 + f 1 + f 2 + f 3

def sumQPSK4 (f : QPSK4 → Nat) : Nat :=
  sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => f (a, b, c, d)

noncomputable def w1Profile : ℕ → ℝ
  | 0 => 5 / 2 | 1 => 1 / 2 | 2 => 1 / 2 | 3 => 1 | 4 => 1 / 2 | _ => 0

noncomputable def unifProfile : ℕ → ℝ := fun _ => 1

noncomputable def freqGrid5 : ℕ → ℝ := fun n => (n : ℝ) / 5

/-- Exact counts (64, 32, 160) on the encoded 256 states, the ratio 214/221 for
the two specified profiles, and soundness of the column-norm test. The identification
with the original conditioning event is a separate proof obligation. -/
theorem L2_3_qpsk_N5_truncation_paradox :
    (sumQPSK4 (fun _ => 1) = 256) ∧
    (sumQPSK4 (fun st => if isUnperturbed st then 1 else 0) = 64) ∧
    (sumQPSK4 (fun st => if isW1 st then 1 else 0) = 32) ∧
    (sumQPSK4 (fun st => if !isUnperturbed st && !isW1 st && colNormGtOneCert st then 1 else 0) = 160) ∧
    (crbDenomD 5 unifProfile freqGrid5 = 2 / 5) ∧
    (crbDenomD 5 w1Profile freqGrid5 = 221 / 500) ∧
    ((64 : ℝ) / 96 * (crbDenomD 5 unifProfile freqGrid5 / crbDenomD 5 unifProfile freqGrid5) +
      (32 : ℝ) / 96 * (crbDenomD 5 unifProfile freqGrid5 / crbDenomD 5 w1Profile freqGrid5) = 214 / 221) ∧
    ((214 : ℝ) / 221 < 1) ∧
    (∀ st : QPSK4, colNormGtOneCert st = true →
      let dS1 : ℝ := (dS1_20 st : ℝ) / 20
      let dS2 : ℝ := (dS2_100 st : ℝ) / 100
      1 < ((5 / 2 : ℝ) * dS2 - dS1) ^ 2 + (Real.pi * (2 * dS2 - (6 / 5 : ℝ) * dS1)) ^ 2 ∨
      1 < (-(5 / (4 * Real.pi)) * dS1) ^ 2 + (-dS1) ^ 2) := by
  have hpart1 : sumQPSK4 (fun _ => 1) = 256 := by decide
  have hpart2 : sumQPSK4 (fun st => if isUnperturbed st then 1 else 0) = 64 := by decide
  have hpart3 : sumQPSK4 (fun st => if isW1 st then 1 else 0) = 32 := by decide
  have hpart4 : sumQPSK4 (fun st => if !isUnperturbed st && !isW1 st && colNormGtOneCert st then 1 else 0) = 160 := by
    decide
  have hD0 : crbDenomD 5 unifProfile freqGrid5 = 2 / 5 := by
    unfold crbDenomD unifProfile freqGrid5
    simp [Finset.sum_range_succ]
    norm_num
  have hD1 : crbDenomD 5 w1Profile freqGrid5 = 221 / 500 := by
    unfold crbDenomD w1Profile freqGrid5
    simp [Finset.sum_range_succ]
    norm_num
  have hratio :
      (64 : ℝ) / 96 * (crbDenomD 5 unifProfile freqGrid5 / crbDenomD 5 unifProfile freqGrid5) +
      (32 : ℝ) / 96 * (crbDenomD 5 unifProfile freqGrid5 / crbDenomD 5 w1Profile freqGrid5) = 214 / 221 := by
    rw [hD0, hD1]
    norm_num
  refine ⟨hpart1, hpart2, hpart3, hpart4, hD0, hD1, hratio, by norm_num, ?_⟩
  intro st hcert
  dsimp only
  unfold colNormGtOneCert at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcert
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi16 : Real.pi < 16 / 5 := by
    have h315 : Real.pi < 3.15 := Real.pi_lt_d2
    linarith
  have hpi_pos : 0 < Real.pi := by linarith
  have hpi0 : Real.pi ≠ 0 := ne_of_gt hpi_pos
  rcases hcert with hc0 | hc2
  · left
    have hc0R : (40000 : ℝ) < ((5 * (dS2_100 st : ℝ) - 10 * (dS1_20 st : ℝ)) ^ 2 +
        9 * (4 * (dS2_100 st : ℝ) - 12 * (dS1_20 st : ℝ)) ^ 2) := by
      exact_mod_cast hc0
    have h9 : 9 ≤ Real.pi ^ 2 := by nlinarith
    have hZ0 :
        ((5 / 2 : ℝ) * ((dS2_100 st : ℝ) / 100) - (dS1_20 st : ℝ) / 20) ^ 2 +
          (Real.pi * (2 * ((dS2_100 st : ℝ) / 100) - (6 / 5 : ℝ) * ((dS1_20 st : ℝ) / 20))) ^ 2 ≥
        ((5 * (dS2_100 st : ℝ) - 10 * (dS1_20 st : ℝ)) ^ 2 +
          9 * (4 * (dS2_100 st : ℝ) - 12 * (dS1_20 st : ℝ)) ^ 2) / 40000 := by
      have hrew1 : ((5 / 2 : ℝ) * ((dS2_100 st : ℝ) / 100) - (dS1_20 st : ℝ) / 20) ^ 2 =
          (5 * (dS2_100 st : ℝ) - 10 * (dS1_20 st : ℝ)) ^ 2 / 40000 := by ring
      have hrew2 : (Real.pi * (2 * ((dS2_100 st : ℝ) / 100) - (6 / 5 : ℝ) * ((dS1_20 st : ℝ) / 20))) ^ 2 =
          Real.pi ^ 2 * ((4 * (dS2_100 st : ℝ) - 12 * (dS1_20 st : ℝ)) ^ 2 / 40000) := by ring
      rw [hrew1, hrew2]
      have hnn : 0 ≤ (4 * (dS2_100 st : ℝ) - 12 * (dS1_20 st : ℝ)) ^ 2 / 40000 := by positivity
      nlinarith
    linarith
  · right
    have hc2R : (1638400 : ℝ) < 4721 * (dS1_20 st : ℝ) ^ 2 := by exact_mod_cast hc2
    have hinv : (25 : ℝ) / 256 < 1 / Real.pi ^ 2 := by
      rw [div_lt_div_iff₀ (by norm_num) (sq_pos_of_pos hpi_pos)]
      nlinarith
    have hrew : (-(5 / (4 * Real.pi)) * ((dS1_20 st : ℝ) / 20)) ^ 2 + (-((dS1_20 st : ℝ) / 20)) ^ 2 =
        ((25 / 16) * (1 / Real.pi ^ 2) + 1) * ((dS1_20 st : ℝ) ^ 2 / 400) := by
      field_simp [hpi0]
      ring
    have hbound : (25 / 16 : ℝ) * (25 / 256) + 1 ≤ (25 / 16) * (1 / Real.pi ^ 2) + 1 := by nlinarith
    have hconst : ((25 / 16 : ℝ) * (25 / 256) + 1) * ((dS1_20 st : ℝ) ^ 2 / 400) =
        4721 * (dS1_20 st : ℝ) ^ 2 / 1638400 := by ring
    have hZ2 : 4721 * (dS1_20 st : ℝ) ^ 2 / 1638400 ≤
        (-(5 / (4 * Real.pi)) * ((dS1_20 st : ℝ) / 20)) ^ 2 + (-((dS1_20 st : ℝ) / 20)) ^ 2 := by
      rw [hrew, ← hconst]
      exact mul_le_mul_of_nonneg_right hbound (by positivity)
    linarith

/-! ## 4. All-$N$ Birkhoff Doubly-Stochastic Rearrangement & Operator-Commutator Coupling (`L2_4`, `L2_5`) -/

/-- Doubly-stochastic non-negative matrix predicate on `range N × range N`. -/
def IsDoublyStochastic (N : ℕ) (B : ℕ → ℕ → ℝ) : Prop :=
  (∀ k < N, ∀ n < N, 0 ≤ B k n) ∧
  (∀ k < N, ∑ n ∈ range N, B k n = 1) ∧
  (∀ n < N, ∑ k ∈ range N, B k n = 1)

/-- Mean frequency $\mu_k = (\mathbf{B}\mathbf{f})_k = \sum_{n=0}^{N-1} B_{k,n} f_n$. -/
noncomputable def meanFreq (N : ℕ) (B : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ n ∈ range N, B k n * f n

/-- RMS frequency dispersion $S_{\mathrm{rms}}(B, f) = \sum_{k=0}^{N-1}\sum_{n=0}^{N-1} B_{k,n}(f_n - \mu_k)^2$. -/
noncomputable def sRmsDispersion (N : ℕ) (B : ℕ → ℕ → ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range N, ∑ n ∈ range N, B k n * (f n - meanFreq N B f k) ^ 2

/-- All-$N$ Doubly-Stochastic Tail Majorization:
for every doubly-stochastic `B`, every monotone nondecreasing `f` (`i ≤ j < N → f i ≤ f j`),
and every cutoff `r ≤ N`, `∑_{k=r}^{N-1} (Bf)_k ≤ ∑_{k=r}^{N-1} f_k` (with equality at `r = 0`). -/
theorem L2_4_birkhoff_tail_majorization (N : ℕ) (B : ℕ → ℕ → ℝ) (f : ℕ → ℝ)
    (hDS : IsDoublyStochastic N B)
    (hf_mono : ∀ i j, i ≤ j → j < N → f i ≤ f j) :
    (∑ k ∈ range N, meanFreq N B f k = ∑ n ∈ range N, f n) ∧
    (∀ r ≤ N, ∑ k ∈ Ico r N, meanFreq N B f k ≤ ∑ n ∈ Ico r N, f n) := by
  have htotal : ∑ k ∈ range N, meanFreq N B f k = ∑ n ∈ range N, f n := by
    unfold meanFreq
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [← Finset.sum_mul, hDS.2.2 n (mem_range.mp hn), one_mul]
  refine ⟨htotal, ?_⟩
  intro r hrN
  by_cases hr_eq : r = N
  · subst hr_eq
    simp
  · have hr_lt : r < N := Nat.lt_of_le_of_ne hrN hr_eq
    let w : ℕ → ℝ := fun n => ∑ k ∈ Ico r N, B k n
    have hw_nn : ∀ n < N, 0 ≤ w n := fun n hn =>
      Finset.sum_nonneg fun k hk => hDS.1 k (mem_Ico.mp hk).2 n hn
    have hw_le1 : ∀ n < N, w n ≤ 1 := by
      intro n hn
      dsimp only [w]
      calc ∑ k ∈ Ico r N, B k n
          ≤ ∑ k ∈ range N, B k n := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k hk _ => hDS.1 k (mem_range.mp hk) n hn)
            intro k hk
            exact mem_range.mpr (mem_Ico.mp hk).2
        _ = 1 := hDS.2.2 n hn
    have hw_sum : ∑ n ∈ range N, w n = (N : ℝ) - (r : ℝ) := by
      dsimp only [w]
      rw [Finset.sum_comm]
      have h1 : ∀ k ∈ Ico r N, ∑ n ∈ range N, B k n = 1 := fun k hk => hDS.2.1 k (mem_Ico.mp hk).2
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      exact Nat.cast_sub hrN
    have hLHS : ∑ k ∈ Ico r N, meanFreq N B f k = ∑ n ∈ range N, w n * f n := by
      unfold meanFreq
      dsimp only [w]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => (Finset.sum_mul _ _ _).symm
    rw [hLHS]
    have hshift_L : ∑ n ∈ range N, w n * f n =
        f r * ((N : ℝ) - (r : ℝ)) + ∑ n ∈ range N, w n * (f n - f r) := by
      have hp : ∑ n ∈ range N, w n * (f n - f r) =
          (∑ n ∈ range N, w n * f n) - f r * (∑ n ∈ range N, w n) := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hp, hw_sum]
      ring
    have hshift_R : ∑ n ∈ Ico r N, f n =
        f r * ((N : ℝ) - (r : ℝ)) + ∑ n ∈ Ico r N, (f n - f r) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hrN]
      ring
    rw [hshift_L, hshift_R]
    suffices hdiff : ∑ n ∈ range N, w n * (f n - f r) - ∑ n ∈ Ico r N, (f n - f r) ≤ 0 by
      linarith
    rw [← Finset.sum_range_add_sum_Ico (fun n => w n * (f n - f r)) hrN]
    have hcomb :
        (∑ n ∈ range r, w n * (f n - f r) + ∑ n ∈ Ico r N, w n * (f n - f r)) -
          ∑ n ∈ Ico r N, (f n - f r) =
        (∑ n ∈ range r, w n * (f n - f r)) +
          ∑ n ∈ Ico r N, (w n - 1) * (f n - f r) := by
      have h2 : ∑ n ∈ Ico r N, w n * (f n - f r) - ∑ n ∈ Ico r N, (f n - f r) =
          ∑ n ∈ Ico r N, (w n - 1) * (f n - f r) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      linarith
    rw [hcomb]
    have hlow_np : ∑ n ∈ range r, w n * (f n - f r) ≤ 0 := by
      refine Finset.sum_nonpos fun n hn => ?_
      have hnr : n < r := mem_range.mp hn
      have hfn : f n ≤ f r := hf_mono n r (Nat.le_of_lt hnr) hr_lt
      exact mul_nonpos_of_nonneg_of_nonpos (hw_nn n (by omega)) (by linarith)
    have hhigh_np : ∑ n ∈ Ico r N, (w n - 1) * (f n - f r) ≤ 0 := by
      refine Finset.sum_nonpos fun n hn => ?_
      have hrn : r ≤ n := (mem_Ico.mp hn).1
      have hnN : n < N := (mem_Ico.mp hn).2
      have hfn : f r ≤ f n := hf_mono r n hrn hnN
      have hwn : w n ≤ 1 := hw_le1 n hnN
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith

/-- Rearrangement against any increasing grid test function. -/
theorem monotone_pairing (N : ℕ) (B : ℕ → ℕ → ℝ) (f g : ℕ → ℝ)
    (hDS : IsDoublyStochastic N B)
    (hf_mono : ∀ i j, i ≤ j → j < N → f i ≤ f j)
    (hg_mono : ∀ i j, i ≤ j → j < N → g i ≤ g j) :
    ∑ k ∈ range N, g k * (meanFreq N B f k - f k) ≤ 0 := by
  set mu : ℕ → ℝ := meanFreq N B f with hmu_def
  have hmaj := L2_4_birkhoff_tail_majorization N B f hDS hf_mono
  have hrearr : ∑ k ∈ range N, g k * (mu k - f k) ≤ 0 := by
    let T : ℕ → ℝ := fun r => ∑ k ∈ Ico r N, (mu k - f k)
    have hT0 : T 0 = 0 := by
      dsimp only [T]
      rw [Nat.Ico_zero_eq_range, Finset.sum_sub_distrib, hmu_def, hmaj.1, sub_self]
    have hTN : T N = 0 := by
      dsimp only [T]
      simp
    have hT_nonpos : ∀ r ≤ N, T r ≤ 0 := by
      intro r hr
      dsimp only [T]
      rw [Finset.sum_sub_distrib]
      have hr_le := hmaj.2 r hr
      rw [← hmu_def] at hr_le
      linarith
    have hstep : ∀ k < N, mu k - f k = T k - T (k + 1) := by
      intro k hk
      dsimp only [T]
      have hcons := (Finset.sum_Ico_consecutive (fun j => mu j - f j) (Nat.le_succ k) (Nat.succ_le_of_lt hk)).symm
      rw [hcons, Nat.Ico_succ_singleton, Finset.sum_singleton]
      ring
    have habel : ∀ M ≤ N,
        ∑ k ∈ range M, g k * (T k - T (k + 1)) =
        g 0 * T 0 + (∑ r ∈ Ico 1 M, (g r - g (r - 1)) * T r) -
          (if M = 0 then g 0 * T 0 else g (M - 1) * T M) := by
      intro M
      induction M with
      | zero =>
        intro _
        simp
      | succ m ihm =>
        intro hmN
        rw [Finset.sum_range_succ, ihm (by omega)]
        cases m with
        | zero =>
          simp
          ring
        | succ q =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ q + 1)]
          simp only [Nat.add_sub_cancel]
          ring
    have hsum_eq : ∑ k ∈ range N, g k * (mu k - f k) =
        ∑ k ∈ range N, g k * (T k - T (k + 1)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hstep k (mem_range.mp hk)]
    rw [hsum_eq, habel N le_rfl]
    by_cases hN0 : N = 0
    · subst hN0
      simp
    · simp only [hN0, ↓reduceIte, hT0, hTN, mul_zero, zero_add, sub_zero]
      refine Finset.sum_nonpos fun r hr => ?_
      have hr1 : 1 ≤ r := (mem_Ico.mp hr).1
      have hrN : r < N := (mem_Ico.mp hr).2
      have hinc : g (r - 1) ≤ g r := hg_mono (r - 1) r (by omega) hrN
      have hTr : T r ≤ 0 := hT_nonpos r (Nat.le_of_lt hrN)
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hTr
  exact hrearr

/-- Dispersion, mean-frequency coupling, and a squared Lipschitz difference bound
for doubly stochastic B under the two order assumptions. The full C^2 pairing
in Lemma F6_L2 also requires cancellation against a test function. -/
theorem L2_5_birkhoff_rearrangement_and_commutator (N : ℕ) (B : ℕ → ℕ → ℝ) (f : ℕ → ℝ)
    (hDS : IsDoublyStochastic N B)
    (hf_mono : ∀ i j, i ≤ j → j < N → f i ≤ f j)
    (hmu_mono : ∀ i j, i ≤ j → j < N → meanFreq N B f i ≤ meanFreq N B f j) :
    (sRmsDispersion N B f = (∑ n ∈ range N, f n ^ 2) - ∑ k ∈ range N, meanFreq N B f k ^ 2) ∧
    (∑ k ∈ range N, (meanFreq N B f k - f k) ^ 2 ≤ sRmsDispersion N B f) ∧
    (∀ (c : ℝ → ℝ) (L1 : ℝ), 0 ≤ L1 → (∀ x y, |c x - c y| ≤ L1 * |x - y|) →
      ∑ k ∈ range N, ∑ n ∈ range N, B k n * (c (f n) - c (f k)) ^ 2 ≤
        2 * L1 ^ 2 * sRmsDispersion N B f) := by
  set mu : ℕ → ℝ := meanFreq N B f with hmu_def
  have hvar_id : sRmsDispersion N B f = (∑ n ∈ range N, f n ^ 2) - ∑ k ∈ range N, mu k ^ 2 := by
    unfold sRmsDispersion
    rw [← hmu_def]
    have hrow_var : ∀ k ∈ range N,
        ∑ n ∈ range N, B k n * (f n - mu k) ^ 2 = (∑ n ∈ range N, B k n * f n ^ 2) - mu k ^ 2 := by
      intro k hk
      have hkN : k < N := mem_range.mp hk
      have hexp : ∑ n ∈ range N, B k n * (f n - mu k) ^ 2 =
          (∑ n ∈ range N, B k n * f n ^ 2) - 2 * mu k * (∑ n ∈ range N, B k n * f n) +
            mu k ^ 2 * (∑ n ∈ range N, B k n) := by
        have hpt : ∑ n ∈ range N, B k n * (f n - mu k) ^ 2 =
            ∑ n ∈ range N, (B k n * f n ^ 2 - 2 * mu k * (B k n * f n) + mu k ^ 2 * B k n) :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [hpt]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hmu_k : ∑ n ∈ range N, B k n * f n = mu k := rfl
      rw [hexp, hmu_k, hDS.2.1 k hkN]
      ring
    rw [Finset.sum_congr rfl hrow_var, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [← Finset.sum_mul, hDS.2.2 n (mem_range.mp hn), one_mul]
  have hrearr : ∑ k ∈ range N, mu k * (mu k - f k) ≤ 0 :=
    monotone_pairing N B f mu hDS hf_mono hmu_mono
  have hmean_bound : ∑ k ∈ range N, (mu k - f k) ^ 2 ≤ sRmsDispersion N B f := by
    have hid : ∑ k ∈ range N, (mu k - f k) ^ 2 =
        ((∑ n ∈ range N, f n ^ 2) - ∑ k ∈ range N, mu k ^ 2) +
          2 * ∑ k ∈ range N, mu k * (mu k - f k) := by
      have hpt : ∑ k ∈ range N, (mu k - f k) ^ 2 =
          (∑ k ∈ range N, f k ^ 2) - (∑ k ∈ range N, mu k ^ 2) +
            2 * ∑ k ∈ range N, (mu k ^ 2 - mu k * f k) := by
        have h1 : ∑ k ∈ range N, (mu k - f k) ^ 2 =
            ∑ k ∈ range N, (f k ^ 2 - mu k ^ 2 + 2 * (mu k ^ 2 - mu k * f k)) :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [h1]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h2 : ∑ k ∈ range N, (mu k ^ 2 - mu k * f k) = ∑ k ∈ range N, mu k * (mu k - f k) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hpt, h2]
    rw [hid, ← hvar_id]
    linarith
  refine ⟨hvar_id, hmean_bound, ?_⟩
  intro c L1 hL1 hlip
  have hpoint_lip : ∀ k ∈ range N,
      ∑ n ∈ range N, B k n * (c (f n) - c (f k)) ^ 2 ≤
      L1 ^ 2 * ∑ n ∈ range N, B k n * (f n - f k) ^ 2 := by
    intro k hk
    have hkN : k < N := mem_range.mp hk
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnN : n < N := mem_range.mp hn
    have hBnn : 0 ≤ B k n := hDS.1 k hkN n hnN
    have hl := hlip (f n) (f k)
    have hsq : (c (f n) - c (f k)) ^ 2 ≤ L1 ^ 2 * (f n - f k) ^ 2 := by
      have habs : |c (f n) - c (f k)| ^ 2 ≤ (L1 * |f n - f k|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hl 2
      rw [sq_abs, mul_pow, sq_abs] at habs
      exact habs
    have hmul := mul_le_mul_of_nonneg_left hsq hBnn
    linarith
  have hbias_var : ∀ k ∈ range N,
      ∑ n ∈ range N, B k n * (f n - f k) ^ 2 =
      (∑ n ∈ range N, B k n * (f n - mu k) ^ 2) + (mu k - f k) ^ 2 := by
    intro k hk
    have hkN : k < N := mem_range.mp hk
    have hpt : ∑ n ∈ range N, B k n * (f n - f k) ^ 2 =
        (∑ n ∈ range N, B k n * (f n - mu k) ^ 2) +
        2 * (mu k - f k) * ((∑ n ∈ range N, B k n * f n) - mu k * (∑ n ∈ range N, B k n)) +
        (mu k - f k) ^ 2 * (∑ n ∈ range N, B k n) := by
      have h1 : ∑ n ∈ range N, B k n * (f n - f k) ^ 2 =
          ∑ n ∈ range N,
            (B k n * (f n - mu k) ^ 2 +
             2 * (mu k - f k) * (B k n * f n - mu k * B k n) +
             (mu k - f k) ^ 2 * B k n) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [h1]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hmu_k : ∑ n ∈ range N, B k n * f n = mu k := rfl
    rw [hpt, hmu_k, hDS.2.1 k hkN]
    ring
  calc ∑ k ∈ range N, ∑ n ∈ range N, B k n * (c (f n) - c (f k)) ^ 2
      ≤ ∑ k ∈ range N, L1 ^ 2 * ∑ n ∈ range N, B k n * (f n - f k) ^ 2 :=
        Finset.sum_le_sum hpoint_lip
    _ = L1 ^ 2 * ∑ k ∈ range N, ∑ n ∈ range N, B k n * (f n - f k) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ = L1 ^ 2 * (sRmsDispersion N B f + ∑ k ∈ range N, (mu k - f k) ^ 2) := by
        rw [Finset.sum_congr rfl hbias_var, Finset.sum_add_distrib]
        rfl
    _ ≤ L1 ^ 2 * (sRmsDispersion N B f + sRmsDispersion N B f) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg L1)
    _ = 2 * L1 ^ 2 * sRmsDispersion N B f := by ring

/-! ## 5. Target Theorem (`TS2`): Finite Examples and Conditional Large-$N$ Bounds -/

/-- Combines the two-ring moment bound, the N = 5 ratio, the mean-frequency
bound, and two remainder estimates under the displayed hypotheses.
In particular, the dispersion condition is assumed here. -/
theorem TS2_ranging_crb_complete_dichotomy
    (eps : ℝ) (heps : 0 < eps) (N : ℕ) (hN : 5 ≤ N)
    (B : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (hDS : IsDoublyStochastic N B)
    (hf_mono : ∀ i j, i ≤ j → j < N → f i ≤ f j)
    (hmu_mono : ∀ i j, i ≤ j → j < N → meanFreq N B f i ≤ meanFreq N B f j)
    (gamma kappa C4 C1 C2 expTail : ℝ)
    (hgamma : 0 < gamma) (hkappa : kappa < 2) (_hC4 : 0 ≤ C4) (hexp : 0 < expTail)
    (hN_large : 4 * C4 / (gamma * (2 - kappa)) ≤ (N : ℝ))
    (hC2 : 8 * C1 / (gamma * (2 - kappa)) ≤ C2)
    (hS_collar : C2 * (N : ℝ) ^ 2 * expTail < sRmsDispersion N B f) :
    (twoRingKurtosis eps < 2) ∧
    ((64 : ℝ) / 96 * 1 + (32 : ℝ) / 96 * (crbDenomD 5 unifProfile freqGrid5 / crbDenomD 5 w1Profile freqGrid5) = 214 / 221 ∧
      (214 : ℝ) / 221 < 1) ∧
    (∑ k ∈ range N, (meanFreq N B f k - f k) ^ 2 ≤ sRmsDispersion N B f) ∧
    ((gamma / 4) * (2 - kappa) * ((N : ℝ) ^ 3)⁻¹ * sRmsDispersion N B f ≤
      (gamma / 2) * (2 - kappa) * ((N : ℝ) ^ 3)⁻¹ * sRmsDispersion N B f -
        C4 * ((N : ℝ) ^ 4)⁻¹ * sRmsDispersion N B f) ∧
    (2 * C1 * (N : ℝ)⁻¹ * expTail <
      (gamma / 4) * (2 - kappa) * ((N : ℝ) ^ 3)⁻¹ * sRmsDispersion N B f) := by
  have href := L2_2_two_ring_qpsk_finite_N_refutation eps heps N hN
  have hpar := L2_3_qpsk_N5_truncation_paradox
  have hbirk := L2_5_birkhoff_rearrangement_and_commutator N B f hDS hf_mono hmu_mono
  have hNr : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hgk : 0 < gamma * (2 - kappa) := mul_pos hgamma (by linarith)
  have hS_pos : 0 ≤ sRmsDispersion N B f := by
    unfold sRmsDispersion
    refine Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun n hn => ?_
    exact mul_nonneg (hDS.1 k (mem_range.mp hk) n (mem_range.mp hn)) (sq_nonneg _)
  have hrem :
      C4 * ((N : ℝ) ^ 4)⁻¹ * sRmsDispersion N B f ≤
      (gamma / 4) * (2 - kappa) * ((N : ℝ) ^ 3)⁻¹ * sRmsDispersion N B f := by
    have h4C4 : 4 * C4 ≤ (N : ℝ) * (gamma * (2 - kappa)) := (div_le_iff₀ hgk).mp hN_large
    have hden4 : (0 : ℝ) < 4 * (N : ℝ) ^ 4 := by positivity
    have hL : C4 * ((N : ℝ) ^ 4)⁻¹ * sRmsDispersion N B f =
        (4 * C4 * sRmsDispersion N B f) / (4 * (N : ℝ) ^ 4) := by
      field_simp [hN0]
    have hR : (gamma / 4) * (2 - kappa) * ((N : ℝ) ^ 3)⁻¹ * sRmsDispersion N B f =
        ((N : ℝ) * (gamma * (2 - kappa)) * sRmsDispersion N B f) / (4 * (N : ℝ) ^ 4) := by
      field_simp [hN0]
    rw [hL, hR]
    apply div_le_div_of_nonneg_right _ hden4.le
    exact mul_le_mul_of_nonneg_right h4C4 hS_pos
  have hbridge :
      2 * C1 * (N : ℝ)⁻¹ * expTail <
      (gamma / 4) * (2 - kappa) * ((N : ℝ) ^ 3)⁻¹ * sRmsDispersion N B f := by
    have h8C1 : 8 * C1 ≤ C2 * (gamma * (2 - kappa)) := (div_le_iff₀ hgk).mp hC2
    have h1 : 8 * C1 * (N : ℝ) ^ 2 * expTail ≤ C2 * (N : ℝ) ^ 2 * expTail * (gamma * (2 - kappa)) := by
      have hm := mul_le_mul_of_nonneg_right h8C1 (mul_nonneg (sq_nonneg (N : ℝ)) hexp.le)
      linarith
    have h2 : C2 * (N : ℝ) ^ 2 * expTail * (gamma * (2 - kappa)) <
        sRmsDispersion N B f * (gamma * (2 - kappa)) :=
      mul_lt_mul_of_pos_right hS_collar hgk
    have h3 : 8 * C1 * (N : ℝ) ^ 2 * expTail < sRmsDispersion N B f * (gamma * (2 - kappa)) :=
      lt_of_le_of_lt h1 h2
    have h4N3 : (0 : ℝ) < 4 * (N : ℝ) ^ 3 := by positivity
    have hL : 2 * C1 * (N : ℝ)⁻¹ * expTail =
        (8 * C1 * (N : ℝ) ^ 2 * expTail) / (4 * (N : ℝ) ^ 3) := by
      field_simp [hN0]
      ring
    have hR : (gamma / 4) * (2 - kappa) * ((N : ℝ) ^ 3)⁻¹ * sRmsDispersion N B f =
        (sRmsDispersion N B f * (gamma * (2 - kappa))) / (4 * (N : ℝ) ^ 3) := by
      field_simp [hN0]
    rw [hL, hR]
    exact div_lt_div_of_pos_right h3 h4N3
  refine ⟨href.2.1.2, ⟨?_, hpar.2.2.2.2.2.2.2.1⟩, hbirk.2.1, by linarith, hbridge⟩
  have hratio := hpar.2.2.2.2.2.2.1
  have hD0_ne : crbDenomD 5 unifProfile freqGrid5 ≠ 0 := by
    rw [hpar.2.2.2.2.1]
    norm_num
  rw [div_self hD0_ne] at hratio
  exact hratio

/-- For distinct frequencies the zero set of the dispersion consists precisely
of permutation matrices. Only entries in the N by N block are constrained. -/
theorem dispersion_zero_iff_permutation {N : ℕ} (B : ℕ → ℕ → ℝ) (f : ℕ → ℝ)
    (hDS : IsDoublyStochastic N B) (hf : ∀ i < N, ∀ j < N, f i = f j → i = j) :
    sRmsDispersion N B f = 0 ↔
      ∃ σ : Equiv.Perm (Fin N), ∀ k n : Fin N, B k n = if n = σ k then 1 else 0 := by
  classical
  have hrow (k : Fin N) : ∑ n : Fin N, B k n = 1 := by
    rw [Fin.sum_univ_eq_sum_range (B k) N]
    exact hDS.2.1 k k.isLt
  constructor
  · intro hz
    have hn (k : ℕ) (hk : k ∈ range N) (n : ℕ) (hn : n ∈ range N) :
        0 ≤ B k n * (f n - meanFreq N B f k) ^ 2 :=
      mul_nonneg (hDS.1 k (mem_range.mp hk) n (mem_range.mp hn)) (sq_nonneg _)
    have hs : ∀ k n : Fin N, B k n ≠ 0 → f n = meanFreq N B f k := by
      intro k n hne
      have hk := mem_range.mpr k.isLt
      have h0 := (sum_eq_zero_iff_of_nonneg (fun a ha => sum_nonneg (hn a ha))).mp hz k hk
      have h1 := (sum_eq_zero_iff_of_nonneg (hn k hk)).mp h0 n (mem_range.mpr n.isLt)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left hne))
    have hex : ∀ k : Fin N, ∃ n : Fin N, B k n ≠ 0 := by
      intro k
      by_contra! h
      have hh := hrow k
      simp [h] at hh
    choose σ hσ using hex
    have hoff : ∀ k n : Fin N, n ≠ σ k → B k n = 0 := by
      intro k n hne
      by_contra h
      exact hne (Fin.ext (hf n n.isLt (σ k) (σ k).isLt
        ((hs k n h).trans (hs k (σ k) (hσ k)).symm)))
    have hval : ∀ k : Fin N, B k (σ k) = 1 := by
      intro k
      have h := hrow k
      rwa [sum_eq_single_of_mem (σ k) (mem_univ _) (fun n _ hn => hoff k n hn)] at h
    have surj : Function.Surjective σ := by
      intro n
      by_contra! h
      have hh : ∑ k : Fin N, B k n = 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun k => B k n) N]
        exact hDS.2.2 n n.isLt
      rw [sum_eq_zero (fun k _ => hoff k n (Ne.symm (h k)))] at hh
      norm_num at hh
    refine ⟨Equiv.ofBijective σ (Finite.surjective_iff_bijective.mp surj), ?_⟩
    intro k n
    change B k n = if n = σ k then 1 else 0
    split
    · subst n
      exact hval _
    · exact hoff _ _ (by assumption)
  · rintro ⟨σ, hσ⟩
    unfold sRmsDispersion
    rw [← Fin.sum_univ_eq_sum_range (fun k => ∑ n ∈ range N, B k n *
      (f n - meanFreq N B f k) ^ 2) N]
    refine sum_eq_zero fun k _ => ?_
    have hmean : meanFreq N B f k = f (σ k) := by
      unfold meanFreq
      rw [← Fin.sum_univ_eq_sum_range (fun n => B k n * f n) N]
      simp [hσ]
    rw [← Fin.sum_univ_eq_sum_range (fun n => B k n * (f n - meanFreq N B f k) ^ 2) N]
    simp [hσ, hmean]

/-- A concrete strictly positive-margin input to the conditional scalar estimates in TS2.
The completely mixed matrix has dispersion 10, whereas the threshold is 5. -/
theorem ts2_mixed_witness :
    let B := fun _ _ : ℕ => (1 : ℝ) / 5
    let f := fun n : ℕ => (n : ℝ)
    IsDoublyStochastic 5 B ∧
    (∀ i j, i ≤ j → j < 5 → f i ≤ f j) ∧
    (∀ i j, i ≤ j → j < 5 → meanFreq 5 B f i ≤ meanFreq 5 B f j) ∧
    sRmsDispersion 5 B f = 10 ∧
    4 * (1 : ℝ) / (4 * (2 - 1)) ≤ 5 ∧ 8 * (1 : ℝ) / (4 * (2 - 1)) ≤ 2 ∧
    2 * (5 : ℝ) ^ 2 * (1 / 10) < sRmsDispersion 5 B f := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsDoublyStochastic
    norm_num
  · intro i j h _
    exact_mod_cast h
  · intro i j _ _
    exact le_rfl
  all_goals norm_num [sRmsDispersion, meanFreq, sum_range_succ]

end OFDMISAC.Paper2

#print axioms OFDMISAC.Paper2.L2_1_multi_subcarrier_fim_schur_crb
#print axioms OFDMISAC.Paper2.L2_2_two_ring_qpsk_finite_N_refutation
#print axioms OFDMISAC.Paper2.L2_3_qpsk_N5_truncation_paradox
#print axioms OFDMISAC.Paper2.L2_4_birkhoff_tail_majorization
#print axioms OFDMISAC.Paper2.L2_5_birkhoff_rearrangement_and_commutator
#print axioms OFDMISAC.Paper2.TS2_ranging_crb_complete_dichotomy
#print axioms OFDMISAC.Paper2.dispersion_zero_iff_permutation
#print axioms OFDMISAC.Paper2.ts2_mixed_witness

#print axioms OFDMISAC.Paper2.monotone_pairing
