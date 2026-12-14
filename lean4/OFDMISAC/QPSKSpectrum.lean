import RangingProbability

/-! # Spectral thresholds for the single-target QPSK experiment

We use the induced Euclidean norm, including the off-diagonal entry of
the nonsymmetric normalized perturbation. The sufficient upper bound
is the radical threshold in the manuscript.
-/

namespace OFDMISAC.Paper2.Ranging.Example
open Finset
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section

def Z (x y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![5/2*y-x, 0, -(5/(4*Real.pi))*x;
     0, 0, 0;
     Real.pi*(2*y-6/5*x), 0, -x]

private lemma energy_bound {M : Matrix (Fin 3) (Fin 3) ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x : Fin 3 → ℝ, (∑ i, ((M *ᵥ x) i)^2) ≤ r^2 * ∑ i, (x i)^2) :
    ‖M‖ ≤ r := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hr (fun x => ?_)
  change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3) M (WithLp.toLp 2 x.ofLp)‖ ≤ r * ‖x‖
  rw [Matrix.toEuclideanCLM_toLp]
  have he : ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ ^ 2 ≤ (r * ‖x‖)^2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simpa only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs] using h x.ofLp
  exact le_of_sq_le_sq he (mul_nonneg hr (norm_nonneg _))

private lemma column_bound (M : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    (∑ j, (M j i)^2) ≤ ‖M‖ ^ 2 := by
  let v : Fin 3 → ℝ := fun k => if k = i then 1 else 0
  have hv : ‖WithLp.toLp 2 v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [v]
  have hm := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3) M).le_opNorm (WithLp.toLp 2 v)
  rw [Matrix.toEuclideanCLM_toLp, Matrix.l2_opNorm_toEuclideanCLM] at hm
  have hh := pow_le_pow_left₀ (norm_nonneg _) hm 2
  rw [mul_pow, hv, mul_one, EuclideanSpace.norm_sq_eq] at hh
  simpa [Matrix.mulVec, dotProduct, v, Real.norm_eq_abs, sq_abs] using hh

theorem outside (x y : ℝ)
    (h : 1 < (5/2*y-x)^2 + (Real.pi*(2*y-6/5*x))^2 ∨
      1 < (-(5/(4*Real.pi))*x)^2 + (-x)^2) : 1 < ‖Z x y‖ := by
  have h1 : 1 < ‖Z x y‖ ^ 2 := by
    rcases h with h|h
    · apply lt_of_lt_of_le _ (column_bound _ 0)
      simpa [Fin.sum_univ_succ, Z] using h
    · apply lt_of_lt_of_le _ (column_bound _ 2)
      simpa [Fin.sum_univ_succ, Z] using h
  nlinarith [norm_nonneg (Z x y)]

def disc (p : ℝ) := 625 + 1000*p^2 + 144*p^4

def top (p : ℝ) := (25 + 20*p^2 + Real.sqrt (disc p)) / 2

def z1 := 7 / (40 * Real.pi) * Real.sqrt (top Real.pi)

private lemma disc_nonneg (p : ℝ) : 0 ≤ disc p := by unfold disc; positivity

private lemma top_pos (p : ℝ) : 0 < top p := by unfold top; positivity

theorem z1_range : 0 < z1 ∧ z1 < 1 := by
  have hp := Real.pi_pos
  have ht := top_pos Real.pi
  have hb : Real.sqrt (disc Real.pi) ≤ 25 + 20 * Real.pi^2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    unfold disc
    nlinarith [show 0 ≤ Real.pi^4 by positivity]
  have hs : top Real.pi ≤ 25 + 20 * Real.pi^2 := by unfold top; linarith
  unfold z1
  constructor
  · positivity
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ 40 * Real.pi by positivity)
    rw [← mul_assoc, mul_div_cancel₀ _ (by positivity), mul_one]
    have hsq := Real.sq_sqrt ht.le
    nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi-3)]

private lemma top_bound (p x y : ℝ) :
    (-2*p*x + 5*y)^2 + (4*p*y)^2 ≤ top p * (x^2 + y^2) := by
  let a := (-(25+12*p^2))*(x^2-y^2) - 20*p*(2*x*y)
  have h : a ≤ Real.sqrt (disc p) * (x^2 + y^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (disc_nonneg _)]
    have eq : disc p * (x^2 + y^2)^2 - a^2 =
        ((25+12*p^2)*(2*x*y)-20*p*(x^2-y^2))^2 := by
      unfold disc a
      ring
    apply sub_nonneg.mp
    rw [eq]
    exact sq_nonneg _
  unfold a at h
  unfold top
  linarith

theorem inside : ‖Z (-(7/10)) (-(21/50))‖ ≤ z1 := by
  apply energy_bound z1_range.1.le
  intro u
  let p := Real.pi
  let k := 7 / (40*p)
  have hp : 0 < p := Real.pi_pos
  have he : z1^2 = k^2 * top p := by
    unfold z1
    rw [mul_pow, Real.sq_sqrt (top_pos _).le]
  have h1 : 5/2 * (-(21/50)) - (-(7/10)) = k * (-2*p) := by
    unfold k
    field_simp
    ring
  have h2 : -(5/(4*Real.pi)) * (-(7/10)) = k * 5 := by
    change -(5/(4*p)) * (-(7/10)) = k * 5
    unfold k
    field_simp
    ring
  have h3 : -(-(7/10)) = k * (4*p) := by
    unfold k
    field_simp
    ring
  have h4 : Real.pi * (2 * (-(21/50)) - 6/5 * (-(7/10))) = 0 := by ring
  simp at h1 h4
  rw [he]
  simp [Z, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, h1, h2, h3, h4]
  have hm := mul_le_mul_of_nonneg_left (top_bound p (u 0) (u 2)) (sq_nonneg k)
  have hx := mul_nonneg (mul_nonneg (sq_nonneg k) (top_pos p).le) (sq_nonneg (u 1))
  linarith

end
end OFDMISAC.Paper2.Ranging.Example

#print axioms OFDMISAC.Paper2.Ranging.Example.z1_range
#print axioms OFDMISAC.Paper2.Ranging.Example.outside
#print axioms OFDMISAC.Paper2.Ranging.Example.inside
