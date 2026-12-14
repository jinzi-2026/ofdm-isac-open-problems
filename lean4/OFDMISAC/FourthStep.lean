import Resample

/-! # A fourth-moment estimate for adding a centered increment -/
namespace OFDMISAC.Paper2.Ranging.Fourth
open Finset hiding expect
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Moments (expect)
noncomputable section

variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

lemma cauchy (u v : Word N A → ℝ) :
    (expect d (fun x => u x^2 * v x^2))^2 ≤
      expect d (fun x => u x^4) * expect d (fun x => v x^4) := by
  unfold expect
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun x _ => mul_nonneg (word_nonneg d x) (by positivity))
    (fun x _ => mul_nonneg (word_nonneg d x) (by positivity)) ?_
  intro x _
  exact le_of_eq (by ring)

theorem step (u v : Word N A → ℝ) {C a b : ℝ}
    (hc : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : expect d (fun x => u x^4) ≤ 16*C*a^2)
    (hv : expect d (fun x => v x^4) ≤ C*b^2)
    (hz : expect d (fun x => u x^3 * v x) = 0) :
    expect d (fun x => (u x + v x)^4) ≤ 16*C*(a+b)^2 := by
  have h0 : 0 ≤ expect d (fun x => v x^4) :=
    sum_nonneg fun x _ => mul_nonneg (word_nonneg d x) (by positivity)
  have h : expect d (fun x => u x^2 * v x^2) ≤ 4*C*a*b := by
    apply le_of_sq_le_sq _ (by positivity)
    exact (cauchy d u v).trans
      ((mul_le_mul hu hv h0 (by positivity)).trans (le_of_eq (by ring)))
  have e := monotone d (f:=fun x => (u x + v x)^4)
    (g:=fun x => u x^4 + 4*(u x^3*v x) + 8*(u x^2*v x^2) + 3*v x^4) (fun x => by
      linarith [sq_nonneg (u x*v x - v x^2)])
  rw [plus,plus,plus,times,times,times,hz] at e
  linarith [mul_nonneg hc (sq_nonneg b)]

end
end OFDMISAC.Paper2.Ranging.Fourth

#print axioms OFDMISAC.Paper2.Ranging.Fourth.step
