import Resample
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # A finite exponential bound for centered bounded real variables

The elementary two-point estimate with constant 2 suffices for the
universal constant in Paper 2. It also covers a zero bound.
-/
namespace OFDMISAC.Paper2.Ranging.Tail
open Finset hiding expect
open OFDMISAC.Paper1.Moments (expect)
open OFDMISAC.Paper2.Ranging.Fourth
open scoped ComplexConjugate
noncomputable section
variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

open Real

private lemma sym_exp (b : ℝ) (hb : 0 ≤ b) :
    (exp b + exp (-b))/2 ≤ exp (2*b^2) := by
  by_cases h : 1/2 ≤ b
  · have e : b ≤ 2*b^2 := by nlinarith
    linarith [exp_le_exp.mpr e,exp_le_exp.mpr (show -b ≤ 2*b^2 by linarith)]
  have hp : 0 < 1-b := by linarith
  have hq : 0 < 1+b := by linarith
  have h1 := exp_bound_div_one_sub_of_interval hb (show b < 1 by linarith)
  have h2 : exp (-b) ≤ 1/(1+b) := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le hq (by linarith [add_one_le_exp b])
  calc
    _ ≤ (1/(1-b) + 1/(1+b))/2 := by linarith
    _ ≤ 2*b^2+1 := by
      field_simp
      nlinarith [mul_nonneg (sq_nonneg b) (show 0 ≤ 1 - 2*b^2 by nlinarith)]
    _ ≤ _ := add_one_le_exp _

theorem bounded (g : A → ℝ) {b : ℝ} (hb : 0 ≤ b) (hg : ∀ a, |g a| ≤ b)
    (h0 : ∑ a, d.p a * g a = 0) :
    ∑ a, d.p a * exp (g a) ≤ exp (2*b^2) := by
  rcases hb.eq_or_lt with e|hb'
  · have he (a : A) : g a = 0 := abs_nonpos_iff.mp (by rw [e]; exact hg a)
    simp [← e,he,d.sum_one]
  have line (x : ℝ) (hx : |x| ≤ b) :
      exp x ≤ (exp b + exp (-b))/2 + x*((exp b-exp (-b))/(2*b)) := by
    have l := (abs_le.mp hx).1
    have u := (abs_le.mp hx).2
    have h := convexOn_exp.2 (Set.mem_univ b) (Set.mem_univ (-b))
      (div_nonneg (show 0 ≤ b+x by linarith) (by positivity : 0 ≤ 2*b))
      (div_nonneg (show 0 ≤ b-x by linarith) (by positivity : 0 ≤ 2*b))
      (by field_simp; ring)
    simp only [smul_eq_mul] at h
    rw [show (b+x)/(2*b)*b+(b-x)/(2*b)*(-b)=x by field_simp; ring] at h
    exact h.trans_eq (by field_simp; ring)
  apply le_trans (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (line _ (hg a)) (d.nonneg a))
  simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul,h0,d.sum_one,one_mul,zero_mul,add_zero]
  exact sym_exp b hb

def tail (Y : Word N A → ℝ) (t : ℝ) :=
  expect d fun x => if t ≤ Y x then 1 else 0

theorem chernoff (Y : Word N A → ℝ) {t v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (mgf : ∀ a : ℝ, expect d (fun x => exp (a*Y x)) ≤ exp (v*a^2)) :
    tail d Y t ≤ exp (-(t^2)/(4*v)) := by
  let a := t/(2*v)
  have ha : 0 ≤ a := by unfold a; positivity
  have he (x : Word N A) :
      (if t ≤ Y x then (1:ℝ) else 0) ≤ exp (-(a*t)) * exp (a*Y x) := by
    split
    · rename_i h
      rw [← exp_add,one_le_exp_iff]
      linarith [mul_le_mul_of_nonneg_left h ha]
    · positivity
  apply (monotone d he).trans
  rw [times]
  apply (mul_le_mul_of_nonneg_left (mgf a) (exp_pos _).le).trans_eq
  rw [← exp_add]
  congr 1
  unfold a
  field_simp
  ring

end
end OFDMISAC.Paper2.Ranging.Tail

#print axioms OFDMISAC.Paper2.Ranging.Tail.bounded
#print axioms OFDMISAC.Paper2.Ranging.Tail.chernoff
