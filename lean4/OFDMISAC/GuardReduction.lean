import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring

/-! Paper 1. The negative of the quartic reduced modulo five.
A proper monic factor of degree at most two would give either a
root or a quadratic with both explicit remainder coefficients zero. -/
namespace OFDMISAC.Paper1.GuardQuartic
noncomputable section
open Polynomial

local notation "K" => ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def reduced : K[X] := X^4 + C 3 * X^3 + C 3 * X^2 + C 3 * X + C 4

theorem reduced_degree : reduced.natDegree = 4 := by
  unfold reduced
  compute_degree!

lemma no_linear (a : K) : ¬ X + C a ∣ reduced := by
  intro h
  have e := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero h
    (show eval (-a) (X+C a) = 0 by simp)
  have u : ∀ z : K, z^4 + 3*z^3 + 3*z^2 + 3*z + 4 ≠ 0 := by decide
  exact u (-a) (by simpa [reduced] using e)

lemma no_quadratic (a b : K) : ¬ X^2 + C a*X + C b ∣ reduced := by
  let Q := X^2 + C a*X + C b
  let t := 3-b-a*(3-a)
  let r := 3-a*t-b*(3-a)
  let s := 4-b*t
  let R := C r * X + C s
  have e : reduced - Q * (X^2+C (3-a)*X+C t) = R := by
    unfold reduced Q R r s t
    simp only [map_sub,map_mul]
    ring
  intro h
  have hd : Q ∣ R := e ▸ dvd_sub h (dvd_mul_right Q _)
  have hq : Q.natDegree = 2 := by unfold Q; compute_degree!
  have hr : R.natDegree ≤ 1 := by unfold R; compute_degree!
  have hzero : R = 0 := by
    by_contra hn
    have := natDegree_le_of_dvd hd hn
    omega
  have h1 := congrArg (fun p : K[X] => p.coeff 1) hzero
  have h0 := congrArg (fun p : K[X] => p.coeff 0) hzero
  have u : ∀ x y : K, ¬ (3-x*(3-y-x*(3-x))-y*(3-x) = 0 ∧
      4-y*(3-y-x*(3-x)) = 0) := by decide
  exact u a b ⟨by simpa [R,r,t] using h1,by simpa [R,s,t] using h0⟩

theorem reduced_irreducible : Irreducible reduced := by
  have h0 : reduced ≠ 0 := by
    intro h
    simpa [h] using reduced_degree
  have h1 : ¬ IsUnit reduced := by
    intro h
    have := natDegree_eq_zero_of_isUnit h
    rw [reduced_degree] at this
    contradiction
  apply (irreducible_iff_lt_natDegree_lt h0 h1).mpr
  intro q hq h
  rw [reduced_degree,Finset.mem_Ioc] at h
  have lead : q.coeff q.natDegree = 1 := hq
  have e := q.as_sum_range_C_mul_X_pow
  rcases (show q.natDegree = 1 ∨ q.natDegree = 2 by omega) with hd|hd
  · rw [hd] at e lead
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,
      mul_one,lead,map_one,one_mul] at e
    rw [e,add_comm]
    exact no_linear _
  · rw [hd] at e lead
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,
      mul_one,lead,map_one,one_mul] at e
    rw [show q = X^2 + C (q.coeff 1)*X + C (q.coeff 0) by
      conv_lhs => rw [e]
      ring]
    exact no_quadratic _ _

end
end OFDMISAC.Paper1.GuardQuartic

#print axioms OFDMISAC.Paper1.GuardQuartic.reduced_degree
#print axioms OFDMISAC.Paper1.GuardQuartic.reduced_irreducible
