import GuardReduction
import GuardModulator
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! Paper 1. Irreducibility over the rationals for the actual objective
polynomial. Neither a numerical root approximation nor a monicity
assumption on the integer polynomial is used. -/
namespace OFDMISAC.Paper1.GuardQuartic
noncomputable section
open Polynomial

local notation "K" => ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def integral : ℤ[X] :=
  Polynomial.C 186624 * X^4 - Polynomial.C 917568 * X^3 + Polynomial.C 1636452 * X^2 - Polynomial.C 1259208 * X + Polynomial.C 353071

def rational : ℚ[X] := integral.map (Int.castRingHom ℚ)

theorem evaluate (z : ℝ) : eval₂ (Rat.castHom ℝ) z rational = poly z := by
  norm_num [poly,rational,integral,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_pow,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow]

theorem primitive_integral : integral.IsPrimitive := by
  apply isPrimitive_iff_isUnit_of_C_dvd.mpr
  intro k hk
  have h (x : ℤ) : k ∣ eval x integral := by
    obtain ⟨f,e⟩ := hk
    rw [e,eval_mul,eval_C]
    exact dvd_mul_right _ _
  have a : k ∣ 353071 := by simpa [integral] using h 0
  have b : k ∣ -629 := by simpa [integral] using h 1
  apply isUnit_of_dvd_one
  convert dvd_add (dvd_mul_of_dvd_left a 246) (dvd_mul_of_dvd_left b 138085) using 1
  norm_num

theorem reduction : integral.map (Int.castRingHom K) = -reduced := by
  have h1 : (Int.castRingHom K) 186624 = -1 := by decide
  have h2 : (Int.castRingHom K) 917568 = 3 := by decide
  have h3 : (Int.castRingHom K) 1636452 = -3 := by decide
  have h4 : (Int.castRingHom K) 1259208 = 3 := by decide
  have h5 : (Int.castRingHom K) 353071 = -4 := by decide
  simp only [integral,reduced,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,h1,h2,h3,h4,h5,map_neg,map_one]
  ring

lemma unit_constant {f : ℤ[X]} (h : f ∣ integral) (he : f.natDegree = 0) : IsUnit f := by
  have e := eq_C_of_natDegree_eq_zero he
  rw [e] at h ⊢
  exact isUnit_C.mpr (isPrimitive_iff_isUnit_of_C_dvd.mp primitive_integral _ h)

theorem integral_irreducible : Irreducible integral := by
  let φ := Int.castRingHom K
  have irr : Irreducible (integral.map φ) := by
    rw [show integral.map φ = -reduced from reduction]
    have ha : Associated reduced (-reduced) := ⟨-1,by simp⟩
    exact ha.irreducible reduced_irreducible
  have nd : (integral.map φ).natDegree = 4 := by
    rw [show integral.map φ = -reduced from reduction,natDegree_neg,reduced_degree]
  have nd0 : integral.natDegree = 4 := by unfold integral; compute_degree!
  refine ⟨fun h => irr.not_isUnit (h.map (mapRingHom φ)),?_⟩
  intro f g he
  have eh : integral.map φ = f.map φ * g.map φ := by rw [he,Polynomial.map_mul]
  have hp := irr.ne_zero
  rw [eh] at hp
  obtain ⟨hf,hg⟩ := mul_ne_zero_iff.mp hp
  have nz := primitive_integral.ne_zero
  rw [he] at nz
  obtain ⟨hf0,hg0⟩ := mul_ne_zero_iff.mp nz
  rw [eh,natDegree_mul hf hg] at nd
  rw [he,natDegree_mul hf0 hg0] at nd0
  have lf : (f.map φ).natDegree ≤ f.natDegree := natDegree_map_le
  have lg : (g.map φ).natDegree ≤ g.natDegree := natDegree_map_le
  rcases irr.isUnit_or_isUnit eh with h|h
  · have := natDegree_eq_zero_of_isUnit h
    exact Or.inl (unit_constant ⟨g,he⟩ (by omega))
  · have := natDegree_eq_zero_of_isUnit h
    exact Or.inr (unit_constant ⟨f,he.trans (mul_comm _ _)⟩ (by omega))

theorem irreducible_quartic : Irreducible rational :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast primitive_integral).mp integral_irreducible

theorem algebraic_optimum :
    Irreducible rational ∧ ∃ θ : ℝ, IsUnitaryMatrix 4 (U θ) ∧
      (∀ φ : ℝ, Guard.objective (by decide : 4 ≤ 6) (U φ) ≤
        Guard.objective (by decide : 4 ≤ 6) (U θ)) ∧
      eval₂ (Rat.castHom ℝ) (Guard.objective (by decide : 4 ≤ 6) (U θ)) rational = 0 ∧
      ∀ z : ℝ, eval₂ (Rat.castHom ℝ) z rational = 0 →
        z ≤ Guard.objective (by decide : 4 ≤ 6) (U θ) := by
  simp only [evaluate]
  exact ⟨irreducible_quartic,optimum⟩

end
end OFDMISAC.Paper1.GuardQuartic

#print axioms OFDMISAC.Paper1.GuardQuartic.evaluate
#print axioms OFDMISAC.Paper1.GuardQuartic.primitive_integral
#print axioms OFDMISAC.Paper1.GuardQuartic.reduction
#print axioms OFDMISAC.Paper1.GuardQuartic.integral_irreducible
#print axioms OFDMISAC.Paper1.GuardQuartic.irreducible_quartic
#print axioms OFDMISAC.Paper1.GuardQuartic.algebraic_optimum
