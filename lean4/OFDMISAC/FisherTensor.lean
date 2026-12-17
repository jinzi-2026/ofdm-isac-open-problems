import PopProduct
import PopStandard
import PopShapes
import ThirdMoment

/-! # Paper 2, the third centered moment under a Borel law
Integrability of the sixth absolute moment suffices. We retain the cubic
correction until the one-symbol third moment is known to vanish. -/
namespace OFDMISAC.Paper3.Population
open Finset MeasureTheory
open scoped ComplexConjugate
open OFDMISAC.Paper2.Ranging (Law wordMass independent)
noncomputable section
variable {μ : Measure ℂ} [IsProbabilityMeasure μ] {N : ℕ} {A : Type} [Fintype A] {d : Law A}

open OFDMISAC.Paper1 OFDMISAC.Paper2.Ranging OFDMISAC.Paper2.Ranging.Third
variable (U : Matrix (Fin N) (Fin N) ℂ) (n m p : Fin N)

def fluctuation (x : Fin N → ℂ) :=
  ‖∑ k, transform U n k * x k‖^2 - (1:ℝ)

def tripleScore (x : Fin N → ℂ) :=
  fluctuation U n x * fluctuation U m x * fluctuation U p x

lemma triple_poly : Poly 3 3 (fun x => (tripleScore U n m p x : ℂ)) := by
  have h (j : Fin N) : Poly 1 1 (fun x => (fluctuation U j x : ℂ)) := by
    simp only [fluctuation,Complex.ofReal_sub,Complex.ofReal_one]
    exact (linear_poly (transform U j)).norm_sq.sub Poly.one
  simp only [tripleScore,Complex.ofReal_mul]
  exact ((h n).mul (h m)).mul (h p)

theorem third_integral (h : Moment μ 3) (hd : Normalized μ)
    (ho : (∫ z : ℂ, z^2 * conj z ∂μ) = 0) (hn : 2 ≤ N) (hu : IsUnitaryMatrix N U) :
    Integrable (tripleScore U n m p) (iid μ N) ∧
    (∫ x, tripleScore U n m p x ∂iid μ N) =
      2*delta n m*delta n p - 2*(2-(∫ z : ℂ, ‖z‖^4 ∂μ))*secondTensor (transform U) n m p +
      ((∫ z : ℂ, ‖z‖^6 ∂μ)-9*(∫ z : ℂ, ‖z‖^4 ∂μ)+12)*
        triples (transform U n) (transform U m) (transform U p) +
      ‖∫ z : ℂ, z^3 ∂μ‖^2 * (‖cubic (transform U n) (transform U m) (transform U p)‖^2 -
        triples (transform U n) (transform U m) (transform U p)) := by
  obtain ⟨B,i,q,hq⟩ := quadrature_order h
  have hb : Balanced q := by
    refine ⟨standard hq (by decide) hd,?_⟩
    simpa [avg,power,mix,ho] using hq 2 1 (by decide) (by decide)
  have hs : sixth q = ∫ z : ℂ, ‖z‖^6 ∂μ := diagonal hq le_rfl
  have hc : mix q 3 0 = ∫ z : ℂ, z^3 ∂μ := by
    simpa [avg,power,mix] using hq 3 0 le_rfl (by decide)
  have he := real_integral le_rfl le_rfl h hq (triple_poly U n m p)
  have ht := third_moment q hb hn U hu n m p
  rw [hs,kurt hq (by decide),skew,hc] at ht
  exact ⟨he.1,he.2.trans ht⟩

end
end OFDMISAC.Paper3.Population

#print axioms OFDMISAC.Paper3.Population.triple_poly
#print axioms OFDMISAC.Paper3.Population.third_integral
