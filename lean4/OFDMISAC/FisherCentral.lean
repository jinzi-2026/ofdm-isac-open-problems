import FisherTensor

/-! # Central symmetry removes the cubic correction in Paper 2 -/
namespace OFDMISAC.Paper3.Population
open Finset MeasureTheory
open scoped ComplexConjugate
open OFDMISAC.Paper2.Ranging (Law wordMass independent)
noncomputable section
variable {μ : Measure ℂ} [IsProbabilityMeasure μ] {N : ℕ} {A : Type} [Fintype A] {d : Law A}

open OFDMISAC.Paper1 OFDMISAC.Paper2.Ranging OFDMISAC.Paper2.Ranging.Third

omit [IsProbabilityMeasure μ] in
lemma central_odd (hc : MeasurePreserving (fun z : ℂ => -z) μ μ)
    (f : ℂ → ℂ) (hf : Continuous f) (ho : ∀ z, f (-z) = -f z) :
    (∫ z, f z ∂μ) = 0 := by
  have e : (∫ z, f (-z) ∂μ) = ∫ z, f z ∂μ := by
    rw [← integral_map hc.measurable.aemeasurable hf.aestronglyMeasurable,hc.map_eq]
  simp_rw [ho] at e
  rw [integral_neg] at e
  exact neg_eq_self.mp e

theorem tensor_phase_invariant (U : Matrix (Fin N) (Fin N) ℂ) (n m p : Fin N)
    (h : Moment μ 3) (hd : Normalized μ) (hc : MeasurePreserving (fun z : ℂ => -z) μ μ)
    (hn : 2 ≤ N) (hu : IsUnitaryMatrix N U) :
    (∫ x, tripleScore U n m p x ∂iid μ N) =
      2*delta n m*delta n p - 2*(2-(∫ z : ℂ, ‖z‖^4 ∂μ))*secondTensor (transform U) n m p +
      ((∫ z : ℂ, ‖z‖^6 ∂μ)-9*(∫ z : ℂ, ‖z‖^4 ∂μ)+12)*
        triples (transform U n) (transform U m) (transform U p) := by
  have hm := central_odd hc (fun z : ℂ => z^2 * conj z) (by fun_prop)
    (by intro z; simp)
  have hh := central_odd hc (fun z : ℂ => z^3) (by fun_prop)
    (by intro z; ring)
  rw [(third_integral U n m p h hd hm hn hu).2,hh]
  simp

end
end OFDMISAC.Paper3.Population

#print axioms OFDMISAC.Paper3.Population.central_odd
#print axioms OFDMISAC.Paper3.Population.tensor_phase_invariant
