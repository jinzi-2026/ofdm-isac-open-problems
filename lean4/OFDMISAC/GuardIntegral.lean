import PopProduct
import PopStandard
import PopShapes
import GuardExpectation

/-! # Paper 1 with arbitrary fourth-integrable Borel inputs
Both objectives are integrated against the actual product law. -/
namespace OFDMISAC.Paper3.Population
open Finset MeasureTheory
open scoped ComplexConjugate
open OFDMISAC.Paper2.Ranging (Law wordMass independent)
noncomputable section
variable {μ : Measure ℂ} [IsProbabilityMeasure μ] {N : ℕ} {A : Type} [Fintype A] {d : Law A}
open OFDMISAC.Paper1 OFDMISAC.Paper1.Ambiguity OFDMISAC.Paper1.Guard
open scoped Matrix
variable {M P : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)

lemma sidelobe_poly (hm : 0 < M) :
    Poly 2 2 (fun x => (sidelobes hm (U *ᵥ x) : ℂ)) := by
  have ha (k : ℤ) : Poly 1 1 (fun x => correlation (U *ᵥ x) k) := by
    unfold correlation
    apply Poly.sum
    intro i
    apply Poly.sum
    intro j
    exact Poly.test _ ((output_poly U i).mul (output_poly U j).star)
  have hc (l : Fin M) : Poly 1 1 (fun x => cyclic hm (U *ᵥ x) l) := by
    unfold cyclic
    apply Poly.sum
    intro k
    exact Poly.test _ (ha k)
  simp only [sidelobes,Complex.ofReal_sum]
  apply Poly.sum
  exact fun i => (hc i).norm_sq

theorem guard_integral (h : Moment μ 2) (hd : Normalized μ)
    (hn : 0 < N) (hM : N ≤ M) (hu : IsUnitaryMatrix N U) :
    Integrable (fun x => sidelobes (hn.trans_le hM) (U *ᵥ x)) (iid μ N) ∧
    (∫ x, sidelobes (hn.trans_le hM) (U *ᵥ x) ∂iid μ N) =
      (N : ℝ)^2 - N * ((∫ z : ℂ, ‖z‖^4 ∂μ) - 1) +
        M * ((∫ z : ℂ, ‖z‖^4 ∂μ) - 2) * Guard.objective hM U := by
  obtain ⟨B,i,q,hq⟩ := quadrature_order h
  have he := real_integral le_rfl le_rfl h hq (sidelobe_poly U (hn.trans_le hM))
  rw [← kurt hq le_rfl]
  exact ⟨he.1,he.2.trans (general_eisl q (standard hq le_rfl hd) hn hM U hu)⟩

lemma plane_poly (w : ℤ → Fin P → ℝ) :
    Poly 2 2 (fun x => (plane w (U *ᵥ x) : ℂ)) := by
  have h (k : ℤ) (j : Fin P) : Poly 1 1 (fun x => ambiguity (U *ᵥ x) k j) := by
    unfold ambiguity quad
    apply Poly.sum
    intro a
    apply Poly.sum
    intro b
    exact ((output_poly U a).mul (output_poly U b).star).scale _
  simp only [plane,Complex.ofReal_sum,Complex.ofReal_mul]
  apply Poly.sum
  intro k
  apply Poly.sum
  exact fun j => (h k j).norm_sq.scale _

theorem plane_integral (h : Moment μ 2) (hd : Normalized μ) (w : ℤ → Fin P → ℝ)
    (hu : IsUnitaryMatrix N U) :
    Integrable (fun x => plane w (U *ᵥ x)) (iid μ N) ∧
    (∫ x, plane w (U *ᵥ x) ∂iid μ N) =
      invariant N w + ((∫ z : ℂ, ‖z‖^4 ∂μ) - 2) * ∑ j, plane w (fun i => U i j) := by
  obtain ⟨B,i,q,hq⟩ := quadrature_order h
  have he := real_integral le_rfl le_rfl h hq (plane_poly U w)
  rw [← kurt hq le_rfl]
  exact ⟨he.1,he.2.trans (plane_reduction q (standard hq le_rfl hd) w U hu)⟩

end
end OFDMISAC.Paper3.Population

#print axioms OFDMISAC.Paper3.Population.sidelobe_poly
#print axioms OFDMISAC.Paper3.Population.guard_integral
#print axioms OFDMISAC.Paper3.Population.plane_poly
#print axioms OFDMISAC.Paper3.Population.plane_integral
