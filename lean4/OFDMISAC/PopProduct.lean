import PopQuadrature
import PopEnergy
import MixedMoments
import Mathlib.MeasureTheory.Integral.Pi

/-! # Exact reduction of the product integral to weighted words -/
namespace OFDMISAC.Paper3.Population
open Finset MeasureTheory
open scoped ComplexConjugate
open OFDMISAC.Paper2.Ranging (Law wordMass independent)
noncomputable section
variable {μ : Measure ℂ} [IsProbabilityMeasure μ] {N : ℕ} {A : Type} [Fintype A] {d : Law A}

open OFDMISAC.Paper3.Hoeffding
def iid (μ : Measure ℂ) (N : ℕ) := Measure.pi (fun _ : Fin N => μ)

theorem integrate {k r s : ℕ} (hr : r ≤ k) (hs : s ≤ k) (h : Moment μ k)
    (hd : Rule μ k d)
    {f : (Fin N → ℂ) → ℂ} (hp : Poly r s f) :
    Integrable f (iid μ N) ∧ (∫ x, f x ∂iid μ N) =
      ∑ x : Fin N → A, (wordMass d x : ℂ) * f (d.sym ∘ x) := by
  induction hp with
  | atom a b ha hb =>
    constructor
    · exact Integrable.fintype_prod (μ := fun _ : Fin N => μ)
        (f := fun i => power (a i) (b i))
        (fun i => power_int h ((ha i).trans hr) ((hb i).trans hs))
    · change (∫ x, ∏ i, power (a i) (b i) (x i) ∂Measure.pi (fun _ : Fin N => μ)) =
        ∑ x : Fin N → A, (wordMass d x : ℂ) * ∏ i, power (a i) (b i) (d.sym (x i))
      rw [integral_fintype_prod_eq_prod (fun i => power (a i) (b i)),
        independent d (fun i y => power (a i) (b i) (d.sym y))]
      exact prod_congr rfl fun i _ => (hd _ _ ((ha i).trans hr) ((hb i).trans hs)).symm
  | zero => simp
  | scale c _ ih =>
    refine ⟨ih.1.const_mul _,?_⟩
    rw [integral_const_mul,ih.2,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  | add _ _ ih ik =>
    refine ⟨ih.1.add ik.1,?_⟩
    rw [integral_add ih.1 ik.1,ih.2,ik.2,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => (mul_add _ _ _).symm

theorem real_integral {k r s : ℕ} (hr : r ≤ k) (hs : s ≤ k) (h : Moment μ k)
    (hd : Rule μ k d)
    {f : (Fin N → ℂ) → ℝ} (hp : Poly r s (fun x => (f x : ℂ))) :
    Integrable f (iid μ N) ∧ (∫ x, f x ∂iid μ N) =
      ∑ x : Fin N → A, wordMass d x * f (d.sym ∘ x) := by
  obtain ⟨hi,he⟩ := integrate hr hs h hd hp
  refine ⟨?_,Complex.ofReal_injective ?_⟩
  · exact hi.re
  · simp only [Complex.ofReal_sum,Complex.ofReal_mul]
    exact (integral_ofReal (𝕜 := ℂ) (μ := iid μ N) (f := f)).symm.trans he

def objective (μ : Measure ℂ) (U : Fin N → Fin N → ℂ) : ℝ :=
  (∫ x, energy (Matrix.of U) x ^ 2 ∂iid μ N) - (∫ x, energy (Matrix.of U) x ∂iid μ N)^2

theorem reduction (h : Eighth μ) (hd : Matches μ d) (U : Fin N → Fin N → ℂ) :
    objective μ U = variance d (WA d (Matrix.of U)) := by
  rw [objective,variance_two,(real_integral (by decide) (by decide) h hd
    (energy_sq_poly (Matrix.of U))).2,(real_integral (by decide) (by decide) h hd
    (energy_poly (Matrix.of U))).2]
  rfl

end
end OFDMISAC.Paper3.Population

#print axioms OFDMISAC.Paper3.Population.integrate
#print axioms OFDMISAC.Paper3.Population.real_integral
#print axioms OFDMISAC.Paper3.Population.reduction
