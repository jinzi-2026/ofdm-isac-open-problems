import PopProduct
import StationObjective

/-! # Variance as the integral of the squared centered energy
Both raw moments and the centered square are integrable. A single
finite law works simultaneously for every dimension and every matrix. -/
namespace OFDMISAC.Paper3.Population
open Finset MeasureTheory
open scoped ComplexConjugate
open OFDMISAC.Paper2.Ranging (Law wordMass independent)
noncomputable section
variable {μ : Measure ℂ} [IsProbabilityMeasure μ] {N : ℕ} {A : Type} [Fintype A] {d : Law A}
open OFDMISAC.Paper1
open OFDMISAC.Paper3.Station OFDMISAC.Paper3.Wave
open scoped Matrix

def visml (μ : Measure ℂ) (U : Entries N) : ℝ :=
  ∫ x, (energy (Matrix.of U) x - ∫ y, energy (Matrix.of U) y ∂iid μ N)^2 ∂iid μ N

theorem centered (h : Eighth μ) (U : Entries N) :
    Integrable (energy (Matrix.of U)) (iid μ N) ∧
    Integrable (fun x => (energy (Matrix.of U) x -
      ∫ y, energy (Matrix.of U) y ∂iid μ N)^2) (iid μ N) ∧
    visml μ U = objective μ U := by
  obtain ⟨A,inst,d,hd⟩ := quadrature h
  let ν := iid μ N
  let f := energy (Matrix.of U)
  let c := ∫ y, f y ∂ν
  have h1 : Integrable f ν := (real_integral (by decide) (by decide) h hd
    (energy_poly (Matrix.of U))).1
  have h2 : Integrable (fun x => f x ^ 2) ν :=
    (real_integral (by decide) (by decide) h hd (energy_sq_poly (Matrix.of U))).1
  have hv : IsProbabilityMeasure ν := by unfold ν iid; infer_instance
  have e : (fun x => (f x - c)^2) = (fun x => f x^2 - (2*c)*f x + c^2) := by
    funext x
    ring
  refine ⟨h1,?_,?_⟩
  · change Integrable (fun x => (f x - c)^2) ν
    rw [e]
    exact (h2.sub (h1.const_mul _)).add (integrable_const _)
  · change (∫ x, (f x - c)^2 ∂ν) = (∫ x, f x ^ 2 ∂ν) - c^2
    have hsub : Integrable (fun x => f x ^ 2 - (2*c) * f x) ν :=
      h2.sub (h1.const_mul _)
    rw [e,integral_add hsub (integrable_const (c^2)),
      integral_sub h2 (h1.const_mul _),integral_const_mul,integral_const]
    simp only [probReal_univ,one_smul]
    unfold c
    ring

theorem same_cost (h : Eighth μ) (hd : Matches μ d) :
    (visml μ : Entries N → ℝ) = cost d := by
  funext U
  exact (centered h U).2.2.trans (reduction h hd U)

theorem smooth_cost (h : Eighth μ) (hn : 0 < N) :
    ContDiff ℝ ⊤ (visml μ : Entries N → ℝ) := by
  obtain ⟨A,inst,d,hd⟩ := quadrature h
  rw [same_cost h hd]
  exact smooth d hn

end
end OFDMISAC.Paper3.Population

#print axioms OFDMISAC.Paper3.Population.centered
#print axioms OFDMISAC.Paper3.Population.same_cost
#print axioms OFDMISAC.Paper3.Population.smooth_cost
