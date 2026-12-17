import PopOrbit
import PopVariance
import StationSaddle

/-! # Stationarity and a strict saddle for Borel symbol laws
All derivatives below refer to the centered product integral. -/
namespace OFDMISAC.Paper3.Population
open Finset MeasureTheory
open scoped ComplexConjugate
open OFDMISAC.Paper2.Ranging (Law wordMass independent)
noncomputable section
variable {μ : Measure ℂ} [IsProbabilityMeasure μ] {N : ℕ} {A : Type} [Fintype A] {d : Law A}
open OFDMISAC.Paper1
open OFDMISAC.Paper3.Station OFDMISAC.Paper3.Wave
open scoped Matrix

def fourth (μ : Measure ℂ) := ∫ z : ℂ, z^4 ∂μ

omit [IsProbabilityMeasure μ] in
lemma gamma_eq (hd : Matches μ d) : gamma d = fourth μ := by
  simpa [avg,power,gamma,fourth] using hd 4 0 le_rfl (by decide)

def Critical (μ : Measure ℂ) (U : Mat N) : Prop :=
  IsUnitaryMatrix N U ∧ DifferentiableAt ℝ (visml μ) (entries U) ∧
    ∀ X : Mat N, Xᴴ = -X → fderiv ℝ (visml μ) (entries U) (entries (U * X)) = 0

def Saddle (μ : Measure ℂ) (U : Mat N) : Prop :=
  Critical μ U ∧
    ∃ g : ℝ → Entries N, ContDiff ℝ ⊤ g ∧ g 0 = entries U ∧
      (∀ t, IsUnitaryMatrix N (Matrix.of (g t))) ∧ deriv g 0 ≠ 0 ∧
      HasDerivAt (fun t => visml μ (g t)) 0 0 ∧
      ∃ a : ℝ, a < 0 ∧ HasDerivAt (deriv (fun t => visml μ (g t))) a 0

theorem curves (h : Eighth μ) {U : Mat N} (hu : Critical μ U)
    (g : ℝ → Entries N) (V : Entries N) (h0 : g 0 = entries U)
    (hg : ∀ t, IsUnitaryMatrix N (Matrix.of (g t))) (hv : HasDerivAt g V 0) :
    HasDerivAt (fun t => visml μ (g t)) 0 0 := by
  obtain ⟨B,i,q,hq⟩ := quadrature h
  unfold Critical at hu
  rw [same_cost h hq] at hu ⊢
  exact on_unitary_curve q hu g V h0 hg hv

variable [NeZero N]

theorem plain_critical (h : Eighth μ) (hc : MeasurePreserving (conj : ℂ → ℂ) μ μ) :
    Critical μ (idftMatrix N) := by
  obtain ⟨B,i,q,hq⟩ := quadrature h
  rw [Critical,same_cost h (blend_reflect hq hc)]
  exact plain _ (blend_mirrors q)

theorem ramp_critical (h : Eighth μ) (hc : MeasurePreserving (conj : ℂ → ℂ) μ μ)
    (hr : MeasurePreserving rot μ μ) (m : ℤ) :
    Critical μ (modulator (fun k : Fin N => Real.pi * (m:ℝ) * k.val / (2*N))) := by
  obtain ⟨B,i,q,hq,hc',hr'⟩ := dihedral_rule h hc hr
  rw [Critical,same_cost h hq]
  exact all_integer_ramps q hc' hr' m

theorem saddle_idft (h : Eighth μ) (hc : MeasurePreserving (conj : ℂ → ℂ) μ μ)
    (hr : MeasurePreserving rot μ μ) (hg : fourth μ ≠ 0) (hn : 9 ≤ N) :
    Saddle μ (idftMatrix N) := by
  obtain ⟨B,i,q,hq,hc',hr'⟩ := dihedral_rule h hc hr
  rw [Saddle,Critical,same_cost h hq]
  exact strict_saddle q hc' hr' (by rwa [gamma_eq hq]) hn

end
end OFDMISAC.Paper3.Population

#print axioms OFDMISAC.Paper3.Population.gamma_eq
#print axioms OFDMISAC.Paper3.Population.curves
#print axioms OFDMISAC.Paper3.Population.plain_critical
#print axioms OFDMISAC.Paper3.Population.ramp_critical
#print axioms OFDMISAC.Paper3.Population.saddle_idft
