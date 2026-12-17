import PopStationarity

/-! # Column phases for arbitrary quarter-turn invariant Borel laws
The full phase dependence is a difference of the same trigonometric
kernel, multiplied by the square of the fourth complex moment. -/
namespace OFDMISAC.Paper3.Population
open Finset MeasureTheory
open scoped ComplexConjugate
open OFDMISAC.Paper2.Ranging (Law wordMass independent)
noncomputable section
variable {μ : Measure ℂ} [IsProbabilityMeasure μ] {N : ℕ} {A : Type} [Fintype A] {d : Law A}
open OFDMISAC.Paper1
open OFDMISAC.Paper3.Station OFDMISAC.Paper3.Wave
open scoped Matrix

open OFDMISAC.Paper3.Phase
def phaseCost (μ : Measure ℂ) (φ : Fin N → ℝ) := visml μ (entries (modulator φ))

lemma phase_eq (h : Eighth μ) (hd : Matches μ d) :
    (phaseCost μ : (Fin N → ℝ) → ℝ) = vis d := by
  funext φ
  rw [phaseCost,same_cost h hd]
  rfl

theorem phase_difference (h : Eighth μ) (hr : MeasurePreserving rot μ μ) (hn : 0 < N)
    (φ ψ : Fin N → ℝ) : phaseCost μ φ - phaseCost μ ψ =
      ‖fourth μ‖^2 * (phaseSum φ - phaseSum ψ) := by
  obtain ⟨B,i,q,hq,h4⟩ := quarter_rule h hr
  rw [phase_eq h hq,variance_phase q h4 hn,variance_phase q h4 hn,gamma_eq hq]
  ring

variable [NeZero N]
theorem best_ramp (h : Eighth μ) (hr : MeasurePreserving rot μ μ) (hn : 2 ≤ N)
    (r : ℕ) (he : r = N/2 ∨ r = N-N/2) (φ : Fin N → ℝ) :
    phaseCost μ (linearPhase r : Fin N → ℝ) ≤ phaseCost μ φ := by
  obtain ⟨B,i,q,hq,h4⟩ := quarter_rule h hr
  rw [phase_eq h hq]
  exact (optimal q h4 hn r he φ).2

theorem plain_iff_optimal (h : Eighth μ) (hr : MeasurePreserving rot μ μ)
    (hg : fourth μ ≠ 0) (hn : 2 ≤ N) :
    (∀ φ : Fin N → ℝ, visml μ (entries (idftMatrix N)) ≤ phaseCost μ φ) ↔
      N = 3 ∨ N = 4 ∨ N = 5 := by
  obtain ⟨B,i,q,hq,h4⟩ := quarter_rule h hr
  rw [phase_eq h hq,same_cost h hq]
  exact plain_optimal_iff q h4 (by rwa [gamma_eq hq]) hn

theorem strict_local (h : Eighth μ) (hr : MeasurePreserving rot μ μ)
    (hg : fourth μ ≠ 0) (hn : N = 6 ∨ N = 7) :
    phaseCost μ (linearPhase (N/2) : Fin N → ℝ) < visml μ (entries (idftMatrix N)) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : Fin N → ℝ, ‖v‖ < ε → (∑ i, v i) = 0 → v ≠ 0 →
      ∀ a : ℝ, visml μ (entries (idftMatrix N)) < phaseCost μ (fun i => v i + a) := by
  obtain ⟨B,i,q,hq,h4⟩ := quarter_rule h hr
  rw [phase_eq h hq,same_cost h hq]
  exact spurious q h4 (by rwa [gamma_eq hq]) hn

theorem constant_eight (h : Eighth μ) (hr : MeasurePreserving rot μ μ) (t : ℝ) :
    phaseCost μ (fun k => t * alternating k) = visml μ (entries (idftMatrix 8)) := by
  obtain ⟨B,i,q,hq,h4⟩ := quarter_rule h hr
  rw [phase_eq h hq,same_cost h hq]
  exact flat_eight q h4 t

end
end OFDMISAC.Paper3.Population

#print axioms OFDMISAC.Paper3.Population.phase_difference
#print axioms OFDMISAC.Paper3.Population.best_ramp
#print axioms OFDMISAC.Paper3.Population.plain_iff_optimal
#print axioms OFDMISAC.Paper3.Population.strict_local
#print axioms OFDMISAC.Paper3.Population.constant_eight
