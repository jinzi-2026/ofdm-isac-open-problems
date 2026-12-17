import PopPhases
import WaveScale

/-! # Parity gap at either minimizing ramp and its linear error -/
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

variable [NeZero N]

def gap (μ : Measure ℂ) (N r : ℕ) := visml μ (entries (idftMatrix N)) -
  phaseCost μ (linearPhase r : Fin N → ℝ)

theorem exact_gap (h : Eighth μ) (ht : MeasurePreserving rot μ μ)
    (hn : 2 ≤ N) (r : ℕ) (hr : r = N/2 ∨ r = N-N/2) :
    gap μ N r =
      ‖fourth μ‖^2 * (if N = 2 then 1 else if Even N then
        ((N:ℝ)-4)^2*((N:ℝ)^2+8*N-8)/(24*N)
        else ((N:ℝ)-5)*(N-3)*(N-1)*(N+9)/(24*N)) ∧
    |gap μ N r - ‖fourth μ‖^2 * ((N:ℝ)^3/24)| ≤ ‖fourth μ‖^2 * (3*N) := by
  obtain ⟨B,i,q,hq,h4⟩ := quarter_rule h ht
  unfold gap
  rw [phase_eq h hq,same_cost h hq,← gamma_eq hq]
  exact ⟨parity_gap q h4 hn r hr,linear_error q h4 hn r hr⟩

theorem positive_gap (h : Eighth μ) (ht : MeasurePreserving rot μ μ)
    (hg : fourth μ ≠ 0) (hn : N = 2 ∨ 6 ≤ N) (r : ℕ) (hr : r = N/2 ∨ r = N-N/2) :
    0 < gap μ N r := by
  obtain ⟨B,i,q,hq,h4⟩ := quarter_rule h ht
  rw [gap,sub_pos,phase_eq h hq,same_cost h hq]
  exact strict_improvement q h4 (by rwa [gamma_eq hq]) hn r hr

end
end OFDMISAC.Paper3.Population

#print axioms OFDMISAC.Paper3.Population.exact_gap
#print axioms OFDMISAC.Paper3.Population.positive_gap
