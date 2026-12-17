import PopPhases
import WaveScale

/-! # Spectral edge and directional second derivatives of the integral -/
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
open Filter Topology

variable [NeZero N]

def eigenvalue (μ : Measure ℂ) (r q : Fin N) : ℝ := 16 * ‖fourth μ‖^2 / N * symbol r q
def block (μ : Measure ℂ) (r : Fin N) :=
  (idftMatrix N)ᴴ * (Matrix.diagonal (fun q => (eigenvalue μ r q : ℂ)) * idftMatrix N)

omit [IsProbabilityMeasure μ] [NeZero N] in
lemma eigenvalue_eq (hd : Matches μ d) (r : Fin N) :
    eigenvalue μ r = eig d r := by
  funext q
  rw [eigenvalue,eig,gamma_eq hd]

omit [IsProbabilityMeasure μ] [NeZero N] in
lemma block_eq (hd : Matches μ d) (r : Fin N) : block μ r = hessian d r := by
  simp only [block,eigenvalue_eq hd,hessian]

theorem second_form (h : Eighth μ) (hr : MeasurePreserving rot μ μ)
    (r : Fin N) (v : Fin N → ℝ) :
    HasDerivAt (deriv (fun t => phaseCost μ (fun k => linearPhase r.val k - t * v k)))
      (∑ i, v i * ((block μ r).mulVec (fun j => (v j : ℂ)) i).re) 0 := by
  obtain ⟨B,i,q,hq,h4⟩ := quarter_rule h hr
  rw [phase_eq h hq,block_eq hq]
  exact directional_form q h4 r v

theorem spectral (h : Eighth μ) (r : Fin N) :
    (∀ i j, (block μ r i j).im = 0) ∧
    idftMatrix N * block μ r * (idftMatrix N)ᴴ =
      Matrix.diagonal (fun q => (eigenvalue μ r q : ℂ)) ∧ eigenvalue μ r 0 = 0 := by
  obtain ⟨B,i,q,hq⟩ := quadrature h
  rw [block_eq hq,eigenvalue_eq hq]
  exact ⟨real_matrix q r,diagonalize q r,global_zero q r⟩

theorem first_mode (h : Eighth μ) (hg : fourth μ ≠ 0) (hn : 2 ≤ N)
    (q : Fin N) (hq : q ≠ 0) :
    0 < ‖fourth μ‖^2 * (16 * edge N / N) ∧
    ‖fourth μ‖^2 * (16 * edge N / N) ≤ eigenvalue μ (central N) q ∧
    (‖fourth μ‖^2 * (16 * edge N / N) = eigenvalue μ (central N) q ↔
      q.val = 1 ∨ q.val = N-1) := by
  obtain ⟨B,i,e,he⟩ := quadrature h
  rw [eigenvalue_eq he,← gamma_eq he]
  exact edge_exact e (by rwa [gamma_eq he]) hn q hq

theorem edge_asymptotic (h : Eighth μ) :
    Tendsto (fun n : ℕ => ‖fourth μ‖^2 * (16 * edge n / n)) atTop
      (𝓝 (‖fourth μ‖^2 * (32/3))) := by
  obtain ⟨B,i,e,he⟩ := quadrature h
  rw [← gamma_eq he]
  exact edge_limit e

end
end OFDMISAC.Paper3.Population

#print axioms OFDMISAC.Paper3.Population.second_form
#print axioms OFDMISAC.Paper3.Population.spectral
#print axioms OFDMISAC.Paper3.Population.first_mode
#print axioms OFDMISAC.Paper3.Population.edge_asymptotic
