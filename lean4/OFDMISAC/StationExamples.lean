import StationSaddle
import StationLaws

/-! # The strict saddle and the two optimal phase ramps
Square QAM with any side length at least three has a nonzero fourth
complex moment. The four-point PSK case is also covered directly. -/
namespace OFDMISAC.Paper3.Station
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1
open OFDMISAC.Paper2.Ranging (Law wordMass)
open OFDMISAC.Paper3.Hoeffding
open OFDMISAC.Paper3.Wave
open Real
noncomputable section
variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

open OFDMISAC.Paper3.Phase (linearPhase)
variable [NeZero N]

theorem square_saddle (L : ℕ) [NeZero L] (hl : 3 ≤ L) (hn : 9 ≤ N) :
    StrictSaddle (Two.grid L) (idftMatrix N) :=
  strict_saddle _ (grid_mirror L) (square_grid L hl).1 (square_grid L hl).2 hn

theorem qpsk_saddle (hn : 9 ≤ N) :
    StrictSaddle (psk 4 (by decide)) (idftMatrix N) :=
  strict_saddle _ (psk_mirror 4 (by decide)) four_psk.1
    (by rw [four_psk.2]; exact one_ne_zero) hn

theorem stationary_optimal (hd : Mirrors d) (h4 : Fourfold d) (hn : 2 ≤ N)
    (r : ℕ) (hr : r = N/2 ∨ r = N-N/2) :
    Stationary d (modulator (linearPhase r : Fin N → ℝ)) ∧
      ∀ φ : Fin N → ℝ, vis d (linearPhase r : Fin N → ℝ) ≤ vis d φ := by
  refine ⟨?_,fun φ => (optimal d h4 hn r hr φ).2⟩
  have h := all_integer_ramps (N := N) d hd h4 (2+(r:ℤ))
  push_cast at h
  exact h

end
end OFDMISAC.Paper3.Station

#print axioms OFDMISAC.Paper3.Station.square_saddle
#print axioms OFDMISAC.Paper3.Station.qpsk_saddle
#print axioms OFDMISAC.Paper3.Station.stationary_optimal
