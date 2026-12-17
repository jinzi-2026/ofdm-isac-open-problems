import ElimThresholds
import StationExamples

/-! # Comparison of actual aperiodic variances under explicit layer hypotheses
The remaining inputs are the first-component identity at the two
modulators and an upper bound on the sum of the last three components
at the ramp. We do not assume bounds on the other layers of the challenger. -/
namespace OFDMISAC.Paper3.Elimination
open Finset
open OFDMISAC.Paper1 OFDMISAC.Paper1.Fourier
noncomputable section
variable {N : ℕ}

open OFDMISAC.Paper2.Ranging (Law word_nonneg)
open OFDMISAC.Paper3.Hoeffding OFDMISAC.Paper3.Wave OFDMISAC.Paper3.Phase
variable {B : Type} [Fintype B] (d : Law B)

def layerVar (U : Transform N) (r : ℕ) :=
  (2*(N:ℝ))^2 * variance d (Wlayer d (truncated N * U) r)

def remainder (U : Transform N) := ∑ r ∈ (Icc 1 4).erase 1, layerVar d U r

theorem splitting (hn : 2 ≤ N) (U : Transform N) :
    0 ≤ remainder d U ∧ variance d (WA d U) = layerVar d U 1 + remainder d U := by
  constructor
  · apply sum_nonneg
    intro r _
    apply mul_nonneg (sq_nonneg _)
    exact sum_nonneg fun x _ => mul_nonneg (word_nonneg d x) (sq_nonneg _)
  · rw [aperiodic_visml d (by omega),remainder,← add_sum_erase _ _ (by decide : 1 ∈ Icc 1 4)]
    simp only [layerVar,mul_add,mul_sum]

lemma phase_orbit (φ : Fin N → ℝ) : Orbit (modulator φ) := by
  refine ⟨0,Equiv.refl _,fun j => cis (φ j),⟨le_rfl,by positivity⟩,fun j => cis_norm _,?_⟩
  intro i j
  simp [modulator,Matrix.mul_diagonal]

theorem qam_comparison {L : ℕ} [NeZero L] (hl : 3 ≤ L) (hn : 2 ≤ N)
    (U : Transform N)
    (hx : threshold ((L:ℝ)^2) ≤ deficit U)
    (h1 : layerVar (Two.grid L) U 1 = firstPoly ((L:ℝ)^2) U)
    (h2 : layerVar (Two.grid L) (modulator (linearPhase (N/2) : Fin N → ℝ)) 1 =
      firstPoly ((L:ℝ)^2) (modulator (linearPhase (N/2) : Fin N → ℝ)))
    (hr : remainder (Two.grid L) (modulator (linearPhase (N/2) : Fin N → ℝ)) ≤
      (N:ℝ)^3 * cH23 ((L:ℝ)^2)) :
    vis (Two.grid L) (linearPhase (N/2) : Fin N → ℝ) < variance (Two.grid L) (WA (Two.grid L) U) := by
  have hm : (9:ℝ) ≤ (L:ℝ)^2 := by exact_mod_cast (show 9 ≤ L^2 by nlinarith)
  let φ : Fin N → ℝ := linearPhase (N/2)
  have hv := modulator_unitary (by omega : 0 < N) φ
  have hb := (first_optimal hn hm _ hv).2.mpr (phase_orbit φ)
  apply cutoff_comparison hn hm U hx
  · obtain ⟨hrem,he⟩ := splitting (Two.grid L) hn U
    rw [he,h1]
    exact le_add_of_nonneg_right hrem
  · change variance (Two.grid L) (WA (Two.grid L) (modulator φ)) ≤ _
    change layerVar (Two.grid L) (modulator φ) 1 = firstPoly ((L:ℝ)^2) (modulator φ) at h2
    rw [(splitting _ hn _).2,h2,hb]
    exact add_le_add_right hr _

end
end OFDMISAC.Paper3.Elimination

#print axioms OFDMISAC.Paper3.Elimination.splitting
#print axioms OFDMISAC.Paper3.Elimination.phase_orbit
#print axioms OFDMISAC.Paper3.Elimination.qam_comparison
