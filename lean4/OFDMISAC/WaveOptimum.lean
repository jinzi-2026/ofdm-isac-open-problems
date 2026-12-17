import WaveBridge

/-! # Global phase optimum and gap for the finite-law A-ACF variance
The minimization domain is all diagonal unitary phase changes to IDFT.
The zero complex fourth moment is handled separately. -/
namespace OFDMISAC.Paper3.Wave
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1
open OFDMISAC.Paper1.Fourier (truncated)
open OFDMISAC.Paper2.Ranging (Law wordMass independent)
open OFDMISAC.Paper3.Hoeffding
noncomputable section
variable {A : Type} [Fintype A] {N M : ℕ} (d : Law A)

open OFDMISAC.Paper3.Phase
open Real

variable [NeZero N]

theorem optimal (hd : Fourfold d) (hN : 2 ≤ N) (r : ℕ)
    (hr : r = N/2 ∨ r = N-N/2) (φ : Fin N → ℝ) :
    vis d (linearPhase r : Fin N → ℝ) =
      (background d (idftMatrix N)).re + ‖gamma d‖^2 * T N (N/2) ∧
    vis d (linearPhase r : Fin N → ℝ) ≤ vis d φ := by
  have h := global_phase hN r hr φ
  rw [variance_phase d hd (by omega),variance_phase d hd (by omega)]
  exact ⟨by rw [h.1],add_le_add_right (mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)) _⟩

theorem flat (hd : Fourfold d) (hg : gamma d = 0) (φ ψ : Fin N → ℝ) :
    vis d φ = vis d ψ := by
  simp only [variance_phase d hd (NeZero.pos N),hg,norm_zero,zero_pow (by decide : 2 ≠ 0),
    zero_mul]

theorem plain_optimal_iff (hd : Fourfold d) (hg : gamma d ≠ 0) (hN : 2 ≤ N) :
    (∀ φ : Fin N → ℝ, variance d (WA d (idftMatrix N)) ≤ vis d φ) ↔
      N = 3 ∨ N = 4 ∨ N = 5 := by
  have hp : 0 < ‖gamma d‖ ^ 2 := pow_pos (norm_pos_iff.mpr hg) _
  rw [← vis_zero,← plain_iff hN]
  simp only [variance_phase d hd (by omega : 0 < N),add_le_add_iff_left,mul_le_mul_iff_right₀ hp]

theorem exact_gap (hd : Fourfold d) (hN : 2 ≤ N) (r : ℕ) (hr : r = N/2 ∨ r = N-N/2) :
    variance d (WA d (idftMatrix N)) - vis d (linearPhase r : Fin N → ℝ) =
      ‖gamma d‖^2 * (T N 2 - T N (N/2)) := by
  rw [← vis_zero,variance_phase d hd (by omega),plain_phase hN,
    (optimal d hd hN r hr (fun _ => 0)).1]
  ring

theorem parity_gap (hd : Fourfold d) (hN : 2 ≤ N) (r : ℕ) (hr : r = N/2 ∨ r = N-N/2) :
    variance d (WA d (idftMatrix N)) - vis d (linearPhase r : Fin N → ℝ) =
      ‖gamma d‖^2 * (if N = 2 then 1 else if Even N then
        ((N:ℝ)-4)^2*((N:ℝ)^2+8*N-8)/(24*N)
        else ((N:ℝ)-5)*(N-3)*(N-1)*(N+9)/(24*N)) := by
  rw [exact_gap d hd hN r hr]
  congr 1
  split
  · subst N
    exact gap_two
  split
  · exact gap_even ‹_›
  · exact gap_odd (Nat.not_even_iff_odd.mp ‹_›)

theorem strict_improvement (hd : Fourfold d) (hg : gamma d ≠ 0) (h : N = 2 ∨ 6 ≤ N)
    (r : ℕ) (hr : r = N/2 ∨ r = N-N/2) :
    vis d (linearPhase r : Fin N → ℝ) < variance d (WA d (idftMatrix N)) := by
  have hN : 2 ≤ N := by omega
  apply sub_pos.mp
  rw [exact_gap d hd hN r hr]
  refine mul_pos (pow_pos (norm_pos_iff.mpr hg) _) (sub_pos.mpr ?_)
  exact lt_of_le_of_ne (minimum (by omega) 2 hN)
    (Ne.symm (mt (mode_two hN).mp (by omega)))

end
end OFDMISAC.Paper3.Wave

#print axioms OFDMISAC.Paper3.Wave.optimal
#print axioms OFDMISAC.Paper3.Wave.flat
#print axioms OFDMISAC.Paper3.Wave.plain_optimal_iff
#print axioms OFDMISAC.Paper3.Wave.exact_gap
#print axioms OFDMISAC.Paper3.Wave.parity_gap
#print axioms OFDMISAC.Paper3.Wave.strict_improvement
