import WaveKernel
import WaveVariance

/-! # Aperiodic VISML on the phase torus

This identifies the variance of the actual finite-law A-ACF energy with a
constant plus a nonnegative multiple of the real cosine sum. No moment
expansion or phase reduction is assumed. -/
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

def modulator (φ : Fin N → ℝ) := idftMatrix N * diagonal (fun i => cis (φ i))
def vis (φ : Fin N → ℝ) := variance d (WA d (modulator φ))

theorem modulator_unitary (hN : 0 < N) (φ : Fin N → ℝ) :
    IsUnitaryMatrix N (modulator φ) := by
  suffices h : (modulator φ)ᴴ * modulator φ = 1 from ⟨h,mul_eq_one_comm.mp h⟩
  rw [modulator,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (idftMatrix N)ᴴ,
    (L1_2_idft_is_unitary N hN).1,Matrix.one_mul]
  have e (i : Fin N) : star (cis (φ i)) * cis (φ i) = 1 := by
    change conj (cis (φ i)) * cis (φ i) = 1
    rw [cis_conj,← cis_add,neg_add_cancel]
    simp [cis]
  ext i j
  rw [mul_diagonal,conjTranspose_apply,diagonal_apply,one_apply]
  by_cases h : i = j
  · subst i
    simpa only [↓reduceIte] using e j
  · simp [h,Ne.symm h]

lemma vis_zero : vis d (fun _ : Fin N => 0) = variance d (WA d (idftMatrix N)) := by
  simp [vis,modulator,cis]

lemma twisted (φ : Fin N → ℝ) (i j : Fin N) (h : i ≠ j) :
    (Q (ofdm N) i j ^ 2 * term d (fun k => cis (φ k)) i j).re =
      ‖gamma d‖^2 * (cos (shift φ i - shift φ j) / ((N:ℝ)^2 * sin (half i j)^4)) := by
  have e : cis (-2*half i j)^2 * (cis (φ i)^4 * conj (cis (φ j))^4) =
      cis (shift φ i - shift φ j) := by
    rw [cis_conj,cis_pow,cis_pow,cis_pow,← cis_add,← cis_add]
    congr 1
    unfold shift half
    push_cast
    ring
  have z : Q (ofdm N) i j ^ 2 * term d (fun k => cis (φ k)) i j =
      ((‖gamma d‖^2 / ((N:ℝ)^2 * sin (half i j)^4) : ℝ) : ℂ) *
        cis (shift φ i - shift φ j) := by
    rw [idft_Q i j h,term,← e,Complex.ofReal_div,Complex.ofReal_mul,
      Complex.ofReal_pow,Complex.ofReal_pow,Complex.ofReal_pow,Complex.ofReal_natCast]
    ring
  rw [z,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,cis_re]
  ring

theorem variance_phase (hd : Fourfold d) (hN : 0 < N) (φ : Fin N → ℝ) :
    vis d φ = (background d (idftMatrix N)).re + ‖gamma d‖^2 * phaseSum φ := by
  have h := congrArg Complex.re
    (phase_identity d hd hN (idftMatrix N) (fun i => cis (φ i)) (fun _ => cis_norm _))
  rw [vis,modulator,← Complex.ofReal_re (variance _ _),h,Complex.add_re]
  congr 1
  simp only [off,Complex.re_sum,phaseSum,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  exact twisted d φ i j (Ne.symm (ne_of_mem_erase hj))

end
end OFDMISAC.Paper3.Wave

#print axioms OFDMISAC.Paper3.Wave.modulator_unitary
#print axioms OFDMISAC.Paper3.Wave.vis_zero
#print axioms OFDMISAC.Paper3.Wave.twisted
#print axioms OFDMISAC.Paper3.Wave.variance_phase
