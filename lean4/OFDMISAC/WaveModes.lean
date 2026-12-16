import WaveDirections

/-! # Normalized Fourier coordinates for the variance Hessian
The factor 16/N uses unit-length Fourier vectors, whereas the earlier
mass function uses unnormalized Fourier coefficients. -/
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


def eig (r q : Fin N) : ℝ := 16 * ‖gamma d‖^2 / N * symbol r q

lemma idft_cis (q k : Fin N) :
    idftMatrix N q k = ((1 / √(N:ℝ) : ℝ) : ℂ) * cis (angle q k) := by
  unfold idftMatrix cis angle ang
  push_cast
  ring_nf

def coords (v : Fin N → ℝ) := (idftMatrix N).mulVec (fun k => (v k : ℂ))

theorem coords_sq (hN : 0 < N) (v : Fin N → ℝ) (q : Fin N) :
    ‖coords v q‖^2 = mass v q / N := by
  let : NeZero N := ⟨hN.ne'⟩
  have hz : (0:ℝ) < N := by exact_mod_cast hN
  have h : coords v q = ((1 / √(N:ℝ) : ℝ) : ℂ) *
      ((↑(∑ j, v j * tone q j) : ℂ) + (↑(∑ j, v j * sine q j) : ℂ) * Complex.I) := by
    simp only [coords,mulVec,dotProduct,idft_cis,Complex.ofReal_sum,sum_mul,
      ← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [cis,Complex.exp_mul_I,tone,sine,Complex.ofReal_mul,Complex.ofReal_mul,
      Complex.ofReal_cos,Complex.ofReal_sin]
    ring
  rw [h,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,one_pow,
    Real.sq_sqrt hz.le,Complex.sq_norm]
  rw [Complex.normSq_apply,mass_sq]
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,
    Complex.mul_im,Complex.I_re,Complex.I_im]
  ring

variable [NeZero N]
theorem spectrum (hd : Fourfold d) (r : Fin N) (v : Fin N → ℝ) :
    HasDerivAt (deriv (perturb d r v)) (∑ q, eig d r q * ‖coords v q‖^2) 0 := by
  have e : (∑ q, eig d r q * ‖coords v q‖^2) = ‖gamma d‖^2 * curvature r v := by
    rw [curvature_spectral]
    simp only [div_eq_mul_inv,mul_sum,sum_mul,eig,coords_sq (NeZero.pos N)]
    refine sum_congr rfl fun q _ => ?_
    ring
  rw [e]
  exact (at_ramp d hd r v).2

theorem edge_exact (hg : gamma d ≠ 0) (hn : 2 ≤ N) (q : Fin N) (hq : q ≠ 0) :
    0 < ‖gamma d‖^2 * (16 * edge N / N) ∧
    ‖gamma d‖^2 * (16 * edge N / N) ≤ eig d (central N) q ∧
    (‖gamma d‖^2 * (16 * edge N / N) = eig d (central N) q ↔
      q.val = 1 ∨ q.val = N-1) := by
  have hp := pow_pos (norm_pos_iff.mpr hg) 2
  refine ⟨mul_pos hp (edge_positive hn),?_⟩
  have c : 0 < 16 * ‖gamma d‖^2 / (N:ℝ) := by positivity
  rw [eig,show ‖gamma d‖^2 * (16 * edge N / N) =
    (16 * ‖gamma d‖^2 / N) * edge N by ring,mul_le_mul_iff_right₀ c,
    mul_right_inj' c.ne']
  exact minimizing_modes q hq

theorem global_zero (r : Fin N) : eig d r 0 = 0 := by
  simp only [eig,symbol,add_zero,sub_zero]
  ring

end
end OFDMISAC.Paper3.Wave

#print axioms OFDMISAC.Paper3.Wave.coords_sq
#print axioms OFDMISAC.Paper3.Wave.spectrum
#print axioms OFDMISAC.Paper3.Wave.edge_exact
#print axioms OFDMISAC.Paper3.Wave.global_zero
