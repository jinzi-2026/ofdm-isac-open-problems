import InsufficientGuard
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # A first variation of the actual rectangular Fourier objective

Differentiate a two-row rotation at IDFT. Its velocity is a difference
of two Fourier atoms, including the common normalization factor. -/
namespace OFDMISAC.Paper1.Guard
open Finset Matrix Real
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Ambiguity
noncomputable section
variable {N M : ℕ}

lemma fourth_deriv (f : ℝ → ℂ) (v : ℂ) (h : HasDerivAt f v 0) :
    HasDerivAt (fun t => ‖f t‖^4) (4 * (f 0 * conj (f 0) * f 0 * conj v).re) 0 := by
  have hc : HasDerivAt (fun t => conj (f t)) (conj v) 0 :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h
  have hd : HasDerivAt (fun t => (f t * conj (f t)).re)
      (v * conj (f 0) + f 0 * conj v).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (h.mul hc)
  have he : (fun t => ‖f t‖^4) = fun t => (f t * conj (f t)).re^2 := by
    funext t
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,← pow_mul]
  rw [he]
  convert hd.pow 2 using 1
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.add_re,Nat.cast_ofNat,show 2-1 = (1:ℕ) by decide,pow_one]
  ring

def shifted (d : Fin M) (j z g : Fin N) (t : ℝ) :=
  plane d j + (((cos t:ℂ)-1) * (atom d j z z + atom d j g g) +
    (sin t:ℂ) * (atom d j z g - atom d j g z))

lemma shifted_deriv (d : Fin M) (j z g : Fin N) :
    HasDerivAt (shifted d j z g) (atom d j z g - atom d j g z) 0 := by
  have h := ((((Real.hasDerivAt_cos 0).ofReal_comp.sub_const (1:ℂ)).mul_const
    (atom d j z z + atom d j g g)).add
    ((Real.hasDerivAt_sin 0).ofReal_comp.mul_const (atom d j z g - atom d j g z))).const_add
      (plane d j)
  unfold shifted
  simpa only [Real.sin_zero,Real.cos_zero,neg_zero,Complex.ofReal_zero,
    Complex.ofReal_one,zero_mul,one_mul,zero_add,Pi.add_apply] using h

lemma turn_factor (h : N ≤ M) (z g : Fin N) (d : Fin M) (j : Fin N) (t : ℝ) :
    (rect h * turn z g (cos t) (sin t) (idftMatrix N)) d j =
      (scale M * scale N) * shifted d j z g t := by
  have pair (p q : Fin N) :
      rect h d p * idftMatrix N q j = (scale M * scale N) * atom d j p q := by
    have he : idftMatrix N q j = scale N * conj (character j q.val) := by
      simpa [Matrix.conjTranspose_apply,Complex.star_def,scale] using
        congrArg (conj : ℂ → ℂ) (entry j q)
    rw [rect,entry,Fin.val_castLE,he,atom]
    ring
  have e : (rect h * idftMatrix N) d j = (scale M * scale N) * plane d j := by
    simp only [Matrix.mul_apply,pair,plane,mul_sum]
  rw [turn_spectrum,e,mul_add (rect h d z),mul_sub (rect h d g),
    mul_left_comm (rect h d z),mul_left_comm (rect h d z),mul_left_comm (rect h d g),
    mul_left_comm (rect h d g),pair,pair,pair,pair,shifted]
  ring

end
end OFDMISAC.Paper1.Guard

#print axioms OFDMISAC.Paper1.Guard.fourth_deriv
#print axioms OFDMISAC.Paper1.Guard.shifted_deriv
#print axioms OFDMISAC.Paper1.Guard.turn_factor
