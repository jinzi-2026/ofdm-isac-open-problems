import GuardFrame
import MidpointFrame

/-! # The two complementary Fourier columns for the real (4,6) frame -/

namespace OFDMISAC.Paper1.GuardQuartic
open Matrix Finset
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Ambiguity
open OFDMISAC.Paper1.Guard
noncomputable section

def D (d k : Fin 6) := midpoint 4 d * (idftMatrix 6)ᴴ d k

private theorem trig (d : Fin 6) :
    Complex.exp (Real.pi / 6 * Complex.I) ^ d.val =
      (↑(missing (Real.sqrt 3) 0 d) + ↑(missing (Real.sqrt 3) 1 d) * Complex.I) / 2 := by
  have a : Complex.exp (Real.pi / 6 * Complex.I) =
      (↑(Real.sqrt 3) + Complex.I)/2 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_ofNat (n:=6),← Complex.ofReal_div,
      ← Complex.ofReal_cos,← Complex.ofReal_sin,Real.cos_pi_div_six,Real.sin_pi_div_six]
    push_cast
    ring
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [a]
  let z : ℂ := (↑(Real.sqrt 3) + Complex.I)/2
  have h3 : z^3 = Complex.I := by
    apply Complex.ext <;> norm_num [z,pow_succ,Complex.div_re,Complex.div_im,
      Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
    all_goals ring_nf
    all_goals simp only [show Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 by rw [pow_succ,h],h]
    all_goals ring
  have h2 : z^2 = (1 + ↑(Real.sqrt 3) * Complex.I)/2 := by
    apply Complex.ext <;> norm_num [z,pow_succ,Complex.div_re,Complex.div_im,
      Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
    all_goals ring_nf
    all_goals simp only [h]
    all_goals ring
  have h4 : z^4 = Complex.I*z := by rw [pow_succ,h3]
  have h5 : z^5 = Complex.I*((1 + ↑(Real.sqrt 3) * Complex.I)/2) := by
    rw [show 5 = 3+2 by decide,pow_add,h3,h2]
  change z ^ d.val = _
  fin_cases d <;> norm_num [missing,h2,h3,h4,h5]
  all_goals try unfold z
  all_goals ring_nf
  all_goals rw [Complex.I_sq]
  all_goals ring

theorem column4 (d : Fin 6) :
    D d 4 = scale 6 * ((↑(missing (Real.sqrt 3) 0 d) +
      ↑(missing (Real.sqrt 3) 1 d) * Complex.I) / 2) := by
  rw [D,entry,mul_left_comm,← trig,← Complex.exp_nat_mul,Guard.midpoint,character,← Complex.exp_add]
  have h := Complex.exp_int_mul_two_pi_mul_I (-(d.val:ℤ))
  conv_rhs =>
    rw [← mul_one (Complex.exp _)]
    arg 2
    rw [← h]
  rw [← Complex.exp_add]
  congr 2
  norm_num
  ring

theorem column5 (d : Fin 6) : D d 5 = conj (D d 4) :=
  phase_pair (by decide : 4 ≤ 6) d 5 4 2 (by decide)

def complexFrame (θ : ℝ) : Matrix (Fin 6) (Fin 4) ℂ :=
  fun d j => ↑(C θ d j)

theorem frame_gram (θ : ℝ) : (complexFrame θ)ᴴ * complexFrame θ = 1 := by
  ext i j
  have h := congr_fun (congr_fun (realization θ).1 i) j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] at h
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,complexFrame,Complex.star_def,
    Complex.conj_ofReal,← Complex.ofReal_mul,← Complex.ofReal_sum,h,Matrix.one_apply]
  split <;> simp

theorem frame_missing (θ : ℝ) (j : Fin 4) :
    (∑ d, conj (D d 4) * complexFrame θ d j) = 0 ∧
    (∑ d, conj (D d 5) * complexFrame θ d j) = 0 := by
  have zero (i : Fin 2) :
      ∑ d, (↑(missing (Real.sqrt 3) i d) : ℂ) * complexFrame θ d j = 0 := by
    have h := congr_fun (congr_fun (realization θ).2.1 i) j
    simp only [Matrix.mul_apply,Matrix.zero_apply] at h
    simp only [complexFrame,← Complex.ofReal_mul,← Complex.ofReal_sum,h,Complex.ofReal_zero]
  have h : ∑ d, D d 4 * complexFrame θ d j = 0 := by
    simp_rw [column4, mul_assoc,div_mul_eq_mul_div,add_mul,
      mul_right_comm _ Complex.I (complexFrame θ _ j)]
    simp only [div_eq_mul_inv,← mul_sum,← sum_mul,sum_add_distrib,zero]
    ring
  constructor
  · have hc := congrArg (conj : ℂ → ℂ) h
    simpa only [map_sum,map_mul,complexFrame,Complex.conj_ofReal,map_zero] using hc
  · simpa only [column5,starRingEnd_self_apply] using h

end
end OFDMISAC.Paper1.GuardQuartic

#print axioms OFDMISAC.Paper1.GuardQuartic.column4
#print axioms OFDMISAC.Paper1.GuardQuartic.frame_gram
#print axioms OFDMISAC.Paper1.GuardQuartic.frame_missing
