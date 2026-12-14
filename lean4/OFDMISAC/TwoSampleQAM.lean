import TwoSampleVariance
import FinitePACF

/-! # Radial and fourth angular moments of the actual square grid -/
namespace OFDMISAC.Paper3.Two
open Finset
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1 (IsUnitaryMatrix idftMatrix matEntry aperiodicACF)
open OFDMISAC.Paper1.Signal (signal)
open OFDMISAC.Paper2.Ranging (Law wordMass)
open OFDMISAC.Paper3.Hoeffding (WA variance variance_two)
noncomputable section
variable {A : Type} [Fintype A] (d : Law A)

open FinitePACF (axis scaleSq squareQAM scale_pos)
variable {L : ℕ} [NeZero L]

def grid (L : ℕ) [NeZero L] : Law (Fin L × Fin L) where
  sym := squareQAM L
  p _ := 1 / (Fintype.card (Fin L × Fin L) : ℝ)
  nonneg _ := by positivity
  sum_one := by
    have h : (L:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne L)
    simp
    field_simp

lemma grid_silent (L : ℕ) [NeZero L] : Silent (grid L) :=
  quarter _ (FinitePACF.quarter L) (FinitePACF.grid_rot L) (fun _ => rfl)

lemma grid_moment (L n : ℕ) [NeZero L] :
    moment (grid L) n = FinitePACF.moment (squareQAM L) n := by
  simp only [moment,grid,radius,FinitePACF.moment,FinitePACF.radius,FinitePACF.avg,← mul_sum]
  ring

private lemma grid_integral (L : ℕ) [NeZero L] :
    ∑ x, (grid L).p x * (axis x.1^2*axis x.2^2) = (scaleSq L/2)^2 := by
  have h := FinitePACF.axis_2 L
  have he : scaleSq L/2 = FinitePACF.avg (fun i : Fin L => axis i ^ 2) := by
    rw [h,scaleSq]
    ring
  rw [he]
  simp only [grid,FinitePACF.avg,Fintype.sum_prod_type,← mul_sum,← sum_mul,
    Fintype.card_prod,Nat.cast_mul]
  ring

private lemma grid_symm (L : ℕ) [NeZero L] : gamma (grid L) = conj (gamma (grid L)) := by
  have he (x : Fin L × Fin L) : squareQAM L x.swap = Complex.I * conj (squareQAM L x) := by
    simp only [squareQAM,Prod.fst_swap,Prod.snd_swap,map_div₀,map_add,map_mul,
      Complex.conj_ofReal,Complex.conj_I,← mul_div_assoc]
    congr 1
    linear_combination (axis x.2:ℂ) * Complex.I_sq
  have hi : Complex.I^4=1 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq]
    norm_num
  rw [gamma,map_sum]
  symm
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ ?_
  intro x
  simp only [grid,Equiv.prodComm_apply,he,map_mul,map_pow,Complex.conj_ofReal,mul_pow,hi,one_mul]

private lemma real_part (hL : 3 ≤ L) (x : Fin L × Fin L) :
    (squareQAM L x ^ 4).re =
    radius (grid L) x^2 - (8/scaleSq L^2)*(axis x.1^2*axis x.2^2) := by
  have e (z : ℂ) : (z^4).re = (‖z‖^2)^2 - 8*z.re^2*z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [pow_succ,pow_zero,one_mul,Complex.mul_re,Complex.mul_im]
    ring
  have h := scale_pos hL
  rw [e]
  have hr (t : ℂ) (y : ℝ) : (t/(y:ℂ)).re = t.re/y := by
    rw [div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_re]
    rw [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,div_eq_mul_inv]
  have hi (t : ℂ) (y : ℝ) : (t/(y:ℂ)).im = t.im/y := by
    rw [div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_im]
    rw [Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,div_eq_mul_inv]
  simp only [radius,grid,squareQAM,hr,hi,div_pow,Real.sq_sqrt h.le]
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem grid_gamma (hL : 3 ≤ L) :
    gamma (grid L) = (gamma4QAM ((L:ℝ)^2) : ℂ) := by
  have h : 0 < scaleSq L := scale_pos hL
  have hl : (3:ℝ) ≤ L := by exact_mod_cast hL
  have hm : 0 < (L:ℝ)^2-1 := by nlinarith
  have he : (gamma (grid L)).re = moment (grid L) 2 - (8/scaleSq L^2)*(scaleSq L/2)^2 := by
    rw [gamma,Complex.re_sum,moment,← grid_integral,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change (grid L).p x * (squareQAM L x ^ 4).re = _
    rw [real_part hL]
    ring
  apply Complex.ext
  · rw [he,Complex.ofReal_re,grid_moment,FinitePACF.radial_4 hL,mu4QAM,gamma4QAM]
    field_simp
    ring
  · have hh := congrArg Complex.im (grid_symm L)
    rw [Complex.conj_im] at hh
    rw [Complex.ofReal_im]
    linarith

theorem grid_formula (hL : 3 ≤ L) (U : Wave) (hu : IsUnitaryMatrix 2 U) :
    variance (grid L) (WA (grid L) U) =
      C0 (mu4QAM ((L:ℝ)^2)) (mu6QAM ((L:ℝ)^2)) (mu8QAM ((L:ℝ)^2)) +
      C2 (mu4QAM ((L:ℝ)^2)) (mu6QAM ((L:ℝ)^2)) (mu8QAM ((L:ℝ)^2)) * xval U +
      C4 (mu4QAM ((L:ℝ)^2)) (mu6QAM ((L:ℝ)^2)) (mu8QAM ((L:ℝ)^2)) * xval U^2 +
      8*(rel U^4).re * gamma4QAM ((L:ℝ)^2)^2 := by
  have hp : moment (grid L) 1 = 1 := by rw [grid_moment,FinitePACF.radial_2 hL]
  rw [formula _ (grid_silent L) hp U hu]
  simp only [grid_moment,FinitePACF.radial_4 hL,FinitePACF.radial_6 hL,
    FinitePACF.radial_8 hL,grid_gamma hL,Complex.norm_real,Real.norm_eq_abs,sq_abs]

end
end OFDMISAC.Paper3.Two
#print axioms OFDMISAC.Paper3.Two.grid_gamma
#print axioms OFDMISAC.Paper3.Two.grid_formula
