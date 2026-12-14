import GuardRotation
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The two-dimensional landscape on the complex unitary group -/
namespace OFDMISAC.Paper1.Landscape
open Finset Filter Topology
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Fourier (fourth fourth_eq_cpFreeL4Mat)
open OFDMISAC.Paper1.Guard (turn turn_unitary)
noncomputable section

abbrev Wave := Matrix (Fin 2) (Fin 2) ℂ
def p (U : Wave) := ‖U 0 0‖ ^ 2

lemma column (U : Wave) (hu : IsUnitaryMatrix 2 U) (i : Fin 2) :
    ‖U 0 i‖^2 + ‖U 1 i‖^2 = 1 := by
  have h := congrArg (fun V : Wave => (V i i).re) hu.1
  simpa only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,Complex.star_def,
    mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.add_re,Complex.ofReal_re,
    Matrix.one_apply_eq,Complex.one_re] using h

lemma row (U : Wave) (hu : IsUnitaryMatrix 2 U) :
    ‖U 0 0‖^2 + ‖U 0 1‖^2 = 1 := by
  have h := congrArg (fun V : Wave => (V 0 0).re) hu.2
  simpa only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,Complex.star_def,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.add_re,Complex.ofReal_re,
    Matrix.one_apply_eq,Complex.one_re] using h

private lemma lag0 (U : Wave) (hu : IsUnitaryMatrix 2 U) (j : Fin 2) :
    aperiodicACF 2 (matEntry 2 U j.val) 0 = 1 := by
  have h := column U hu j
  have e : ((‖U 0 j‖^2 + ‖U 1 j‖^2 : ℝ) : ℂ) = 1 := by rw [h,Complex.ofReal_one]
  simp [aperiodicACF,matEntry,show j.val ≤ 1 by omega,sum_range_succ,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simpa using e

private lemma lag1 (U : Wave) (j : Fin 2) :
    ‖aperiodicACF 2 (matEntry 2 U j.val) 1‖^2 = ‖U 1 j‖^2 * ‖U 0 j‖^2 := by
  simp [aperiodicACF,matEntry,show j.val ≤ 1 by omega,mul_pow]

theorem formula (U : Wave) (hu : IsUnitaryMatrix 2 U) :
    fourth 2 U = 1/2 + p U*(1-p U) := by
  have h1 : ‖U 1 0‖^2 = 1 - p U := by unfold p; linarith [column U hu 0]
  have h2 : ‖U 0 1‖^2 = 1 - p U := by unfold p; linarith [row U hu]
  have h3 : ‖U 1 1‖^2 = p U := by linarith [column U hu 1]
  rw [fourth_eq_cpFreeL4Mat _ (by decide),cpFreeL4Mat,
    ← Fin.sum_univ_eq_sum_range _ 2]
  simp only [show 2-1 = 1 by decide,Icc_self,sum_singleton,lag0 U hu,lag1,norm_one,Fin.sum_univ_two]
  rw [h1,h2,h3]
  unfold p
  push_cast
  ring

def path (U : Wave) (t : ℝ) := turn 0 1 (Real.cos t) (Real.sin t) U

theorem path_unitary (U : Wave) (hu : IsUnitaryMatrix 2 U) (t : ℝ) :
    IsUnitaryMatrix 2 (path U t) :=
  turn_unitary 0 1 (by decide) _ _ (Real.cos_sq_add_sin_sq t) U hu

lemma path_zero (U : Wave) : path U 0 = U := by
  apply Matrix.ext
  intro i j
  simp [path,turn]

lemma continuous_path (U : Wave) : Continuous (path U) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [path,turn] <;> fun_prop

lemma continuous_p : Continuous p := by
  unfold p
  fun_prop

lemma sym_step (U : Wave) (hu : IsUnitaryMatrix 2 U) (t : ℝ) :
    p (path U t) + p (path U (-t)) = 2*p U + 2*(Real.sin t)^2 * (1-2*p U) := by
  have h (r : ℝ) : path U r 0 0 = Real.cos r * U 0 0 + Real.sin r * U 1 0 := by
    simp [path,turn]
    ring
  have e (x y : ℂ) : ‖x+y‖^2 + ‖x-y‖^2 = 2*‖x‖^2 + 2*‖y‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im]
    ring
  unfold p
  rw [h,h,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,neg_mul,← sub_eq_add_neg,e]
  simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [show ‖U 1 0‖^2 = 1 - ‖U 0 0‖^2 by linarith [column U hu 0]]
  linear_combination 2*‖U 0 0‖^2 * Real.cos_sq_add_sin_sq t

end
end OFDMISAC.Paper1.Landscape

#print axioms OFDMISAC.Paper1.Landscape.formula
#print axioms OFDMISAC.Paper1.Landscape.path_unitary
