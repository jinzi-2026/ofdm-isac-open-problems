import TwoSampleVariance

/-! # Extreme phases and magnitudes in U(2) -/
namespace OFDMISAC.Paper3.Two
open Finset
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1 (IsUnitaryMatrix idftMatrix matEntry aperiodicACF)
open OFDMISAC.Paper1.Signal (signal)
open OFDMISAC.Paper2.Ranging (Law wordMass)
open OFDMISAC.Paper3.Hoeffding (WA variance variance_two)
noncomputable section
variable {A : Type} [Fintype A] (d : Law A)

open OFDMISAC.Paper1 (L1_2_idft_is_unitary)
open Matrix

lemma rel_norm (U : Wave) : ‖rel U‖^2 = mix U := by
  simp [rel,mix,p,q,mul_pow]

lemma phase_lower (U : Wave) :
    8*(rel U ^ 4).re = 16*((rel U ^ 2).re)^2 - xval U^2/2 := by
  rw [xval,← rel_norm,show (4:ℕ)=2*2 by decide,pow_mul]
  have h : ‖rel U ^ 2‖^2 = (‖rel U‖^2)^2 := by rw [norm_pow]
  rw [Complex.sq_norm,Complex.normSq_apply] at h
  rw [pow_two (rel U ^ 2),Complex.mul_re]
  nlinarith

lemma phase_upper (U : Wave) :
    8*(rel U ^ 4).re = xval U^2/2 - 16*((rel U ^ 2).im)^2 := by
  rw [xval,← rel_norm,show (4:ℕ)=2*2 by decide,pow_mul]
  have h : ‖rel U ^ 2‖^2 = (‖rel U‖^2)^2 := by rw [norm_pow]
  rw [Complex.sq_norm,Complex.normSq_apply] at h
  rw [pow_two (rel U ^ 2),Complex.mul_re]
  nlinarith

lemma balanced_iff (U : Wave) (hu : IsUnitaryMatrix 2 U) :
    xval U = 1 ↔ p U = 1/2 := by
  have e := row_one U hu
  rw [xval,mix]
  constructor <;> intro h <;> nlinarith [sq_nonneg (p U-1/2)]

def twist (z : ℂ) : Wave :=
  idftMatrix 2 * diagonal (fun i => if i=0 then (1:ℂ) else z)

lemma twist_unitary (z : ℂ) (hz : ‖z‖=1) : IsUnitaryMatrix 2 (twist z) := by
  let D : Wave := diagonal (fun i => if i=0 then (1:ℂ) else z)
  have h : Dᴴ * D = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D,Matrix.mul_apply,Matrix.diagonal_apply,
        mul_comm (conj z),Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
  have e : (twist z)ᴴ * twist z = 1 := by
    change (idftMatrix 2 * D)ᴴ * (idftMatrix 2 * D) = 1
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (idftMatrix 2)ᴴ,
      (L1_2_idft_is_unitary 2 (by decide)).1,one_mul,h]
  exact ⟨e,mul_eq_one_comm.mp e⟩

lemma twist_rel (z : ℂ) : rel (twist z) = conj z / 2 := by
  have h : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
  simp [twist,rel,idftMatrix,Matrix.mul_diagonal]
  field_simp
  linear_combination -conj z * h

lemma twist_x (z : ℂ) (hz : ‖z‖=1) : xval (twist z) = 1 := by
  rw [xval,← rel_norm,twist_rel,norm_div,Complex.norm_conj,hz]
  norm_num

def eighth : ℂ := (1+Complex.I)/(Real.sqrt 2 : ℂ)
def rotated := twist eighth

lemma eighth_sq : eighth ^ 2 = Complex.I := by
  have h : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
  rw [eighth,div_pow,h]
  linear_combination Complex.I_sq/2

lemma eighth_norm : ‖eighth‖=1 := by
  have h := congrArg norm eighth_sq
  rw [norm_pow,Complex.norm_I] at h
  nlinarith [norm_nonneg eighth]

theorem rotated_data : IsUnitaryMatrix 2 rotated ∧ xval rotated = 1 ∧
    (rel rotated ^ 2).re = 0 := by
  refine ⟨twist_unitary _ eighth_norm,twist_x _ eighth_norm,?_⟩
  rw [rotated,twist_rel,div_pow,← map_pow,eighth_sq]
  norm_num [Complex.div_re]

theorem plain_data : IsUnitaryMatrix 2 (idftMatrix 2) ∧ xval (idftMatrix 2) = 1 ∧
    rel (idftMatrix 2) = 1/2 := by
  have h : twist 1 = idftMatrix 2 := by simp [twist]
  rw [← h,twist_rel]
  exact ⟨twist_unitary 1 (by simp),twist_x 1 (by simp),by simp⟩

end
end OFDMISAC.Paper3.Two
#print axioms OFDMISAC.Paper3.Two.rotated_data
#print axioms OFDMISAC.Paper3.Two.plain_data
