import Paper1_CPFreeComplete
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Exact matrices in the three-sample QPSK comparison -/
namespace OFDMISAC.Paper3.Three
open scoped ComplexConjugate Matrix
open OFDMISAC.Paper1 (idftMatrix IsUnitaryMatrix)
open Complex (I)
noncomputable section

def raw : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 1;
     1+I, 0, 0;
     0, -1, 1]

def candidate := ((1 : ℂ) / Real.sqrt 2) • raw

theorem candidate_unitary : IsUnitaryMatrix 3 candidate := by
  have h : rawᴴ * raw = (2:ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext i j
    all_goals fin_cases i <;> fin_cases j <;>
      norm_num +decide [raw,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ]
    all_goals linear_combination -Complex.I_sq
  have h2 : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
  have hu : candidateᴴ * candidate = 1 := by
    rw [candidate,Matrix.conjTranspose_smul,Complex.star_def,map_div₀,map_one,
      Complex.conj_ofReal,smul_mul_assoc,mul_smul_comm,h,smul_smul,smul_smul]
    rw [← pow_two,div_pow,h2]
    norm_num
  exact ⟨hu,mul_eq_one_comm.mp hu⟩

theorem middle_phase :
    candidate 1 0 = Complex.exp (((Real.pi/4 : ℝ) : ℂ) * I) := by
  have h2 : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
    Real.cos_pi_div_four,Real.sin_pi_div_four]
  change 1 / (Real.sqrt 2 : ℂ) * (1 + I) = _
  push_cast
  field_simp
  linear_combination -(1+I)*h2

def fourierRaw : Matrix (Fin 3) (Fin 3) ℂ :=
  !![2, 2, 2;
     2, -1 + Real.sqrt 3 * I, -1 - Real.sqrt 3 * I;
     2, -1 - Real.sqrt 3 * I, -1 + Real.sqrt 3 * I]

theorem idft_exact :
    (2 * (Real.sqrt 3 : ℂ)) • idftMatrix 3 = fourierRaw := by
  let t : ℂ := 2 * (Real.pi : ℂ) * I / 3
  have h : Complex.exp t = -1/2 + Real.sqrt 3 / 2 * I := by
    have e : t = (((Real.pi-Real.pi/3 : ℝ) : ℂ) * I) := by
      dsimp [t]
      push_cast
      ring
    rw [e,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,Real.cos_pi_sub,
      Real.sin_pi_sub,Real.cos_pi_div_three,Real.sin_pi_div_three]
    push_cast
    ring
  have h' : Complex.exp (2 * t) = -1/2 - Real.sqrt 3 / 2 * I := by
    have h2 : (Real.sqrt 3 : ℂ)^2 = 3 := by
      exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))
    rw [two_mul,Complex.exp_add,h,← pow_two]
    linear_combination I^2/4 * h2 + 3/4 * Complex.I_sq
  have h'' : Complex.exp (4 * t) = Complex.exp t := by
    rw [show 4*t = 2*(Real.pi : ℂ)*I + t by dsimp [t]; ring,
      Complex.exp_add,Complex.exp_two_pi_mul_I,one_mul]
  have hn : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 3 ≠ 0)
  have e (i j : Fin 3) : (2 * (Real.sqrt 3 : ℂ)) * idftMatrix 3 i j =
      2 * Complex.exp ((j.val:ℂ) * i.val * t) := by
    simp only [idftMatrix,Nat.cast_ofNat,Complex.ofReal_div,Complex.ofReal_one,← mul_assoc]
    rw [show 2 * (Real.sqrt 3:ℂ) * (1/Real.sqrt 3) = 2 by field_simp]
    congr 2
    dsimp [t]
    ring
  apply Matrix.ext
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,e]
  fin_cases i <;> fin_cases j <;>
    norm_num [fourierRaw,h'',h',h] <;> ring

#print axioms OFDMISAC.Paper3.Three.candidate_unitary
#print axioms OFDMISAC.Paper3.Three.middle_phase
#print axioms OFDMISAC.Paper3.Three.idft_exact

end
end OFDMISAC.Paper3.Three
