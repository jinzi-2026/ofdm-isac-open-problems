import GuardEndpoints

/-! # The last N columns of the reflection in the Householder construction -/
namespace OFDMISAC.Paper1.Guard
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Ambiguity
noncomputable section
variable {N M : ℕ}

def a (N : ℕ) := 1 / Real.sqrt ((N : ℝ)+1)
def b (N : ℕ) := (1-a N) / N

lemma a_sq (N : ℕ) : a N ^ 2 = 1/((N : ℝ)+1) := by
  rw [a,div_pow,Real.sq_sqrt (by positivity),one_pow]

lemma b_eq (hN : 0 < N) : b N = (a N)^2/(1+a N) := by
  have ha : 0 < a N := by unfold a; positivity
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  unfold b
  field_simp
  nlinarith [show a N ^2 * (N+1 : ℝ) = 1 from by rw [a_sq]; field_simp]

def col (N : ℕ) : Matrix (Fin (N+1)) (Fin N) ℂ :=
  fun i j => ((Fin.cases (motive := fun _ => ℝ) (-a N)
    (fun k => (if k = j then 1 else 0) - b N) i : ℝ) : ℂ)

lemma col_sum (hN : 0 < N) (j : Fin N) : ∑ i, col N i j = 0 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [col,← Complex.ofReal_sum,Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ,
    sum_sub_distrib,sum_ite_eq',mem_univ,↓reduceIte,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,b]
  rw [mul_div_cancel₀ _ hn.ne']
  simp

lemma col_gram (hN : 0 < N) : (col N)ᴴ * col N = 1 := by
  ext i j
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have e (k : Fin N) :
      ((if k = i then 1 else 0) - b N) * ((if k = j then 1 else 0) - b N) =
      (if k = i then (if i = j then 1 else 0) else 0) -
      (if k = i then b N else 0) - (if k = j then b N else 0) + b N ^ 2 := by
    split_ifs <;> first | ring1 | grind
  have he : a N ^ 2 - 2*b N + N*(b N)^2 = 0 := by
    unfold b
    field_simp
    nlinarith [show a N ^2 * (N+1 : ℝ) = 1 from by rw [a_sq]; field_simp]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,col,Complex.star_def,Complex.conj_ofReal,
    ← Complex.ofReal_mul,← Complex.ofReal_sum,Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ,
    e,sum_add_distrib,sum_sub_distrib,sum_ite_eq',mem_univ,↓reduceIte,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Matrix.one_apply]
  split <;> simp only [← Complex.ofReal_zero,← Complex.ofReal_one,Complex.ofReal_inj] <;> linarith

lemma col_fourth (hN : 0 < N) :
    ∑ j, ∑ i, ‖col N i j‖^4 = householderG1Val N := by
  have he (j : Fin N) : ∑ i, ‖col N i j‖^4 =
      a N ^ 4 + ((1-b N)^4 - b N^4 + N*b N^4) := by
    have e (k : Fin N) : ((if k = j then 1 else 0) - b N)^4 =
        (if k = j then (1-b N)^4 - b N^4 else 0) + b N^4 := by
      split <;> ring
    simp only [col,Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ,Complex.norm_real,
      Real.norm_eq_abs,e,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,Even.pow_abs (by decide : Even 4),Even.neg_pow (by decide : Even 4)]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : a N ^ 4 = 1/((N : ℝ)+1)^2 := by
    rw [show (4 : ℕ) = 2*2 by decide,pow_mul,a_sq,div_pow,one_pow]
  rw [ha,householderG1Val]
  simp only [b,a]
  field_simp
  ring


end
end OFDMISAC.Paper1.Guard


#print axioms OFDMISAC.Paper1.Guard.col_gram
#print axioms OFDMISAC.Paper1.Guard.col_fourth
