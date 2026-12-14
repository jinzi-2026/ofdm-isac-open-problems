import GuardEndpoints

/-! # The Gaussian-rational (3,4) example
The objective is computed at the actual unitary by folding its five
signed lags into four bins. No exponential is approximated.
-/
namespace OFDMISAC.Paper1.Guard
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Ambiguity
noncomputable section
variable {N M : ℕ}

open Complex (I)

def example34 : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => (if i.val = 1 then (if j.val = 2 then -2*I else 4)
    else (if j.val = 2 then (if i.val = 0 then 4 else -4)
      else (if j.val = 0 then 3 else -3) + (if i.val = 0 then -I else I))) / 6

@[local simp] private lemma ne20 : (2:Fin 3) ≠ 0 := by decide
@[local simp] private lemma conj3 : conj (3:ℂ) = 3 := map_ofNat _ _
@[local simp] private lemma conj4 : conj (4:ℂ) = 4 := map_ofNat _ _
@[local simp] private lemma conj6 : conj (6:ℂ) = 6 := map_ofNat _ _

theorem unitary34 : IsUnitaryMatrix 3 example34 := by
  have h : example34ᴴ * example34 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Fin.sum_univ_three,
        example34,Matrix.one_apply,Complex.ext_iff,Complex.div_re,Complex.div_im,
        Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  exact ⟨h,mul_eq_one_comm.mp h⟩

private lemma fold34 (u : Fin 3 → ℂ) :
    ∑ l, ‖cyclic (by decide : 0 < 4) u l‖^2 =
    ‖correlation u 0‖^2 + ‖correlation u 1‖^2 +
      ‖correlation u 2 + conj (correlation u 2)‖^2 + ‖correlation u 1‖^2 := by
  have e : Icc 1 (3-1 : ℕ) = {1,2} := by decide
  have b (l : Fin 4) : cyclic (by decide : 0 < 4) u l =
      (if (0 : Fin 4) = l then correlation u 0 else 0) +
      (((if (1 : Fin 4) = l then correlation u 1 else 0) +
        (if (3 : Fin 4) = l then conj (correlation u 1) else 0)) +
       ((if (2 : Fin 4) = l then correlation u 2 else 0) +
        (if (2 : Fin 4) = l then conj (correlation u 2) else 0))) := by
    rw [cyclic,sum_delays (by decide : 0 < 3),e,sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [neg_correlation]
    rfl
  simp_rw [b]
  simp +decide [Fin.sum_univ_succ]
  ring

private lemma values (j : Fin 3) :
    ∑ l, ‖cyclic (by decide : 0 < 4) (fun i => example34 i j) l‖^2 = 59/27 := by
  rw [fold34]
  fin_cases j <;> norm_num [correlation,diff,Fin.sum_univ_three,example34,
    Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.div_re,Complex.div_im]

theorem value34 : objective (by decide : 3 ≤ 4) example34 = 59/36 := by
  have h := total_eq (by decide : 0 < 4) (by decide : 3 ≤ 4) example34
  simp only [total,values,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  norm_num at h
  linarith

theorem beats34 : IsUnitaryMatrix 3 example34 ∧
    objective (by decide : 3 ≤ 4) (idftMatrix 3) < objective (by decide : 3 ≤ 4) example34 := by
  refine ⟨unitary34,?_⟩
  rw [value34,idft_value (by decide : 2 ≤ 3) (by decide : 3 < 4)]
  norm_num

end
end OFDMISAC.Paper1.Guard

#print axioms OFDMISAC.Paper1.Guard.value34
#print axioms OFDMISAC.Paper1.Guard.beats34
