import GuardFold

/-! # Midpoint phasing of the retained and missing DFT columns

The reversal matrix P pairs the retained frequencies. Multiplication
by ((1+i)I + (1-i)P)/2 produces a real orthonormal frame, including
the fixed middle column in odd dimension.
-/
namespace OFDMISAC.Paper1.Guard
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Ambiguity
noncomputable section
variable {N M : ℕ}

def midpoint (N : ℕ) (d : Fin M) :=
  Complex.exp (-Real.pi * (Complex.I:ℂ) * d.val * ((M:ℂ)-N+1) / M)

lemma midpoint_norm (N : ℕ) (d : Fin M) : ‖midpoint N d‖ = 1 := by
  rw [midpoint,Complex.norm_exp]
  simp [Complex.div_re,Complex.mul_re,Complex.mul_im]

lemma phase_pair (h : N ≤ M) (d i j : Fin M) (k : ℕ)
    (hk : i.val+j.val+(M-N+1)=M*k) :
    midpoint N d * (idftMatrix M)ᴴ d i =
      conj (midpoint N d * (idftMatrix M)ᴴ d j) := by
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt d.isLt))
  have e : (i.val:ℂ)+j.val+((M:ℂ)-N+1) = M*k := by
    have ht := congrArg (Nat.cast : ℕ → ℂ) hk
    push_cast [Nat.cast_sub h] at ht
    exact ht
  rw [entry,entry,map_mul,map_mul,show conj (scale M) = scale M from Complex.conj_ofReal _,
    mul_left_comm,mul_left_comm (conj (midpoint _ _))]
  congr 1
  unfold midpoint character
  rw [← Complex.exp_conj,← Complex.exp_conj,← Complex.exp_add,← Complex.exp_add]
  let l := -((d.val:ℤ)*k)
  have hl := Complex.exp_int_mul_two_pi_mul_I l
  conv_rhs =>
    rw [← mul_one (Complex.exp _)]
    arg 2
    rw [← hl]
  rw [← Complex.exp_add]
  congr 1
  simp only [l,map_div₀,map_mul,map_neg,map_sub,map_add,map_one,map_ofNat,
    Complex.conj_ofReal,Complex.conj_I,map_natCast,Int.cast_natCast,
    Int.cast_neg,Int.cast_mul]
  linear_combination (norm := (field_simp; ring1)) -2*(Real.pi:ℂ)*Complex.I*d.val/M*e

theorem missing_pairs (h : N < M) (d i : Fin M) (hi : N ≤ i.val) :
    ∃ j : Fin M, N ≤ j.val ∧ i.val+j.val=N+M-1 ∧
    midpoint N d * (idftMatrix M)ᴴ d i =
      conj (midpoint N d * (idftMatrix M)ᴴ d j) := by
  let j : Fin M := ⟨N+M-1-i.val,by omega⟩
  refine ⟨j,?_,?_,phase_pair h.le d i j 2 ?_⟩ <;> simp [j] <;> omega

def phased (h : N ≤ M) : Matrix (Fin M) (Fin N) ℂ := fun d i => midpoint N d * rect h d i

lemma paired (h : N ≤ M) (d : Fin M) (i : Fin N) :
    phased h d i = conj (phased h d i.rev) := by
  apply phase_pair h d (Fin.castLE h i) (Fin.castLE h i.rev) 1
  rw [Fin.val_castLE,Fin.val_castLE,Fin.val_rev]
  omega

lemma phased_gram (h : N < M) : (phased h.le)ᴴ * phased h.le = 1 := by
  have he := L1_2_idft_is_unitary M (by omega)
  ext i j
  have hh := congr_fun (congr_fun he.2 (Fin.castLE h.le i)) (Fin.castLE h.le j)
  simp only [Matrix.one_apply,Fin.castLE_inj] at hh
  rw [Matrix.one_apply,← hh]
  simp only [phased,rect,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
    map_mul,starRingEnd_self_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_mul_mul_comm,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    midpoint_norm,one_pow,Complex.ofReal_one,one_mul]

def α : ℂ := (1+Complex.I)/2
def pairMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => (if i=j then α else 0) + (if i=j.rev then conj α else 0)

lemma pair_unitary (N : ℕ) : IsUnitaryMatrix N (pairMatrix N) := by
  have hp : α*conj α+conj α*α = 1 := by
    rw [α,map_div₀,map_add,map_one,Complex.conj_I,map_ofNat]
    linear_combination -Complex.I_sq/2
  have hz : (conj α)*(conj α)+α*α = 0 := by
    rw [α,map_div₀,map_add,map_one,Complex.conj_I,map_ofNat]
    linear_combination Complex.I_sq/2
  have h : (pairMatrix N)ᴴ * pairMatrix N = 1 := by
    ext i j
    have hr : j.rev = i ↔ j = i.rev := by
      constructor
      · intro he; rw [← he,Fin.rev_rev]
      · intro he; rw [he,Fin.rev_rev]
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,pairMatrix,
      map_add,apply_ite (conj : ℂ → ℂ),map_zero,starRingEnd_self_apply,add_mul,ite_mul,
      zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte,Matrix.one_apply,
      Fin.rev_inj,hr,eq_comm (a := j) (b := i),mul_add,mul_ite,mul_zero]
    split_ifs <;> first
      | ring1
      | linear_combination hp
      | linear_combination hz
      | linear_combination hp + hz
  exact ⟨h,mul_eq_one_comm.mp h⟩

theorem real_basis (h : N < M) :
    IsUnitaryMatrix N (pairMatrix N) ∧
    (phased h.le * pairMatrix N)ᴴ * (phased h.le * pairMatrix N) = 1 ∧
    ∀ d i, ((phased h.le * pairMatrix N) d i).im = 0 := by
  refine ⟨pair_unitary N,?_,?_⟩
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (phased h.le)ᴴ,
      phased_gram h,one_mul,(pair_unitary N).1]
  intro d i
  have he : (phased h.le * pairMatrix N) d i =
      phased h.le d i * α + conj (phased h.le d i * α) := by
    simp only [Matrix.mul_apply,pairMatrix,mul_add,mul_ite,mul_zero,sum_add_distrib,
      sum_ite_eq',mem_univ,↓reduceIte,map_mul]
    rw [paired h.le d i.rev,Fin.rev_rev]
  rw [he,Complex.add_im,Complex.conj_im,add_neg_cancel]


end
end OFDMISAC.Paper1.Guard

#print axioms OFDMISAC.Paper1.Guard.missing_pairs
#print axioms OFDMISAC.Paper1.Guard.real_basis
