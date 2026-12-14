import WindowedAmbiguity

/-! # Periodic correlation of a burst padded to an arbitrary length

The signed lags are folded modulo the actual burst length M. Two
different signed lags can contribute to the same bin. No assumption
that M is at least 2N-1 is made in the Parseval identity.
-/
namespace OFDMISAC.Paper1.Guard
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Ambiguity
noncomputable section
variable {N M : ℕ}

def bin (hm : 0 < M) (k : ℤ) : Fin M :=
  ⟨(k % (M : ℤ)).toNat, by have := Int.emod_lt_of_pos k (by omega : 0 < (M : ℤ)); omega⟩

lemma bin_val (hm : 0 < M) (k : ℤ) :
    ((bin hm k).val : ℤ) = k % (M : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

lemma bin_eq (hm : 0 < M) (k t : ℤ) :
    bin hm k = bin hm t ↔ (M : ℤ) ∣ t-k := by
  rw [← Int.modEq_iff_dvd]
  change _ ↔ k % (M : ℤ) = t % (M : ℤ)
  rw [← bin_val hm,← bin_val hm,Int.ofNat_inj,Fin.ext_iff]

lemma character_period (d : Fin M) (k z : ℤ) :
    character d (k + M*z) = character d k := by
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt d.isLt))
  unfold character
  have e : -2 * (Real.pi : ℂ) * Complex.I * d.val * ((k + M*z : ℤ) : ℂ) / M =
      -2 * (Real.pi : ℂ) * Complex.I * d.val * k / M +
        (((-(d.val : ℤ)*z : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
    push_cast
    field_simp
    ring
  rw [e,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

lemma character_bin (hm : 0 < M) (d : Fin M) (k : ℤ) :
    character d (bin hm k).val = character d k := by
  rw [bin_val,← character_period d (k % (M : ℤ)) (k / M),Int.emod_add_mul_ediv]

def cyclic (hm : 0 < M) (u : Fin N → ℂ) (l : Fin M) :=
  ∑ k ∈ delays N, if bin hm k = l then correlation u k else 0

def rect (h : N ≤ M) : Matrix (Fin M) (Fin N) ℂ :=
  fun d i => (idftMatrix M)ᴴ d (Fin.castLE h i)

def objective (h : N ≤ M) (U : Matrix (Fin N) (Fin N) ℂ) :=
  ∑ j, ∑ d, ‖(rect h * U) d j‖^4

def scale (M : ℕ) : ℂ := ((1 / Real.sqrt M : ℝ) : ℂ)
def raw (d : Fin M) (u : Fin N → ℂ) := ∑ i, character d i.val * u i

lemma scale_sq (hm : 0 < M) : ‖scale M‖^2 = 1/(M : ℝ) := by
  rw [scale, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,one_pow,
    Real.sq_sqrt (by positivity)]

lemma entry (d i : Fin M) :
    (idftMatrix M)ᴴ d i = scale M * character d i.val := by
  rw [Matrix.conjTranspose_apply,Complex.star_def]
  unfold idftMatrix scale character
  rw [map_mul,Complex.conj_ofReal,← Complex.exp_conj]
  congr 2
  simp only [map_div₀,map_mul,map_natCast,Complex.conj_ofReal,Complex.conj_I,
    map_ofNat,Int.cast_natCast]
  ring

lemma spectrum (hm : 0 < M) (u : Fin N → ℂ) (d : Fin M) :
    ((idftMatrix M)ᴴ *ᵥ cyclic hm u) d = scale M * (raw d u * conj (raw d u)) := by
  simp only [mulVec,dotProduct,entry,mul_assoc,← mul_sum]
  congr 1
  unfold cyclic
  simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ,↓reduceIte,character_bin,correlation,mul_sum]
  rw [sum_comm]
  unfold raw
  rw [map_sum,sum_mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_ite,mul_zero,sum_ite_eq,in_delays,↓reduceIte,map_mul]
  rw [← character_sub]
  ring

lemma energy {n : ℕ} (x : Fin n → ℂ) :
    (star x ⬝ᵥ x).re = ∑ k, ‖x k‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply,Complex.star_def,
    mul_comm (conj _),Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

lemma isometry (U : Matrix (Fin N) (Fin N) ℂ) (hu : IsUnitaryMatrix N U) (x : Fin N → ℂ) :
    ∑ k, ‖(U *ᵥ x) k‖^2 = ∑ k, ‖x k‖^2 := by
  rw [← energy,← energy,Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    hu.1,Matrix.one_mulVec]

theorem cyclic_parseval (hm : 0 < M) (h : N ≤ M) (u : Fin N → ℂ) :
    ∑ l, ‖cyclic hm u l‖^2 = (M : ℝ) * ∑ d, ‖(rect h *ᵥ u) d‖^4 := by
  have hv : IsUnitaryMatrix M (idftMatrix M)ᴴ := by
    have e := L1_2_idft_is_unitary M hm
    rw [IsUnitaryMatrix,conjTranspose_conjTranspose]
    exact ⟨e.2,e.1⟩
  rw [← isometry _ hv (cyclic hm u),mul_sum]
  refine sum_congr rfl fun d _ => ?_
  have ht : (rect h *ᵥ u) d = scale M * raw d u := by
    simp only [rect,mulVec,dotProduct,entry,Fin.val_castLE,raw,mul_sum,mul_assoc]
  rw [spectrum,ht,norm_mul,norm_mul,Complex.norm_conj,norm_mul,
    show (4 : ℕ) = 2*2 by decide,pow_mul]
  simp only [mul_pow,scale_sq hm]
  have hp : (M : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

def total (hm : 0 < M) (U : Matrix (Fin N) (Fin N) ℂ) :=
  ∑ j, ∑ l, ‖cyclic hm (fun i => U i j) l‖^2

theorem total_eq (hm : 0 < M) (h : N ≤ M) (U : Matrix (Fin N) (Fin N) ℂ) :
    total hm U = (M : ℝ) * objective h U := by
  unfold total objective
  simp_rw [cyclic_parseval hm h]
  rw [mul_sum]
  rfl

end
end OFDMISAC.Paper1.Guard

#print axioms OFDMISAC.Paper1.Guard.cyclic_parseval
#print axioms OFDMISAC.Paper1.Guard.total_eq
