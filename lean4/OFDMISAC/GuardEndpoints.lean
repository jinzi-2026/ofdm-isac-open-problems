import GuardFold

/-! # All long guards, the unpadded maximum and the IDFT value -/
namespace OFDMISAC.Paper1.Guard
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Ambiguity
noncomputable section
variable {N M : ℕ}

open OFDMISAC.Paper1.Fourier (fourth Orbit sharp_bound_and_orbit)

lemma twice (hn : 0 < N) (U : Matrix (Fin N) (Fin N) ℂ) :
    total (by omega : 0 < 2*N) U = 2 * (N : ℝ) * fourth N U := by
  rw [total_eq _ (by omega : N ≤ 2*N),Nat.cast_mul,Nat.cast_ofNat]
  rfl

theorem long_guard (hN : 2 ≤ N) (h : N ≤ M) (hl : 2*N-1 ≤ M)
    (U : Matrix (Fin N) (Fin N) ℂ) :
    (M : ℝ) * objective h U = 2 * (N : ℝ) * fourth N U := by
  have hm : 0 < M := by omega
  rw [← total_eq hm h,← twice (by omega : 0 < N)]
  apply Complex.ofReal_injective
  rw [no_alias hm hl,no_alias _ (by omega : 2*N-1 ≤ 2*N)]

theorem idft_value (hN : 2 ≤ N) (h : N < M) :
    objective h.le (idftMatrix N) = (2*(N : ℝ)^2+1)/(3*M) := by
  have hn : 0 < N := by omega
  have hm := lt_trans hn h
  have e : total hm (idftMatrix N) = total (by omega : 0 < 2*N) (idftMatrix N) := by
    apply Complex.ofReal_injective
    rw [idft_total hn h,no_alias _ (by omega : 2*N-1 ≤ 2*N)]
  rw [total_eq hm h.le,twice hn,(Fourier.truncated_dft_maximum hN).2.1] at e
  have p : (0 : ℝ) < N := by exact_mod_cast hn
  have q : (0 : ℝ) < M := by exact_mod_cast hm
  field_simp at e ⊢
  linarith

theorem long_maximum (hN : 2 ≤ N) (h : N ≤ M) (hl : 2*N-1 ≤ M)
    (U : Matrix (Fin N) (Fin N) ℂ) (hu : IsUnitaryMatrix N U) :
    objective h U ≤ (2*(N : ℝ)^2+1)/(3*M) ∧
    (objective h U = (2*(N : ℝ)^2+1)/(3*M) ↔ Orbit U) := by
  have he := long_guard hN h hl U
  have p : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have q : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  obtain ⟨hle,heq⟩ := sharp_bound_and_orbit hN U hu
  rw [← heq]
  field_simp at hle ⊢
  constructor
  · linarith
  · constructor <;> intro e <;> linarith

theorem no_guard (hN : 0 < N) :
    objective le_rfl (idftMatrix N) = (N : ℝ) ∧
    ∀ U, IsUnitaryMatrix N U → objective le_rfl U ≤ (N : ℝ) := by
  have hi := L1_2_idft_is_unitary N hN
  have hr : rect (le_refl N) = (idftMatrix N)ᴴ := rfl
  constructor
  · rw [objective,hr,hi.1]
    simp [Matrix.one_apply,apply_ite (fun z : ℂ => ‖z‖),ite_pow]
  intro U hu
  let V := (idftMatrix N)ᴴ * U
  have hv : IsUnitaryMatrix N V := by
    have he : Vᴴ * V = 1 := by
      unfold V
      rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
        ← Matrix.mul_assoc (idftMatrix N),hi.2,one_mul,hu.1]
    exact ⟨he,mul_eq_one_comm.mp he⟩
  have hb (j : Fin N) : ∑ i, ‖V i j‖^4 ≤ 1 := by
    have he := congrArg (fun X : Matrix (Fin N) (Fin N) ℂ => (X j j).re) hv.1
    simp only [Matrix.mul_apply,Complex.re_sum,Matrix.conjTranspose_apply,Complex.star_def,
      mul_comm (conj _),Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,
      Matrix.one_apply_eq, Complex.one_re] at he
    have h := sum_sq_le_sq_sum_of_nonneg
      (s := univ) (f := fun i => ‖V i j‖^2) (fun i _ => sq_nonneg _)
    rw [he,one_pow] at h
    simpa only [← pow_mul] using h
  rw [objective,hr]
  exact (sum_le_sum (fun j _ => hb j)).trans_eq (by simp)

end
end OFDMISAC.Paper1.Guard

#print axioms OFDMISAC.Paper1.Guard.idft_value
#print axioms OFDMISAC.Paper1.Guard.long_maximum
#print axioms OFDMISAC.Paper1.Guard.no_guard
