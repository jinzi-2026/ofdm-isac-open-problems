import GuardEndpoints
import CenteredBound

/-! # Fourier coordinates in the zero-sum hyperplane for M = N+1 -/
namespace OFDMISAC.Paper1.Guard
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Ambiguity
noncomputable section
variable {N M : ℕ}

def basis (N : ℕ) : Matrix (Fin (N+1)) (Fin (N+1)) ℂ :=
  fun i j => conj (character i N) * (idftMatrix (N+1))ᴴ i j

def frame (N : ℕ) : Matrix (Fin (N+1)) (Fin N) ℂ :=
  fun i j => basis N i j.castSucc

lemma phase_norm (i : Fin (N+1)) : ‖character i N‖ = 1 := by
  rw [character,Complex.norm_exp]
  simp [Complex.div_re,Complex.mul_re,Complex.mul_im]

lemma phase_cancel (i : Fin (N+1)) :
    character i N * conj (character i N) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm,one_pow,Complex.ofReal_one]

lemma basis_unitary (N : ℕ) : IsUnitaryMatrix (N+1) (basis N) := by
  have e : (basis N)ᴴ * basis N = 1 := by
    have hu := L1_2_idft_is_unitary (N+1) (by omega)
    have hh : ((idftMatrix (N+1))ᴴ)ᴴ * (idftMatrix (N+1))ᴴ = 1 := by
      rw [conjTranspose_conjTranspose,hu.2]
    refine Eq.trans ?_ hh
    ext i j
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,basis,Complex.star_def,map_mul,
      starRingEnd_self_apply]
    apply sum_congr rfl
    intro k _
    rw [mul_mul_mul_comm,phase_cancel,one_mul]
  exact ⟨e,mul_eq_one_comm.mp e⟩

lemma basis_last (i : Fin (N+1)) : basis N i (Fin.last N) = scale (N+1) := by
  rw [basis,entry,Fin.val_last,mul_left_comm,mul_comm (conj _),phase_cancel,mul_one]

lemma frame_gram (N : ℕ) : (frame N)ᴴ * frame N = 1 := by
  ext i j
  have h := congrArg (fun X : Matrix (Fin (N+1)) (Fin (N+1)) ℂ =>
    X i.castSucc j.castSucc) (basis_unitary N).1
  simpa [Matrix.mul_apply,frame,Matrix.one_apply] using h

lemma frame_sum (j : Fin N) : ∑ i, frame N i j = 0 := by
  have h := congrArg (fun X : Matrix (Fin (N+1)) (Fin (N+1)) ℂ =>
    X (Fin.last N) j.castSucc) (basis_unitary N).1
  have hne : Fin.last N ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,basis_last,← mul_sum,
    Matrix.one_apply,hne,↓reduceIte] at h
  exact (mul_eq_zero.mp h).resolve_left (by simp [scale]; positivity)

theorem lift_frame (Y : Matrix (Fin (N+1)) (Fin N) ℂ)
    (hY : ∀ j, ∑ i, Y i j = 0) : frame N * ((frame N)ᴴ * Y) = Y := by
  have h : basis N * ((basis N)ᴴ * Y) = Y := by
    rw [← Matrix.mul_assoc,(basis_unitary N).2,Matrix.one_mul]
  have h0 (j : Fin N) : ((basis N)ᴴ * Y) (Fin.last N) j = 0 := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,basis_last,← mul_sum,hY,mul_zero]
  refine Eq.trans ?_ h
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_castSucc (n := N),h0,mul_zero,add_zero]
  rfl

lemma objective_frame (U : Matrix (Fin N) (Fin N) ℂ) :
    objective (Nat.le_succ N) U = ∑ j, ∑ i, ‖(frame N * U) i j‖^4 := by
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  have e : (frame N * U) i j = conj (character i N) * (rect (Nat.le_succ N) * U) i j := by
    simp only [Matrix.mul_apply,frame,basis,rect,mul_sum,mul_assoc]
    rfl
  rw [e,norm_mul,Complex.norm_conj,phase_norm,one_mul]

theorem guard_one_bound (hN : 2 ≤ N) (U : Matrix (Fin N) (Fin N) ℂ)
    (hu : IsUnitaryMatrix N U) :
    objective (Nat.le_succ N) U ≤ ((N : ℝ)^2-N+1) / (N+1) := by
  have hv : (frame N * U)ᴴ * (frame N * U) = 1 := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (frame N)ᴴ,frame_gram,
      one_mul,hu.1]
  have hc (j : Fin N) : ∑ i, (frame N * U) i j = 0 := by
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp [← sum_mul,frame_sum]
  have hp (j : Fin N) : ∑ i, ‖(frame N * U) i j‖^2 = 1 := by
    have he := congrArg (fun X : Matrix (Fin N) (Fin N) ℂ => (X j j).re) hv
    simp only [Matrix.mul_apply (M := (frame N * U)ᴴ),Complex.re_sum,Matrix.conjTranspose_apply,
      Complex.star_def,mul_comm (conj _),Complex.mul_conj,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq,Matrix.one_apply_eq, Complex.one_re] at he
    exact he
  rw [objective_frame]
  refine (sum_le_sum (s := univ) (fun j _ =>
    centered_bound hN (fun i => (frame N * U) i j) (hc j) (hp j))).trans_eq ?_
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp


end
end OFDMISAC.Paper1.Guard


#print axioms OFDMISAC.Paper1.Guard.guard_one_bound
