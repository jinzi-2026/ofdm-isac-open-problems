import GuardFrequencies

/-! # A unitary modulator realizing the (4,6) family for the original DFT objective -/

namespace OFDMISAC.Paper1.GuardQuartic
open Matrix Finset
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Ambiguity
open OFDMISAC.Paper1.Guard
noncomputable section

def full : Matrix (Fin 6) (Fin 6) ℂ := fun d k => D d k

theorem full_unitary : IsUnitaryMatrix 6 full := by
  have he := L1_2_idft_is_unitary 6 (by decide)
  have h : fullᴴ * full = 1 := by
    ext i j
    have hh := congr_fun (congr_fun he.2 i) j
    rw [← hh]
    simp only [full,D,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
      map_mul,starRingEnd_self_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_mul_mul_comm,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,
      midpoint_norm,one_pow,Complex.ofReal_one,one_mul]
  exact ⟨h,mul_eq_one_comm.mp h⟩

def U (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (phased (by decide : 4 ≤ 6))ᴴ * complexFrame θ

theorem synthesis (θ : ℝ) :
    phased (by decide : 4 ≤ 6) * U θ = complexFrame θ := by
  let B := fullᴴ * complexFrame θ
  have h (j : Fin 4) : B 4 j = 0 ∧ B 5 j = 0 := by
    simpa only [B,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,full]
      using frame_missing θ j
  have e : full * B = complexFrame θ := by
    rw [show B = fullᴴ * complexFrame θ from rfl,← Matrix.mul_assoc,
      full_unitary.2,Matrix.one_mul]
  have u (i j : Fin 4) : U θ i j = B (Fin.castLE (by decide : 4 ≤ 6) i) j := by
    simp only [B,U,Matrix.mul_apply,Matrix.conjTranspose_apply,phased,rect,full,D]
  ext i j
  calc
    _ = (full * B) i j := by
      rw [Matrix.mul_apply,Matrix.mul_apply]
      simp only [u,show ∀ k, phased (by decide : 4 ≤ 6) i k =
        full i (Fin.castLE (by decide : 4 ≤ 6) k) from fun _ => rfl]
      conv_rhs => rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
      change _ = (∑ k : Fin 4, full i (Fin.castLE (by decide) k) *
        B (Fin.castLE (by decide) k) j) + full i 4 * B 4 j + full i 5 * B 5 j
      rw [(h j).1,(h j).2,mul_zero,mul_zero,add_zero,add_zero]
    _ = _ := by rw [e]

theorem unitary (θ : ℝ) : IsUnitaryMatrix 4 (U θ) := by
  have h := frame_gram θ
  rw [← synthesis,conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (phased _)ᴴ,phased_gram (by decide : 4 < 6),one_mul] at h
  exact ⟨h,mul_eq_one_comm.mp h⟩

theorem original_value (θ : ℝ) :
    objective (by decide : 4 ≤ 6) (U θ) = J θ := by
  rw [← (realization θ).2.2,value,sum_comm,objective]
  refine sum_congr rfl fun j _ => sum_congr rfl fun d _ => ?_
  have h := congr_fun (congr_fun (synthesis θ) d) j
  simp only [Matrix.mul_apply,phased,mul_assoc,← mul_sum,complexFrame] at h
  have he := congrArg norm h
  rw [norm_mul,midpoint_norm,one_mul,Complex.norm_real,Real.norm_eq_abs] at he
  rw [Matrix.mul_apply,he,Even.pow_abs (by decide : Even 4)]

/-- Attainment and maximality within this family of unitary modulators. -/
theorem optimum :
    ∃ θ : ℝ, IsUnitaryMatrix 4 (U θ) ∧
      (∀ φ : ℝ, objective (by decide : 4 ≤ 6) (U φ) ≤ objective (by decide : 4 ≤ 6) (U θ)) ∧
      poly (objective (by decide : 4 ≤ 6) (U θ)) = 0 ∧
      ∀ z : ℝ, poly z = 0 → z ≤ objective (by decide : 4 ≤ 6) (U θ) := by
  obtain ⟨θ,ho,hp,hl,_⟩ := maximum
  refine ⟨θ,unitary θ,?_⟩
  simp only [original_value]
  exact ⟨ho,hp,hl⟩

end
end OFDMISAC.Paper1.GuardQuartic

#print axioms OFDMISAC.Paper1.GuardQuartic.synthesis
#print axioms OFDMISAC.Paper1.GuardQuartic.unitary
#print axioms OFDMISAC.Paper1.GuardQuartic.original_value
#print axioms OFDMISAC.Paper1.GuardQuartic.optimum
