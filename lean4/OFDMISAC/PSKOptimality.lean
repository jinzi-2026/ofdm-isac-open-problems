import PSKRigidity

/-! # Periodic optimality and uniqueness for unit-modulus symbols -/
namespace OFDMISAC.Paper3.ConstantModulus
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1 (IsUnitaryMatrix)
open OFDMISAC.Paper2.Ranging (Law wordMass word_sum_one word_nonneg)
open OFDMISAC.Paper3.Hoeffding (W variance)
open OFDMISAC.Paper3.Two (gamma)
noncomputable section
variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

open OFDMISAC.Paper3.Hoeffding (psk)
open OFDMISAC.Paper3.Two (vanish unit_radius)

lemma zero_of_constant (f : (Fin N → A) → ℝ) (c : ℝ)
    (h : ∀ x, f x = c) : variance d f = 0 := by
  simp only [variance,OFDMISAC.Paper1.Moments.expect,h,← sum_mul,word_sum_one,one_mul,
    sub_self,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,sum_const_zero]

lemma perm_constant (hd : UnitLaw d) (V : Matrix (Fin N) (Fin N) ℂ)
    (hp : IsPhasePermutation N V) (x : Fin N → A) : W d V x = N := by
  obtain ⟨σ,hσ⟩ := hp
  have he (j : Fin N) : ∑ k, V (σ j) k*d.sym (x k) = V (σ j) j*d.sym (x j) := by
    refine sum_eq_single_of_mem j (mem_univ _) fun k _ hne => ?_
    rw [(hσ k).2 (σ j) (σ.injective.ne hne.symm),zero_mul]
  have hh : (N : ℝ) = ∑ _ : Fin N, (1:ℝ) := by simp
  rw [W,hh]
  symm
  refine Fintype.sum_equiv σ _ _ ?_
  intro j
  rw [he,norm_mul,(hσ j).1,hd (x j),one_mul,one_pow]

theorem unit_minimum (hd : UnitLaw d) (V : Matrix (Fin N) (Fin N) ℂ) :
    variance d (W d (1 : Matrix (Fin N) (Fin N) ℂ)) = 0 ∧ 0 ≤ variance d (W d V) := by
  have hi : IsPhasePermutation N 1 := by
    refine ⟨Equiv.refl _,fun j => ?_⟩
    simp [Matrix.one_apply]
  exact ⟨zero_of_constant d _ _ (perm_constant d hd _ hi),
    sum_nonneg fun x _ => mul_nonneg (word_nonneg d x) (sq_nonneg _)⟩

theorem rigidity (hd : Symmetry d) (V : Matrix (Fin N) (Fin N) ℂ)
    (hv : IsUnitaryMatrix N V) : variance d (W d V) = 0 ↔ IsPhasePermutation N V :=
  ⟨necessity d hd V hv,fun hp => zero_of_constant d _ _ (perm_constant d hd.unit V hp)⟩

lemma psk_unit {M : ℕ} (hm : 0 < M) : UnitLaw (psk M hm) := by
  intro a
  have h := unit_radius hm a
  unfold Two.radius at h
  nlinarith [norm_nonneg ((psk M hm).sym a)]

theorem psk_rigidity {M : ℕ} (hm : 5 ≤ M) (V : Matrix (Fin N) (Fin N) ℂ)
    (hv : IsUnitaryMatrix N V) :
    variance (psk M (by omega)) (W (psk M (by omega)) V) = 0 ↔ IsPhasePermutation N V := by
  have h : Symmetry (psk M (by omega)) := by
    refine ⟨psk_unit _,fun k h1 h2 => vanish _ _ h1 (by omega),?_⟩
    rw [gamma,vanish _ _ (by decide) (by omega),norm_zero]
    norm_num
  exact rigidity _ h V hv

end
end OFDMISAC.Paper3.ConstantModulus
#print axioms OFDMISAC.Paper3.ConstantModulus.unit_minimum
#print axioms OFDMISAC.Paper3.ConstantModulus.rigidity
#print axioms OFDMISAC.Paper3.ConstantModulus.psk_rigidity
