import GuardFold
import ExpectedEISL

/-! # General guard EISL from the finite product law -/
namespace OFDMISAC.Paper1.Guard
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Ambiguity
noncomputable section
variable {N M : ℕ}

open OFDMISAC.Paper2.Ranging (Law wordMass)
open OFDMISAC.Paper1.Moments (Standard kurtosis fourth_moment energy_square)
variable {A : Type} [Fintype A] (d : Law A)

lemma zero_bin (hm : 0 < M) (h : N ≤ M) (hn : 0 < N) (u : Fin N → ℂ) :
    cyclic hm u (bin hm 0) = ((∑ i, ‖u i‖^2 : ℝ) : ℂ) := by
  have h0 : (0 : ℤ) ∈ delays N := by rw [delays,mem_Ioo]; omega
  rw [cyclic,sum_eq_single_of_mem 0 h0]
  · simp [zero_correlation]
  · intro k hk hne
    rw [delays,mem_Ioo] at hk
    have he : bin hm k ≠ bin hm 0 := by
      intro eq
      have := small_multiple ((bin_eq hm k 0).mp eq) (by omega) (by omega)
      omega
    simp [he]

lemma row_power (hm : 0 < M) (h : N ≤ M) (U : Matrix (Fin N) (Fin N) ℂ)
    (hu : IsUnitaryMatrix N U) (k : Fin M) :
    ∑ j, ‖(rect h * U) k j‖^2 = (N : ℝ) / M := by
  let r := fun i => rect h k i
  have e : ∑ j, ‖(rect h * U) k j‖^2 = ∑ i, ‖r i‖^2 := by
    have hv : IsUnitaryMatrix N Uᴴ := by
      rw [IsUnitaryMatrix,conjTranspose_conjTranspose]
      exact ⟨hu.2,hu.1⟩
    have ht := isometry _ hv (star r)
    rw [← Matrix.star_vecMul] at ht
    simp only [Pi.star_apply,norm_star] at ht
    exact ht
  have he (i : Fin N) : ‖r i‖^2 = 1 / (M : ℝ) := by
    have ht : ‖character k i.val‖ = 1 := by
      rw [character,Complex.norm_exp]
      simp [Complex.div_re,Complex.mul_re,Complex.mul_im]
    simp only [r,rect,entry,Fin.val_castLE,norm_mul,ht,mul_one,scale_sq hm]
  rw [e]
  simp [he,div_eq_mul_inv]

def sidelobes (hm : 0 < M) (u : Fin N → ℂ) :=
  ∑ k ∈ univ.erase (bin hm 0), ‖cyclic hm u k‖^2

def expected (hm : 0 < M) (U : Matrix (Fin N) (Fin N) ℂ) :=
  Moments.expect d (fun x : Fin N → A => sidelobes hm (U *ᵥ fun i => d.sym (x i)))

theorem general_eisl (hd : Standard d) (hn : 0 < N) (h : N ≤ M)
    (U : Matrix (Fin N) (Fin N) ℂ) (hu : IsUnitaryMatrix N U) :
    expected d (lt_of_lt_of_le hn h) U =
      (N : ℝ)^2 - N * (kurtosis d - 1) + M * (kurtosis d - 2) * objective h U := by
  have hm := lt_of_lt_of_le hn h
  have hm' : (M : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hx (x : Fin N → A) :
      sidelobes hm (U *ᵥ fun i => d.sym (x i)) =
      (M : ℝ) * (∑ k, ‖∑ j, (rect h * U) k j * d.sym (x j)‖^4) -
        (∑ i, ‖d.sym (x i)‖ ^ 2)^2 := by
    rw [sidelobes,sum_erase_eq_sub (mem_univ _),cyclic_parseval hm h,zero_bin hm h hn,
      isometry U hu,Complex.norm_real,Real.norm_eq_abs,sq_abs,Matrix.mulVec_mulVec]
    rfl
  have hs : Moments.expect d (fun x : Fin N → A =>
      ∑ k, ‖∑ j, (rect h * U) k j * d.sym (x j)‖^4) =
      (M : ℝ) * (2 * ((N : ℝ) / M)^2) + (kurtosis d - 2) * objective h U := by
    have e (k : Fin M) : Moments.expect d (fun x : Fin N → A =>
        ‖∑ j, (rect h * U) k j * d.sym (x j)‖^4) =
        2*((N : ℝ) / M)^2 + (kurtosis d - 2) * ∑ j, ‖(rect h * U) k j‖^4 := by
      rw [fourth_moment d hd (fun j => (rect h * U) k j),row_power hm h U hu]
    have he := sum_congr (s₁ := (univ : Finset (Fin M))) rfl fun k _ => e k
    unfold Moments.expect at he ⊢
    simp only [mul_sum]
    rw [sum_comm,he,sum_add_distrib,← mul_sum (a := kurtosis d - 2),sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,sum_comm]
    rfl
  have hz := energy_square d hd N
  unfold expected
  simp_rw [hx]
  unfold Moments.expect at hs hz ⊢
  simp only [mul_sub,sum_sub_distrib,mul_left_comm (wordMass d _) (M : ℝ),← mul_sum (a := (M : ℝ))]
  rw [hs,hz]
  field_simp
  ring

end
end OFDMISAC.Paper1.Guard

#print axioms OFDMISAC.Paper1.Guard.general_eisl
