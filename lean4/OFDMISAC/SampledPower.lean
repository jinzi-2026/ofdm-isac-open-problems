import QuadraticFourth
import MatrixCoupling

/-! # Normalized power fluctuations as centered quadratic forms

Q is the adjoint of the modulated Fourier transform. For Q = I the
power vector is the original symbol power vector.
-/
namespace OFDMISAC.Paper2.Ranging.Fourth
open Finset hiding expect
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Moments (expect)
noncomputable section

variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

open OFDMISAC.Paper1 (IsUnitaryMatrix)
open OFDMISAC.Paper1.Ambiguity (quad frob rotate frob_rotation trace_rotation)
open OFDMISAC.Paper2.Coupling
open Matrix
variable {R : ℝ} (Q : Matrix (Fin N) (Fin N) ℂ)

def fluct (c : ℕ → ℝ) (x : Word N A) :=
  (∑ i : Fin N, (‖(Qᴴ *ᵥ (fun j => d.sym (x j))) i‖^2 - 1) * c i.val) / (N:ℝ)

lemma adj (hq : IsUnitaryMatrix N Q) : IsUnitaryMatrix N Qᴴ := by
  unfold IsUnitaryMatrix
  rw [conjTranspose_conjTranspose]
  exact ⟨hq.2,hq.1⟩

lemma herm (c : ℕ → ℝ) : (conjugated Q c)ᴴ = conjugated Q c := by
  have e : star (fun i : Fin N => (c i.val : ℂ)) = fun i => (c i.val : ℂ) := by
    funext i
    simp
  simp [conjugated,diagonalSample,Matrix.mul_assoc,e]

lemma sample_frob (hq : IsUnitaryMatrix N Q) (c : ℕ → ℝ) :
    frob (conjugated Q c) = ∑ i : Fin N, c i.val ^ 2 := by
  have h := frob_rotation Qᴴ (diagonalSample N c) (adj Q hq)
  rw [conjTranspose_conjTranspose] at h
  rw [conjugated,h]
  unfold frob
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · simp [diagonalSample,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  · intro j _ hij
    simp [diagonalSample,diagonal_apply_ne _ hij.symm]
  · simp

private lemma diag_form (c : ℕ → ℝ) (u : Fin N → ℂ) :
    (quad (diagonalSample N c) u).re = ∑ i, ‖u i‖^2 * c i.val := by
  rw [quad,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · rw [diagonalSample,diagonal_apply_eq,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul,Complex.ofReal_re,mul_comm]
  · intro j _ hij
    simp [diagonalSample,diagonal_apply_ne _ hij]
  · simp

theorem fluct_eq (hq : IsUnitaryMatrix N Q) (h0 : ∑ a, (d.p a : ℂ) * d.sym a = 0)
    (h2 : ∑ a, d.p a * ‖d.sym a‖^2 = 1) (hr : ∀ a, ‖d.sym a‖ ≤ R)
    (c : ℕ → ℝ) (x : Word N A) :
    fluct d Q c x = centered d (conjugated Q c) x / N := by
  have h := trace_rotation Qᴴ (diagonalSample N c) (adj Q hq)
  rw [conjTranspose_conjTranspose] at h
  have e : (∑ i, (conjugated Q c i i).re) = ∑ i : Fin N, c i.val := by
    have t := congrArg Complex.re h
    simpa [trace,diagonalSample,conjugated,Complex.re_sum] using t
  rw [centered,trace_mean d _ (herm Q c) h0 h2 hr,e,value,form]
  have t := rotate Qᴴ (diagonalSample N c) (fun i => d.sym (x i))
  rw [conjTranspose_conjTranspose] at t
  simp only [conjugated,← t,diag_form,fluct,sub_mul,one_mul,sum_sub_distrib]

lemma centered_sub (M T : Matrix (Fin N) (Fin N) ℂ) (x : Word N A) :
    centered d (M-T) x = centered d M x - centered d T x := by
  have e (y : Word N A) : value d (M-T) y = value d M y - value d T y := by
    simp only [value,form,quad,Matrix.sub_apply,sub_mul,sum_sub_distrib,Complex.sub_re]
  simp only [centered,expect,e,mul_sub,sum_sub_distrib]
  ring

theorem diff_eq (hq : IsUnitaryMatrix N Q) (h0 : ∑ a, (d.p a : ℂ) * d.sym a = 0)
    (h2 : ∑ a, d.p a * ‖d.sym a‖^2 = 1) (hr : ∀ a, ‖d.sym a‖ ≤ R)
    (c : ℕ → ℝ) (x : Word N A) :
    fluct d Q c x - fluct d 1 c x =
      centered d (conjugated Q c - diagonalSample N c) x / N := by
  have h : IsUnitaryMatrix N 1 := by simp [IsUnitaryMatrix]
  rw [fluct_eq d Q hq h0 h2 hr,fluct_eq d _ h h0 h2 hr,centered_sub,sub_div]
  simp [conjugated]

end
end OFDMISAC.Paper2.Ranging.Fourth

#print axioms OFDMISAC.Paper2.Ranging.Fourth.fluct_eq
#print axioms OFDMISAC.Paper2.Ranging.Fourth.diff_eq
