import SwapMoments
import Mathlib.Tactic.GCongr

/-! # Exact leave-out variance for Hilbert-valued sums of independent centered powers

The factors 1/N are included in the coefficient vectors C.
-/

namespace OFDMISAC.Paper2.Ranging.Exchange
open Finset hiding expect
open OFDMISAC.Paper1.Moments (expect kurtosis)
open OFDMISAC.Paper2.Ranging.Fourth
open scoped RealInnerProductSpace
noncomputable section

variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (C : Fin N → E)

def Z (I : Finset (Fin N)) (x : Word N A) : E := ∑ k ∈ I, ξ d (x k) • C k

theorem omit_coord {k : Fin N} {I : Finset (Fin N)} (hk : k ∉ I)
    (x : Word N A) (a : A) :
    Z d C I (Function.update x k a) = Z d C I x := by
  unfold Z
  refine sum_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (show i ≠ k by rintro rfl; contradiction)]

theorem split_sum {k : Fin N} {I : Finset (Fin N)} (hk : k ∈ I) (x : Word N A) :
    Z d C I x = ξ d (x k) • C k + Z d C (I.erase k) x :=
  (add_sum_erase I _ hk).symm

theorem energy (hd : Admissible d) (I : Finset (Fin N)) :
    expect d (fun x => ‖Z d C I x‖^2) = V d * ∑ i ∈ I, ‖C i‖^2 := by
  induction I using Finset.induction_on with
  | empty => simp [Z,expect]
  | @insert i I hi ih =>
    have step (x : Word N A) :
        ‖Z d C (insert i I) x‖^2 = ‖Z d C I x‖^2 + ‖C i‖^2 * (ξ d (x i))^2 +
          2 * (⟪C i, Z d C I x⟫ * ξ d (x i)) := by
      rw [split_sum d C (mem_insert_self i I),erase_insert hi,norm_add_sq_real,
        norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left]
      ring
    simp_rw [step]
    rw [plus,plus,times d 2,ih,
      fresh d i (fun _ => ‖C i‖^2) (fun a => (ξ d a)^2) (by intros; rfl),
      constant,fresh d i (fun x => ⟪C i, Z d C I x⟫) (ξ d)
        (fun x a => by rw [omit_coord d C hi]),centered d hd,sum_insert hi,V]
    ring

theorem energy_bound (hd : Admissible d) (I : Finset (Fin N)) {B : ℝ}
    (hc : ∀ k, ‖C k‖ ≤ B) :
    expect d (fun x => ‖Z d C I x‖^2) ≤ V d * (N*B^2) := by
  rw [energy d C hd]
  apply mul_le_mul_of_nonneg_left _ (V_nonneg d)
  calc
    _ ≤ ∑ _k ∈ I, B^2 := sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hc k) _
    _ = (I.card:ℝ)*B^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ N*B^2 := by
      have h : I.card ≤ N := (card_le_univ I).trans_eq (Fintype.card_fin _)
      gcongr

def h (F : E → ℝ) (i : Fin N) : ℝ := expect d (fun x => F (Z d C univ x) * ξ d (x i))

theorem center_h (hd : Admissible d) (F : E → ℝ) (i : Fin N) :
    h d C F i = expect d (fun x =>
      (F (Z d C univ x) - F (Z d C (univ.erase i) x)) * ξ d (x i)) := by
  have fresh_zero := fresh d i (fun x => F (Z d C (univ.erase i) x)) (ξ d)
    (fun x a => by rw [omit_coord d C (notMem_erase _ _)])
  rw [centered d hd,mul_zero] at fresh_zero
  simp_rw [sub_mul]
  rw [← diff,fresh_zero,sub_zero,h]

theorem swap_h (F : E → ℝ) (i j : Fin N) :
    h d C F i - h d C F j = expect d (fun x =>
      (F (Z d C univ x) - F (Z d C univ (exchange i j x))) * ξ d (x i)) := by
  unfold h
  conv_lhs => rhs; rw [invariant d i j]
  rw [diff]
  simp only [sub_mul,exchange,Equiv.coe_fn_mk,Equiv.swap_apply_right]

end
end OFDMISAC.Paper2.Ranging.Exchange

#print axioms OFDMISAC.Paper2.Ranging.Exchange.energy
#print axioms OFDMISAC.Paper2.Ranging.Exchange.energy_bound
#print axioms OFDMISAC.Paper2.Ranging.Exchange.center_h
#print axioms OFDMISAC.Paper2.Ranging.Exchange.swap_h
