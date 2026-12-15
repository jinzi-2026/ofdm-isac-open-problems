import SwapSum
import SwapGradient
import Mathlib.Tactic.FieldSimp

/-! # The explicit magnitude bound in the swap lemma (Paper 2, F6 L4)

All constants are uniform in the word. We use the quadratic bound on
the gradient and assume the relevant points belong to its convex domain.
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

variable {s : Set E} {F : E → ℝ} {K B M : ℝ}

theorem one_step (g : Gradient F s K) {v z : E} (t : ℝ) (hv : ‖v‖ ≤ B)
    (hz : z ∈ s) (hy : t • v + z ∈ s) :
    |(F (t • v + z) - F z)*t| ≤ 2*K*B*(‖z‖^2*t^2 + B^2*t^4) := by
  have hb := (norm_nonneg _).trans hv
  have hk := g.nonneg
  have e : ‖t • v + z‖^2 ≤ 2*(‖z‖^2+B^2*t^2) :=
    (two_sq _ _).trans (by linarith [term_sq hv t])
  have h1 := g.segment hy hz e (by nlinarith [mul_nonneg (sq_nonneg B) (sq_nonneg t)])
  rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs] at h1
  rw [abs_mul]
  calc
    _ ≤ K*(2*(‖z‖^2+B^2*t^2))*(|t| * B) * |t| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact h1.trans (by gcongr)
    _ = _ := by
      rw [show |t| * B = B * |t| from mul_comm _ _, ← mul_assoc _ B |t|, mul_assoc _ |t| |t|,
        ← sq, sq_abs]
      ring

theorem magnitude_raw (hd : Admissible d) (g : Gradient F s K) (i : Fin N)
    (hc : ∀ k, ‖C k‖ ≤ B)
    (ha : ∀ x, Z d C univ x ∈ s) (ho : ∀ x, Z d C (univ.erase i) x ∈ s) :
    |h d C F i| ≤ 2*K*B*(V d * (N*B^2) * V d + B^2*fourth d) := by
  let I := univ.erase i
  have hb := (norm_nonneg _).trans (hc i)
  have hk := g.nonneg
  rw [center_h d C hd]
  apply (abs_expect d _).trans
  calc
    _ ≤ expect d (fun x => 2*K*B*(‖Z d C I x‖^2 * (ξ d (x i))^2 + B^2*(ξ d (x i))^4)) := by
      apply monotone
      intro x
      have ha' := ha x
      rw [split_sum d C (mem_univ i)] at ha' ⊢
      exact one_step g _ (hc i) (ho x) ha'
    _ ≤ _ := by
      rw [times,plus,fresh d i (fun x => ‖Z d C I x‖^2) (fun a => (ξ d a)^2)
        (fun x a => by rw [omit_coord d C (show i ∉ I from notMem_erase _ _)]),
        fresh d i (fun _ => B^2) (fun a => (ξ d a)^4) (by intros; rfl),constant]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add_left (mul_le_mul_of_nonneg_right (energy_bound d C hd I hc) (V_nonneg d)) _

theorem magnitude (hd : Admissible d) (g : Gradient F s K) (i : Fin N)
    (hc : ∀ k, ‖C k‖ ≤ M/N)
    (ha : ∀ x, Z d C univ x ∈ s) (ho : ∀ x, Z d C (univ.erase i) x ∈ s) :
    |h d C F i| ≤ 2*K*M^3*((kurtosis d-1)^2 + fourth d)/(N:ℝ)^2 := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from Nat.succ_le_of_lt (Nat.zero_le i.val |>.trans_lt i.isLt))
  have hn' : 0 < (N:ℝ) := by linarith
  have hb := (norm_nonneg _).trans (hc i)
  have hk := g.nonneg
  have hf : 0 ≤ fourth d := sum_nonneg fun a _ => mul_nonneg (d.nonneg _) (by positivity)
  rw [← variance d hd]
  apply (magnitude_raw d C hd g i hc ha ho).trans
  calc
    _ ≤ 2*K*(M/N)*(V d * (N*(M/N)^2) * V d + (M/N)^2*((N:ℝ)*fourth d)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      gcongr
      exact le_mul_of_one_le_left hf hn
    _ = _ := by field_simp

end
end OFDMISAC.Paper2.Ranging.Exchange

#print axioms OFDMISAC.Paper2.Ranging.Exchange.one_step
#print axioms OFDMISAC.Paper2.Ranging.Exchange.magnitude_raw
#print axioms OFDMISAC.Paper2.Ranging.Exchange.magnitude
