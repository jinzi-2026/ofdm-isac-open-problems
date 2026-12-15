import TailRows
import CyclicGuard

/-! Paper 2, F7. Exponential moments and two-sided concentration of a
sampled real coefficient sequence for every unitary matrix. -/
namespace OFDMISAC.Paper2.Ranging.Tail
open Finset hiding expect
open OFDMISAC.Paper1.Moments (expect)
open OFDMISAC.Paper2.Ranging.Fourth
open scoped ComplexConjugate
noncomputable section
variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)
open Matrix Real
open OFDMISAC.Paper1 (IsUnitaryMatrix)
open OFDMISAC.Paper2.Coupling (conjugated diagonalSample)
variable (M : Matrix (Fin N) (Fin N) ℂ)

open OFDMISAC.Paper1.Guard (isometry)
open OFDMISAC.Paper1.Ambiguity (frob)
variable {R B : ℝ} (Q : Matrix (Fin N) (Fin N) ℂ)

lemma radius_one (h2 : ∑ a, d.p a * ‖d.sym a‖^2 = 1)
    (hr : ∀ a, ‖d.sym a‖ ≤ R) : 1 ≤ R := by
  have h : 1 ≤ R^2 := by
    calc
      1 = ∑ a, d.p a * ‖d.sym a‖^2 := h2.symm
      _ ≤ ∑ a, d.p a * R^2 := by
        refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (d.nonneg a)
        gcongr
        exact hr a
      _ = R^2 := by rw [← sum_mul,d.sum_one,one_mul]
  have ha : Nonempty A := by
    by_contra! e
    have hp := d.sum_one
    simp at hp
  obtain ⟨a⟩ := ha
  nlinarith [hr a,norm_nonneg (d.sym a)]

lemma operator_bound (hq : IsUnitaryMatrix N Q) (c : ℕ → ℝ)
    (hc : ∀ i < N, |c i| ≤ B) (u : Fin N → ℂ) :
    ∑ i, ‖(conjugated Q c *ᵥ u) i‖^2 ≤ B^2 * ∑ i, ‖u i‖^2 := by
  rw [conjugated,← mulVec_mulVec,← mulVec_mulVec,isometry Q hq]
  conv_rhs => rw [← isometry Qᴴ (adj Q hq) u,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have e (z : Fin N → ℂ) : (diagonalSample N c *ᵥ z) i = c i.val * z i := by
    simp [diagonalSample,mulVec,dotProduct,diagonal_apply]
  rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  gcongr
  exact hc _ i.isLt

lemma interchange (f : Word N A → Word N Bool → ℝ) :
    expect d (fun x => expect coin (f x)) = expect coin (fun w => expect d (fun x => f x w)) := by
  simp only [expect,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem moment (hN : 0 < N) (hq : IsUnitaryMatrix N Q)
    (h0 : ∑ a, (d.p a : ℂ) * d.sym a = 0) (h2 : ∑ a, d.p a * ‖d.sym a‖^2 = 1)
    (hr : ∀ a, ‖d.sym a‖ ≤ R) (hB : 0 < B) (c : ℕ → ℝ)
    (hc : ∀ i < N, |c i| ≤ B) (t : ℝ) :
    expect d (fun x => exp (t * fluct d Q c x)) ≤ exp ((80*B^2*R^4/N)*t^2) := by
  let K := conjugated Q c
  have hd : frob K ≤ N * B^2 := by
    rw [show K = conjugated Q c from rfl,sample_frob Q hq]
    calc
      _ ≤ ∑ _i : Fin N, B^2 := by
        refine sum_le_sum fun i _ => ?_
        rw [← sq_abs]
        gcongr
        exact hc _ i.isLt
      _ = _ := by simp
  have he (x : Word N A) : t * fluct d Q c x = (t/N) * blockSum d K univ x := by
    rw [fluct_eq d Q hq h0 h2 hr,centered,trace_mean d _ (herm Q c) h0 h2 hr,block_full]
    unfold K
    ring
  simp_rw [he]
  refine (monotone d (fun x => average_exp d K x (t/N))).trans ?_
  rw [interchange (f := fun x w => exp (t/N * masked d K w x))]
  refine (monotone coin (fun w => masked_bound d K w h0 h2 hr (radius_one d h2 hr)
    (operator_bound Q hq c hc) hd (t/N))).trans ?_
  rw [constant]
  apply le_of_eq
  congr 1
  have hn : (N:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem two_sided (hN : 0 < N) (hq : IsUnitaryMatrix N Q)
    (h0 : ∑ a, (d.p a : ℂ) * d.sym a = 0) (h2 : ∑ a, d.p a * ‖d.sym a‖^2 = 1)
    (hr : ∀ a, ‖d.sym a‖ ≤ R) (hB : 0 < B) (c : ℕ → ℝ)
    (hc : ∀ i < N, |c i| ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    tail d (fun x => |fluct d Q c x|) δ ≤ 2 * exp (-(δ^2*N)/(320*B^2*R^4)) := by
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (radius_one d h2 hr)
  have hv : 0 < 80*B^2*R^4/N := by positivity
  have hp := moment d Q hN hq h0 h2 hr hB c hc
  have hm (t : ℝ) : expect d (fun x => exp (t * -fluct d Q c x)) ≤
      exp ((80*B^2*R^4/N)*t^2) := by
    simpa only [neg_mul,mul_neg,neg_sq] using hp (-t)
  calc
    _ ≤ tail d (fluct d Q c) δ + tail d (fun x => -fluct d Q c x) δ := by
      unfold tail
      rw [← plus]
      apply monotone
      intro x
      simp only [le_abs]
      split_ifs <;> simp_all only [or_self,or_false,false_or] <;> norm_num
    _ ≤ _ := by
      refine (add_le_add (chernoff d _ hδ hv hp) (chernoff d _ hδ hv hm)).trans ?_
      rw [← two_mul]
      apply le_of_eq
      congr 2
      field_simp
      ring

end
end OFDMISAC.Paper2.Ranging.Tail

#print axioms OFDMISAC.Paper2.Ranging.Tail.operator_bound
#print axioms OFDMISAC.Paper2.Ranging.Tail.moment
#print axioms OFDMISAC.Paper2.Ranging.Tail.two_sided
