import TailMask

/-! Paper 2, F7. Center and bound the independent rows after conditioning
on the mask and its complementary symbols. The sum of squared radii
uses the operator bound on that single complementary vector. -/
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

open OFDMISAC.Paper1.Ambiguity (frob)
variable {R B : ℝ} (w : Word N Bool)

def radius (R : ℝ) (i : Fin N) (x : Word N A) :=
  2 * ‖M i i‖ * R^2 + 4 * ‖(M *ᵥ outside d w x) i‖ * R

lemma piece_center (h0 : ∑ a, (d.p a : ℂ) * d.sym a = 0)
    (h2 : ∑ a, d.p a * ‖d.sym a‖^2 = 1) (i : Fin N) (x : Word N A) :
    ∑ a, d.p a * piece d M w i x a = 0 := by
  have lin (u : ℂ) : ∑ a, d.p a * (u * conj (d.sym a)).re = 0 := by
    have h := congrArg (fun z : ℂ => (u * conj z).re) h0
    simp only [map_zero,mul_zero,Complex.zero_re,map_sum,mul_sum,Complex.re_sum] at h
    rw [← h]
    refine sum_congr rfl fun a _ => ?_
    simp [Complex.mul_re,Complex.mul_im]
    ring
  have e : ∑ a, d.p a * (‖d.sym a‖^2 - 1) = 0 := by
    simp only [mul_sub,mul_one,sum_sub_distrib,h2,d.sum_one,sub_self]
  simp only [piece,mul_add,mul_left_comm (d.p _) (2 * _),mul_left_comm (d.p _) 4,
    sum_add_distrib,← mul_sum,lin,e,mul_zero,add_zero]

lemma piece_bound (hr : ∀ a, ‖d.sym a‖ ≤ R) (hR : 1 ≤ R)
    (i : Fin N) (x : Word N A) :
    0 ≤ radius d M w R i x ∧ ∀ a, |piece d M w i x a| ≤ radius d M w R i x := by
  have rr : 0 ≤ R := by linarith
  unfold radius
  refine ⟨by positivity,fun a => ?_⟩
  have e : |‖d.sym a‖^2 - 1| ≤ R^2 := by
    have ha : ‖d.sym a‖^2 ≤ R^2 := by gcongr; exact hr a
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg ‖d.sym a‖],by linarith⟩
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num))
      e (abs_nonneg _) (by positivity)
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (hr a) (norm_nonneg _)

lemma budget (hr : ∀ a, ‖d.sym a‖ ≤ R)
    (hv : ∀ u : Fin N → ℂ, ∑ i, ‖(M *ᵥ u) i‖^2 ≤ B^2 * ∑ i, ‖u i‖^2)
    (hd : frob M ≤ N * B^2) (x : Word N A) :
    ∑ i ∈ active w, (radius d M w R i x)^2 ≤ 40*N*B^2*R^4 := by
  let u := outside d w x
  have hu : ∑ i, ‖u i‖^2 ≤ (N:ℝ)*R^2 := by
    calc
      _ ≤ ∑ _i : Fin N, R^2 := by
        refine sum_le_sum fun i _ => ?_
        simp only [u,outside]
        split
        · simp [sq_nonneg]
        · gcongr
          exact hr _
      _ = _ := by simp
  have diag : ∑ i, ‖M i i‖^2 ≤ N*B^2 := by
    refine le_trans ?_ hd
    exact sum_le_sum fun i _ => single_le_sum (f := fun j => ‖M i j‖^2)
      (fun j _ => sq_nonneg _) (mem_univ i)
  calc
    _ ≤ ∑ i, (radius d M w R i x)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)
    _ ≤ ∑ i, (8*R^4*‖M i i‖^2 + 32*R^2*‖(M *ᵥ u) i‖^2) := by
      refine sum_le_sum fun i _ => ?_
      unfold radius
      dsimp [u]
      nlinarith [sq_nonneg (2*‖M i i‖*R^2 - 4*‖(M *ᵥ outside d w x) i‖*R)]
    _ ≤ 8*R^4*(N*B^2) + 32*R^2*(B^2*(N*R^2)) := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left diag (by positivity))
        (mul_le_mul_of_nonneg_left ((hv u).trans
          (mul_le_mul_of_nonneg_left hu (sq_nonneg _))) (by positivity))
    _ = _ := by ring

theorem masked_bound (h0 : ∑ a, (d.p a : ℂ) * d.sym a = 0)
    (h2 : ∑ a, d.p a * ‖d.sym a‖^2 = 1) (hr : ∀ a, ‖d.sym a‖ ≤ R) (hR : 1 ≤ R)
    (hv : ∀ u : Fin N → ℂ, ∑ i, ‖(M *ᵥ u) i‖^2 ≤ B^2 * ∑ i, ‖u i‖^2)
    (hd : frob M ≤ N * B^2) (t : ℝ) :
    expect d (fun x => exp (t * masked d M w x)) ≤ exp (2*(40*N*B^2*R^4)*t^2) := by
  refine conditional_bound d (active w) (piece d M w) (radius d M w R) _
    (fun i _ => piece_center d M w h0 h2 i) (fun i _ => piece_bound d M w hr hR i)
    (budget d M w hr hv hd) ?_ t
  intro i hi j _ x a
  have h : outside d w (Function.update x i a) = outside d w x := by
    funext k
    by_cases e : k = i
    · subst k
      simp [outside,(mem_filter.mp hi).2]
    · simp [outside,Function.update_of_ne e]
  constructor
  · funext z
    simp only [piece,h]
  · simp only [radius,h]

end
end OFDMISAC.Paper2.Ranging.Tail

#print axioms OFDMISAC.Paper2.Ranging.Tail.piece_center
#print axioms OFDMISAC.Paper2.Ranging.Tail.budget
#print axioms OFDMISAC.Paper2.Ranging.Tail.masked_bound
