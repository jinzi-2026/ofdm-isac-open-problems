import IncrementFourth
import FourthStep

/-! # Fourth moment on principal submatrices, by adding one row and column -/
namespace OFDMISAC.Paper2.Ranging.Fourth
open Finset hiding expect
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Moments (expect)
noncomputable section

variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

variable (M : Matrix (Fin N) (Fin N) ℂ)

def blockSum (s : Finset (Fin N)) (x : Word N A) :=
  (∑ i ∈ s, ∑ j ∈ s, entry d M i j (x i) (x j)) - ∑ i ∈ s, (M i i).re

def normSq (s : Finset (Fin N)) := ∑ i ∈ s, ∑ j ∈ s, ‖M i j‖^2

lemma norm_insert (hm : Mᴴ = M) {i : Fin N} {s : Finset (Fin N)} (hi : i ∉ s) :
    normSq M (insert i s) = normSq M s + size M i s := by
  have hs (j : Fin N) : ‖M j i‖^2 = ‖M i j‖^2 := by
    have e : conj (M i j) = M j i :=
      congrArg (fun B : Matrix (Fin N) (Fin N) ℂ => B j i) hm
    rw [← e,Complex.norm_conj]
  simp only [normSq,size,sum_insert hi,sum_add_distrib]
  rw [show (∑ j ∈ s, ‖M j i‖^2) = ∑ j ∈ s, ‖M i j‖^2 from
    sum_congr rfl fun j _ => hs j]
  ring

lemma block_insert (hm : Mᴴ = M) {i : Fin N} {s : Finset (Fin N)} (hi : i ∉ s) :
    blockSum d M (insert i s) = fun x => blockSum d M s x + inc d M i s x := by
  funext x
  have e : (∑ j ∈ s, entry d M j i (x j) (x i)) =
      ∑ j ∈ s, entry d M i j (x i) (x j) :=
    sum_congr rfl fun j _ => entry_swap d M hm j i _ _
  simp only [blockSum,sum_insert hi,sum_add_distrib,entry_diag,inc,part,row,linear]
  rw [e]
  ring

lemma update_block {i : Fin N} {s : Finset (Fin N)} (hi : i ∉ s) (x : Word N A) (a : A) :
    blockSum d M s (Function.update x i a) = blockSum d M s x := by
  unfold blockSum
  apply congrArg (fun z => z - ∑ j ∈ s, (M j j).re)
  refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)),
    Function.update_of_ne (show k ≠ i from fun e => hi (e ▸ hk))]

theorem block_bound {R : ℝ} (hm : Mᴴ = M) (h0 : ∑ a, (d.p a : ℂ) * d.sym a = 0)
    (h2 : ∑ a, d.p a * ‖d.sym a‖^2 = 1) (hr : ∀ a, ‖d.sym a‖ ≤ R)
    (s : Finset (Fin N)) :
    expect d (blockSum d M s) = 0 ∧
    expect d (fun x => blockSum d M s x ^ 4) ≤ 16 * (96 * R^8) * normSq M s ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [blockSum,expect,normSq]
  | @insert i s hi ih =>
    have e : expect d (inc d M i s) = 0 := by
      simpa only [one_mul] using orthogonal d M hm h0 h2 hi (fun _ => 1) (by simp)
    rw [block_insert d M hm hi,norm_insert M hm hi,plus,ih.1,e,add_zero]
    refine ⟨rfl,step d _ _ (by positivity) (by unfold normSq; positivity)
      (size_nonneg M i s) ih.2 (inc_bound d M h0 h2 hr hi) ?_⟩
    apply orthogonal d M hm h0 h2 hi
    intro x a
    rw [update_block d M hi]

end
end OFDMISAC.Paper2.Ranging.Fourth

#print axioms OFDMISAC.Paper2.Ranging.Fourth.block_bound
