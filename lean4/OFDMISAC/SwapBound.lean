import SwapTaylor
import SwapLipschitz
import Mathlib.Analysis.Convex.Combination

/-! # Exchangeability swap lemma for a finite symbol law (Paper 2, F6 L4)

C is the normalized coefficient map including 1/N. Bounds on these coefficients
and membership of the full sums are the inputs from the ranging model.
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

variable {s : Set E} {F : E → ℝ} {K M L : ℝ}

/-- A leave-one-out point is a convex combination of full sums. -/
theorem leave_mem (hd : Admissible d) (hs : Convex ℝ s)
    (ha : ∀ x, Z d C univ x ∈ s) (i : Fin N) (x : Word N A) :
    Z d C (univ.erase i) x ∈ s := by
  have h := hs.sum_mem (fun a _ => d.nonneg a) d.sum_one
    (fun a _ => ha (Function.update x i a))
  have step (a : A) :
      d.p a • Z d C univ (Function.update x i a) =
      (d.p a * ξ d a) • C i + d.p a • Z d C (univ.erase i) x := by
    rw [split_sum d C (mem_univ i),Function.update_self,
      omit_coord d C (notMem_erase _ _),smul_add,smul_smul]
  simp only [step,sum_add_distrib,← sum_smul,centered d hd,d.sum_one,
    zero_smul,one_smul,zero_add] at h
  exact h

/-- Explicit constants and a shared derivative bound for all pairs of indices. -/
theorem swap_bounds (hd : Admissible d) (g : ThirdBound F s K)
    (f : Fin N → ℝ) (hL : 0 ≤ L) (hc : ∀ k, ‖C k‖ ≤ M/N)
    (hl : ∀ i j, ‖C i-C j‖ ≤ L/N * |f i-f j|)
    (ha : ∀ x, Z d C univ x ∈ s) (i j : Fin N) :
    |h d C F i| ≤ 2*K*M^3*((kurtosis d-1)^2 + fourth d)/(N:ℝ)^2 ∧
    |h d C F i - h d C F j| ≤ 3*K*L*M^2*
      ((kurtosis d-1)*pair d (weight d) + pair d (mixed d))/(N:ℝ)^2 * |f i-f j| :=
  ⟨magnitude d C hd g.gradient i hc ha (leave_mem d C hd g.convex ha i),
    lipschitz d C hd g.gradient f hL hc hl ha i j⟩

end
end OFDMISAC.Paper2.Ranging.Exchange

#print axioms OFDMISAC.Paper2.Ranging.Exchange.leave_mem
#print axioms OFDMISAC.Paper2.Ranging.Exchange.swap_bounds
