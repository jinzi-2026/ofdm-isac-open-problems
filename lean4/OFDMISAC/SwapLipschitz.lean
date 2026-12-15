import SwapMagnitude
import SwapPair

/-! # Exchangeability and the explicit Lipschitz constant (Paper 2, F6 L4)

C k includes the normalization by N. The result applies on any convex region
containing the sums, given the stated bound on the Fréchet derivative.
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

variable {s : Set E} {F : E → ℝ} {K B D M L : ℝ}

theorem lipschitz_raw (hd : Admissible d) (g : Gradient F s K)
    {i j : Fin N} (hne : i ≠ j) (hc : ∀ k, ‖C k‖ ≤ B) (hl : ‖C i-C j‖ ≤ D)
    (ha : ∀ x, Z d C univ x ∈ s) :
    |h d C F i - h d C F j| ≤ 3*K*D*
      (V d*(N*B^2)*pair d (weight d) + B^2*pair d (mixed d)) := by
  have hk := g.nonneg
  have hd' := (norm_nonneg _).trans hl
  rw [swap_h]
  apply (abs_expect d _).trans
  apply (monotone d (swap_step d C g hne hc hl ha)).trans
  rw [times,plus,
    fresh₂ d hne (fun x => ‖Z d C (rest i j) x‖^2) (weight d)
      (fun x a => by rw [omit_coord d C (left_out i j)])
      (fun x a => by rw [omit_coord d C (right_out i j)]),
    fresh₂ d hne (fun _ => B^2) (mixed d) (fun _ _ => rfl) (fun _ _ => rfl),constant]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add_left (mul_le_mul_of_nonneg_right (energy_bound d C hd _ hc)
    (pair_nonneg d _ (weight_nn d))) _

/-- Both the constant and the frequency factor are explicit, including i=j. -/
theorem lipschitz (hd : Admissible d) (g : Gradient F s K)
    (f : Fin N → ℝ) (hL : 0 ≤ L) (hc : ∀ k, ‖C k‖ ≤ M/N)
    (hl : ∀ i j, ‖C i-C j‖ ≤ L/N * |f i-f j|)
    (ha : ∀ x, Z d C univ x ∈ s) (i j : Fin N) :
    |h d C F i - h d C F j| ≤ 3*K*L*M^2*
      ((kurtosis d-1)*pair d (weight d) + pair d (mixed d))/(N:ℝ)^2 * |f i-f j| := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from
    Nat.succ_le_of_lt (Nat.zero_le i.val |>.trans_lt i.isLt))
  have hn' : 0 < (N:ℝ) := by linarith
  have hk := g.nonneg
  have hm := pair_nonneg d _ (mixed_nn d)
  rw [← variance d hd]
  by_cases e : i = j
  · simp [e]
  apply (lipschitz_raw d C hd g e hc (hl i j) ha).trans
  calc
    _ ≤ 3*K*(L/N * |f i-f j|)*(V d*(N*(M/N)^2)*pair d (weight d) +
        (M/N)^2*((N:ℝ)*pair d (mixed d))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      gcongr
      exact le_mul_of_one_le_left hm hn
    _ = _ := by
      field_simp

end
end OFDMISAC.Paper2.Ranging.Exchange

#print axioms OFDMISAC.Paper2.Ranging.Exchange.lipschitz_raw
#print axioms OFDMISAC.Paper2.Ranging.Exchange.lipschitz
