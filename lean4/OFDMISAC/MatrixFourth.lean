import SampledPower
import FamilyFourth

/-! # Matrix fourth moments under the sampled hypotheses of F6

Use a finite index set for the matrix entries, with all entries driven
by the same random input. Summing the squared Frobenius norms before
squaring removes the dimension factor in the first estimate.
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

variable {J : Type} [Fintype J]

theorem base_bound (hN : 2 ≤ N) (hq : IsUnitaryMatrix N Q)
    (h0 : ∑ a, (d.p a : ℂ) * d.sym a = 0) (h2 : ∑ a, d.p a * ‖d.sym a‖^2 = 1)
    (hr : ∀ a, ‖d.sym a‖ ≤ R) (c : J → ℕ → ℝ) (B : ℝ)
    (hb : ∀ i < N, ∑ j, (c j i)^2 ≤ B^2) :
    expect d (energy4 (fun j => fluct d Q (c j))) ≤
      coefficient d R * B^4 / (N:ℝ)^2 := by
  have e : (fun j => fluct d Q (c j)) =
      fun j x => centered d (conjugated Q (c j)) x / N := by
    funext j x
    exact fluct_eq d Q hq h0 h2 hr (c j) x
  have f : ∑ j, frob (conjugated Q (c j)) ≤ (N:ℝ)*B^2 := by
    simp_rw [sample_frob Q hq]
    rw [sum_comm]
    calc
      _ ≤ ∑ _ : Fin N, B^2 := sum_le_sum fun i _ => hb i.val i.isLt
      _ = _ := by simp
  have hn : (N:ℝ) ≠ 0 := by positivity
  rw [e]
  refine (family d _ (fun j => herm Q (c j)) h0 h2 hr).trans ?_
  calc
    _ ≤ coefficient d R * ((N:ℝ)*B^2)^2 / (N:ℝ)^4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by unfold frob; positivity) f 2) (coefficient_pos d R)) (by positivity)
    _ = _ := by
      field_simp

theorem difference_bound (hN : 2 ≤ N) (hq : IsUnitaryMatrix N Q)
    (h0 : ∑ a, (d.p a : ℂ) * d.sym a = 0) (h2 : ∑ a, d.p a * ‖d.sym a‖^2 = 1)
    (hr : ∀ a, ‖d.sym a‖ ≤ R) (f : ℕ → ℝ) (c : J → ℕ → ℝ) (L : ℝ)
    (hf : Increasing N f) (hm : Increasing N (meanFreq N (prob Q) f))
    (hl : ∀ j, GridLip N f (c j) L) :
    expect d (energy4 (fun j x => fluct d Q (c j) x - fluct d 1 (c j) x)) ≤
      coefficient d R * ((Fintype.card J : ℝ) *
        (2*L^2*sRmsDispersion N (prob Q) f))^2 / (N:ℝ)^4 := by
  let T := fun j => conjugated Q (c j) - diagonalSample N (c j)
  have ht (j) : (T j)ᴴ = T j := by
    have h : (diagonalSample N (c j))ᴴ = diagonalSample N (c j) := by
      simpa only [conjugated,Matrix.one_mul,conjTranspose_one,Matrix.mul_one] using
        herm (1 : Mat N) (c j)
    unfold T
    rw [conjTranspose_sub,herm,h]
  have e : (fun j x => fluct d Q (c j) x - fluct d 1 (c j) x) =
      fun j x => centered d (T j) x / N := by
    funext j x
    exact diff_eq d Q hq h0 h2 hr (c j) x
  have he : (∑ j, frob (T j)) ≤
      (Fintype.card J : ℝ) * (2*L^2*sRmsDispersion N (prob Q) f) := by
    calc
      _ ≤ ∑ _ : J, 2*L^2*sRmsDispersion N (prob Q) f :=
        sum_le_sum fun j _ => (F6_L1 hN Q hq f (c j) L hf hm (hl j)).2.2.2.2
      _ = _ := by simp
  rw [e]
  exact (family d T ht h0 h2 hr).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold frob; positivity) he 2)
      (coefficient_pos d R)) (by positivity))

end
end OFDMISAC.Paper2.Ranging.Fourth

#print axioms OFDMISAC.Paper2.Ranging.Fourth.base_bound
#print axioms OFDMISAC.Paper2.Ranging.Fourth.difference_bound
