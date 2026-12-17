import ElimColumns

/-! # Sharp Jensen gap for the order-one polynomial
The exact remainder is the spread of the individual column energies.
This section treats the polynomial stated in the manuscript. -/
namespace OFDMISAC.Paper3.Elimination
open Finset
open OFDMISAC.Paper1 OFDMISAC.Paper1.Fourier
noncomputable section
variable {N : ℕ}

def g (N : ℕ) (A D V x : ℝ) := A*x^2 + 8*N*D*x + 16*N^2*V
def profile (A D V : ℝ) (U : Transform N) := ∑ i, g N A D V (alpha U i)
def spread (U : Transform N) := ∑ i, (alpha U i - (peak N - loss U))^2

theorem exact_remainder (U : Transform N) (A D V : ℝ) :
    profile A D V U - N * g N A D V (peak N) =
      N * loss U * (-(2*A*peak N + 8*N*D)) + N * A * loss U^2 + A * spread U := by
  let m := peak N - loss U
  have pt (i : Fin N) : g N A D V (alpha U i) =
      g N A D V m + (2*A*m + 8*N*D) * (alpha U i - m) + A * (alpha U i - m)^2 := by
    unfold g
    ring
  have zero : (∑ i, (alpha U i - m)) = 0 := by
    rw [sum_sub_distrib,total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact sub_self _
  unfold profile
  simp_rw [pt]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,zero,mul_zero,add_zero,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  unfold g m spread
  ring

theorem profile_optimal (hn : 2 ≤ N) (U : Transform N) (hu : IsUnitaryMatrix N U)
    (A D V : ℝ) (ha : 0 ≤ A) (hd : (2*(N:ℝ)^2+1)/(12*(N:ℝ)^2)*A+D < 0) :
    N * g N A D V (peak N) ≤ profile A D V U ∧
    (profile A D V U = N * g N A D V (peak N) ↔ Orbit U) := by
  have h : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have e : -(2*A*peak N + 8*N*D) = -(8*N)*((2*(N:ℝ)^2+1)/(12*(N:ℝ)^2)*A+D) := by
    unfold peak
    field_simp
    ring
  have hp : 0 < -(2*A*peak N + 8*N*D) := by
    rw [e]
    exact mul_pos_of_neg_of_neg (by linarith) hd
  obtain ⟨hl,he⟩ := loss_criterion hn U hu
  by_cases ho : Orbit U
  · have eq : profile A D V U = N * g N A D V (peak N) := by
      simp [profile,orbit_columns hn U ho]
    exact ⟨eq.ge,iff_of_true eq ho⟩
  have ht : 0 < loss U := lt_of_le_of_ne hl (Ne.symm (mt he.mp ho))
  have hs : 0 ≤ spread U := sum_nonneg fun _ _ => sq_nonneg _
  have hh : N * g N A D V (peak N) < profile A D V U := by
    rw [← sub_pos,exact_remainder]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos h ht) hp) (by positivity)) (mul_nonneg ha hs)
  exact ⟨hh.le,iff_of_false hh.ne' ho⟩

end
end OFDMISAC.Paper3.Elimination

#print axioms OFDMISAC.Paper3.Elimination.exact_remainder
#print axioms OFDMISAC.Paper3.Elimination.profile_optimal
