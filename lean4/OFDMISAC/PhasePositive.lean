import PhaseMinimum
import PhaseVariations

/-! A uniform lower bound for the second derivative at the optimal
ramp, and positivity on every nonzero mean-zero direction. -/
namespace OFDMISAC.Paper3.Phase
open Real Finset
noncomputable section
variable {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem edge_positive (hN : 2 ≤ N) : 0 < 16 * edge N / N := by
  rcases Nat.even_or_odd N with h|h
  · rw [even_edge hN h]
    positivity
  · rw [odd_edge hN h]
    have hh : (2:ℝ) ≤ N := by exact_mod_cast hN
    have z : 1/(N:ℝ)^2 < 1 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    exact mul_pos (by norm_num) (sub_pos.mpr z)

theorem second_lower (hN : 2 ≤ N) (v : Fin N → ℝ) (hz : ∑ i, v i = 0) :
    16 * edge N / N * (∑ i, v i ^ 2) ≤ curvature (central N) v := by
  have pos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [curvature_spectral]
  have aux : edge N * (N * ∑ i, v i ^ 2) ≤
      ∑ q, symbol (central N) q * mass v q := by
    rw [← total_mass v, mul_sum]
    refine sum_le_sum fun q _ => ?_
    by_cases h : q = 0
    · rw [h,zero_mass,hz]
      simp
    · refine mul_le_mul_of_nonneg_right (minimizing_modes q h).1 ?_
      rw [mass_sq]
      positivity
  calc
    _ = 16 * (edge N * (N * ∑ i, v i ^ 2)) / (N:ℝ)^2 := by field_simp
    _ ≤ _ := by gcongr

theorem positive_variation (hN : 2 ≤ N) (v : Fin N → ℝ) (hz : ∑ i, v i = 0)
    (hv : v ≠ 0) :
    HasDerivAt (variation (central N) v) 0 0 ∧
      ∃ a : ℝ, 0 < a ∧ HasDerivAt (deriv (variation (central N) v)) a 0 := by
  have he : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i,hi⟩ := he
  have ht : 0 < ∑ j, v j ^ 2 := sum_pos' (fun j _ => sq_nonneg _)
    ⟨i,mem_univ i,sq_pos_of_ne_zero hi⟩
  exact ⟨ramp_stationary _ _,_,lt_of_lt_of_le (mul_pos (edge_positive hN) ht)
    (second_lower hN v hz),ramp_second _ _⟩

end
end OFDMISAC.Paper3.Phase

#print axioms OFDMISAC.Paper3.Phase.edge_positive
#print axioms OFDMISAC.Paper3.Phase.second_lower
#print axioms OFDMISAC.Paper3.Phase.positive_variation
