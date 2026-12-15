import PhaseSpectrum

/-! # Scalar gaps for the fourth-power phase spectrum (Paper 3) -/

namespace OFDMISAC.Paper3.Phase
noncomputable section

variable {N : ℕ}

theorem mode_two (hN : 2 ≤ N) :
    T N 2 = T N (N/2) ↔ N = 3 ∨ N = 4 ∨ N = 5 := by
  rw [equal_minimum (by omega) _ hN]
  omega

theorem gap_even (h : Even N) :
    T N 2 - T N (N/2) = ((N:ℝ)-4)^2*((N:ℝ)^2+8*N-8)/(24*N) := by
  obtain ⟨n,rfl⟩ := h
  rw [show (n+n)/2 = n by omega]
  simp only [T,u,Nat.cast_add,Nat.cast_ofNat]
  ring

theorem gap_odd (h : Odd N) :
    T N 2 - T N (N/2) = ((N:ℝ)-5)*(N-3)*(N-1)*(N+9)/(24*N) := by
  obtain ⟨n,rfl⟩ := h
  rw [show (2*n+1)/2 = n by omega]
  simp only [T,u,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  field_simp
  ring

theorem gap_two : T 2 2 - T 2 (2/2) = 1 := by
  norm_num [T,u]

/-- This is the spectral combination. Identifying a Hessian requires a separate argument. -/
theorem mode_three (h : 9 ≤ N) :
    T N 5 + T N (N-1) - 2*T N 2 = -12*(((N:ℝ)-6)^2-5)/N ∧
    T N 5 + T N (N-1) - 2*T N 2 < 0 := by
  have e : T N 5 + T N (N-1) - 2*T N 2 = -12*(((N:ℝ)-6)^2-5)/N := by
    simp only [T,u,Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_ofNat,Nat.cast_one]
    ring
  refine ⟨e, ?_⟩
  rw [e]
  have hn : (9:ℝ) ≤ N := by exact_mod_cast h
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num)
    (by nlinarith)) (by linarith)

end
end OFDMISAC.Paper3.Phase

#print axioms OFDMISAC.Paper3.Phase.mode_two
#print axioms OFDMISAC.Paper3.Phase.gap_even
#print axioms OFDMISAC.Paper3.Phase.gap_odd
#print axioms OFDMISAC.Paper3.Phase.gap_two
#print axioms OFDMISAC.Paper3.Phase.mode_three
