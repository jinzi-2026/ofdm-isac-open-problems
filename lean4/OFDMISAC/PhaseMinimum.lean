import PhaseHessian

/-! Sharp lower edge of the nonconstant spectrum at the optimal ramp.
Both indices adjacent to the zero frequency give the same value. -/
namespace OFDMISAC.Paper3.Phase
open Real Finset
noncomputable section
variable {N : ℕ} [NeZero N]

def central (N : ℕ) [NeZero N] : Fin N := ⟨N/2, by have := NeZero.pos N; omega⟩

def edge (N : ℕ) := T N (N/2+1) + T N (N/2-1) - 2*T N (N/2)

theorem half_symbol (q : Fin N) (h : q.val ≤ N/2) :
    symbol (central N) q =
      T N (N/2+q.val) + T N (N/2-q.val) - 2*T N (N/2) := by
  have e : T N (central N + q).val = T N (N/2+q.val) := by
    rw [Fin.val_add_eq_ite]
    change T N (if N ≤ N/2+q.val then N/2+q.val-N else N/2+q.val) = _
    by_cases he : N ≤ N/2 + q.val
    · rw [ite_eq_left he]
      have hx : N/2+q.val = N := by omega
      rw [hx,Nat.sub_self]
      simp [T,u]
    · rw [ite_eq_right he]
  have sub : (central N - q).val = N/2 - q.val := by
    have z := Fin.val_add_eq_ite (central N - q) q
    rw [sub_add_cancel,show (central N).val = N/2 from rfl] at z
    split at z <;> omega
  rw [symbol,e,sub]
  rfl

lemma edge_lower (q : Fin N) (h : q.val ≤ N/2) (hq : q ≠ 0) :
    edge N ≤ symbol (central N) q ∧
    (edge N = symbol (central N) q ↔ q.val = 1) := by
  have hn := NeZero.pos N
  have hp : 0 < q.val := Nat.pos_of_ne_zero (fun e => hq (Fin.ext e))
  rw [half_symbol q h,edge]
  by_cases e : q.val = 1
  · simp [e]
  have left : T N (N/2+1) ≤ T N (N/2+q.val) := by
    rw [order hn (by omega) (by omega)]
    have he : (↑(N/2+1 : ℕ) : ℝ) ≤ ↑(N/2+q.val : ℕ) := by
      exact_mod_cast (show N/2+1 ≤ N/2+q.val by omega)
    have hs : (N:ℝ) ≤ ↑(N/2+1 : ℕ) + (↑(N/2+q.val : ℕ) : ℝ) := by
      exact_mod_cast (show N ≤ N/2+1+(N/2+q.val) by omega)
    unfold u
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hs)]
  have right : T N (N/2-1) < T N (N/2-q.val) := by
    rw [← not_le,order hn (by omega) (by omega),not_le]
    have he : (↑(N/2-q.val : ℕ) : ℝ) < ↑(N/2-1 : ℕ) := by
      exact_mod_cast (show N/2-q.val < N/2-1 by omega)
    have hs : (↑(N/2-1 : ℕ) : ℝ) + ↑(N/2-q.val : ℕ) < (N:ℝ) := by
      exact_mod_cast (show N/2-1+(N/2-q.val) < N by omega)
    unfold u
    nlinarith [mul_pos (sub_pos.mpr he) (sub_pos.mpr hs)]
  exact ⟨by linarith,⟨fun h' => by linarith,fun h' => (e h').elim⟩⟩

theorem minimizing_modes (q : Fin N) (hq : q ≠ 0) :
    edge N ≤ symbol (central N) q ∧
    (edge N = symbol (central N) q ↔ q.val = 1 ∨ q.val = N-1) := by
  by_cases h : q.val ≤ N/2
  · rw [(edge_lower q h hq).2]
    exact ⟨(edge_lower q h hq).1,by omega⟩
  have e : (-q).val = N-q.val := by simp [Fin.val_neg,hq]
  have hh := edge_lower (-q) (by omega) (neg_ne_zero.mpr hq)
  have hs : symbol (central N) (-q) = symbol (central N) q := by
    simp only [symbol,sub_neg_eq_add,← sub_eq_add_neg]
    rw [add_comm (T N _)]
  rw [hs,e] at hh
  exact ⟨hh.1,hh.2.trans (by omega)⟩

omit [NeZero N] in
theorem even_edge (hN : 2 ≤ N) (h : Even N) :
    16 * edge N / N = 32/3 * (1 + 2/(N:ℝ)^2) := by
  obtain ⟨n,rfl⟩ := h
  have h : 1 ≤ n := by omega
  have hn : (0:ℝ) < n := by positivity
  rw [edge,show (n+n)/2 = n by omega]
  simp only [T,u,Nat.cast_add,Nat.cast_sub h,Nat.cast_one]
  field_simp
  ring

omit [NeZero N] in
theorem odd_edge (hN : 2 ≤ N) (h : Odd N) :
    16 * edge N / N = 32/3 * (1 - 1/(N:ℝ)^2) := by
  obtain ⟨n,rfl⟩ := h
  have h : 1 ≤ n := by omega
  rw [edge,show (2*n+1)/2 = n by omega]
  simp only [T,u,Nat.cast_add,Nat.cast_mul,Nat.cast_sub h,Nat.cast_one,Nat.cast_ofNat]
  field_simp
  ring

end
end OFDMISAC.Paper3.Phase

#print axioms OFDMISAC.Paper3.Phase.minimizing_modes
#print axioms OFDMISAC.Paper3.Phase.even_edge
#print axioms OFDMISAC.Paper3.Phase.odd_edge
