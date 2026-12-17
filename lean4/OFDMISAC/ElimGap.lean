import ElimCoefficients

/-! # The finite-N gap and the remaining comparison obligations -/
namespace OFDMISAC.Paper3.Elimination
open Finset
open OFDMISAC.Paper1 OFDMISAC.Paper1.Fourier
noncomputable section
variable {N : ℕ}
open OFDMISAC.Paper3
variable {M : ℝ}

def deficit (U : Transform N) : ℝ := loss U / peak N
def gain (M x : ℝ) := cLin M*x + cQuad M*x^2
def baseline (M : ℝ) (N : ℕ) :=
  N * g N (A M) (D M) (mu4QAM M - 1) (peak N)
def firstPoly (M : ℝ) (U : Transform N) :=
  profile (A M) (D M) (mu4QAM M - 1) U

lemma leading_pos (h : 9 ≤ M) : 0 < cLin M ∧ 0 < cQuad M := by
  obtain ⟨ha,hd,el,eq⟩ := constants h
  rw [el,eq]
  constructor <;> linarith

theorem first_optimal (hn : 2 ≤ N) (hm : 9 ≤ M) (U : Transform N)
    (hu : IsUnitaryMatrix N U) :
    baseline M N ≤ firstPoly M U ∧ (firstPoly M U = baseline M N ↔ Orbit U) := by
  apply profile_optimal hn U hu _ _ _ (constants hm).1.le
  have ht := (coefficients hn hm).1
  have h : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp : 0 < peak N := lt_trans (by positivity) (peak_range hn).1
  have hl := (leading_pos hm).1
  have he : 0 < -(2*A M*peak N + 8*N*D M) :=
    pos_of_mul_pos_right (lt_trans (by positivity) ht) hp.le
  have eq : -(8*N)*((2*(N:ℝ)^2+1)/(12*(N:ℝ)^2)*A M+D M) =
      -(2*A M*peak N + 8*N*D M) := by
    unfold peak
    field_simp
    ring
  rw [← eq] at he
  exact neg_of_mul_pos_right he (by linarith)

theorem first_gap (hn : 2 ≤ N) (hm : 9 ≤ M) (U : Transform N) (hx : 0 < deficit U) :
    (N:ℝ)^3 * gain M (deficit U) < firstPoly M U - baseline M N := by
  have h : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp : 0 < peak N := lt_trans (by positivity) (peak_range hn).1
  have e : loss U = peak N * deficit U := by
    rw [deficit,mul_div_cancel₀ _ hp.ne']
  obtain ⟨hl,hq⟩ := coefficients hn hm
  have hs : 0 ≤ spread U := sum_nonneg fun _ _ => sq_nonneg _
  have ha := (constants hm).1
  unfold firstPoly baseline gain
  rw [exact_remainder,e]
  linarith only [mul_nonneg ha.le hs,mul_lt_mul_of_pos_right hl (mul_pos h hx),
    mul_lt_mul_of_pos_right hq (mul_pos h (pow_pos hx 2))]

/-- Using the scalar bound for actual variances requires an order-one
lower bound and a bound on the competitor's remainder. -/
theorem compare (hn : 2 ≤ N) (hm : 9 ≤ M) (U : Transform N) {x v w : ℝ}
    (hx : 0 < x) (hu : x ≤ deficit U) (hc : cH23 M ≤ gain M x)
    (hv : firstPoly M U ≤ v) (hw : w ≤ baseline M N + (N:ℝ)^3*cH23 M) : w < v := by
  obtain ⟨hl,hq⟩ := leading_pos hm
  have hg : gain M x ≤ gain M (deficit U) :=
    add_le_add (mul_le_mul_of_nonneg_left hu hl.le)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hu 2) hq.le)
  have he := mul_le_mul_of_nonneg_left (hc.trans hg) (by positivity : 0 ≤ (N:ℝ)^3)
  linarith only [he,hv,hw,first_gap hn hm U (hx.trans_le hu)]

end
end OFDMISAC.Paper3.Elimination

#print axioms OFDMISAC.Paper3.Elimination.first_optimal
#print axioms OFDMISAC.Paper3.Elimination.first_gap
#print axioms OFDMISAC.Paper3.Elimination.compare
