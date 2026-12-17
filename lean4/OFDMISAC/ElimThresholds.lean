import ElimGap

/-! # Rational certificates for the quadratic elimination thresholds
After clearing the positive denominator each shifted cubic has positive
coefficients. The residual bound remains a separate hypothesis. -/
namespace OFDMISAC.Paper3.Elimination
open Finset
open OFDMISAC.Paper1 OFDMISAC.Paper1.Fourier
noncomputable section
variable {N : ℕ}
open OFDMISAC.Paper3
variable {M : ℝ}

theorem threshold_nine (h : 9 ≤ M) :
    cH23 M < gain M (15213/100000) := by
  let t := M-9
  have ht : 0 ≤ t := by unfold t; linarith
  have h1 : 0 < M-1 := by linarith
  have e : (gain M (15213/100000) - cH23 M) * (M-1)^3 =
      2702582509/984375000000 * t^3 + 32025414889/54687500000 * t^2 +
      251644723189/65625000000 * t + 521273/562500000 := by
    unfold gain cLin cQuad cH23 t
    field_simp
    ring
  rw [← sub_pos]
  apply pos_of_mul_pos_left _ (pow_pos h1 3).le
  rw [e]
  positivity

theorem threshold_sixteen (h : 16 ≤ M) :
    cH23 M < gain M (15108/100000) := by
  let t := M-16
  have ht : 0 ≤ t := by unfold t; linarith
  have h1 : 0 < M-1 := by linarith
  have e : (gain M (15108/100000) - cH23 M) * (M-1)^3 =
      1172063/123046875000 * t^3 + 21408355529/41015625000 * t^2 +
      145945109103/13671875000 * t + 18780425409/390625000 := by
    unfold gain cLin cQuad cH23 t
    field_simp
    ring
  rw [← sub_pos]
  apply pos_of_mul_pos_left _ (pow_pos h1 3).le
  rw [e]
  positivity

theorem qam16_bracket :
    gain 16 (145060/1000000) < cH23 16 ∧ cH23 16 < gain 16 (145061/1000000) := by
  norm_num [gain,cLin,cQuad,cH23]

def threshold (M : ℝ) :=
  if M = 16 then (145061:ℝ)/1000000
  else if 16 ≤ M then 15108/100000 else 15213/100000

theorem cutoff_comparison (hn : 2 ≤ N) (hm : 9 ≤ M) (U : Transform N) {v w : ℝ}
    (hu : threshold M ≤ deficit U)
    (hv : firstPoly M U ≤ v) (hw : w ≤ baseline M N + (N:ℝ)^3*cH23 M) : w < v := by
  apply compare hn hm U _ hu _ hv hw
  · unfold threshold
    split_ifs <;> norm_num
  · unfold threshold
    split_ifs with he hh
    · subst M
      exact qam16_bracket.2.le
    · exact (threshold_sixteen hh).le
    · exact (threshold_nine hm).le

end
end OFDMISAC.Paper3.Elimination

#print axioms OFDMISAC.Paper3.Elimination.threshold_nine
#print axioms OFDMISAC.Paper3.Elimination.threshold_sixteen
#print axioms OFDMISAC.Paper3.Elimination.qam16_bracket
#print axioms OFDMISAC.Paper3.Elimination.cutoff_comparison
