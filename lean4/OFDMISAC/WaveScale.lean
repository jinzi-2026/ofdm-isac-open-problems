import WaveModes
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Gap and spectral-edge asymptotics
The two parity polynomials have zero cubic coefficient before division
by 24 N. This yields an explicit linear remainder for the variance gap. -/
namespace OFDMISAC.Paper3.Wave
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1
open OFDMISAC.Paper1.Fourier (truncated)
open OFDMISAC.Paper2.Ranging (Law wordMass independent)
open OFDMISAC.Paper3.Hoeffding
noncomputable section
variable {A : Type} [Fintype A] {N M : ℕ} (d : Law A)

open OFDMISAC.Paper3.Phase
open Real

open Filter Topology

lemma residual (n a b : ℝ) (hn : 2 ≤ n) (ha : 56 ≤ a) (ha' : a ≤ 58)
    (hb : 128 ≤ b) (hb' : b ≤ 135) :
    |(n^4-a*n^2+192*n-b)/(24*n) - n^3/24| ≤ 3*n := by
  have hp : 0 < n := by linarith
  rw [abs_le]
  constructor
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_right ha' (sq_nonneg n)]
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg n),sq_nonneg (n-2)]

lemma gap_bound (hn : 2 ≤ N) :
    |(T N 2 - T N (N/2)) - (N:ℝ)^3/24| ≤ 3*(N:ℝ) := by
  have h : (2:ℝ) ≤ N := by exact_mod_cast hn
  rcases Nat.even_or_odd N with he|he
  · rw [gap_even he,show ((N:ℝ)-4)^2*(N^2+8*(N:ℝ)-8) =
        (N:ℝ)^4-56*N^2+192*N-128 by ring]
    exact residual _ 56 128 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [gap_odd he,show ((N:ℝ)-5)*(N-3)*(N-1)*(N+9) =
        (N:ℝ)^4-58*N^2+192*N-135 by ring]
    exact residual _ 58 135 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem linear_error [NeZero N] (hd : Fourfold d) (hn : 2 ≤ N) (r : ℕ)
    (hr : r = N/2 ∨ r = N-N/2) :
    |(variance d (WA d (idftMatrix N)) - vis d (linearPhase r : Fin N → ℝ)) -
      ‖gamma d‖^2 * ((N:ℝ)^3/24)| ≤ ‖gamma d‖^2 * (3*N) := by
  rw [exact_gap d hd hn r hr,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (gap_bound hn) (sq_nonneg _)

theorem edge_limit :
    Tendsto (fun n : ℕ => ‖gamma d‖^2 * (16 * edge n / n)) atTop (𝓝 (‖gamma d‖^2 * (32/3))) := by
  apply Tendsto.const_mul
  have h : Tendsto (fun n : ℕ => 1/(n:ℝ)^2) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    simpa [div_pow] using (hh.pow 2)
  have l : Tendsto (fun n : ℕ => 32/3 * (1 - 1/(n:ℝ)^2)) atTop (𝓝 (32/3)) := by
    simpa using (tendsto_const_nhds (x := (32:ℝ)/3)).mul
      ((tendsto_const_nhds (x := (1:ℝ))).sub h)
  have u : Tendsto (fun n : ℕ => 32/3 * (1 + 2/(n:ℝ)^2)) atTop (𝓝 (32/3)) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (32:ℝ)/3)).mul
      ((tendsto_const_nhds (x := (1:ℝ))).add (h.const_mul 2))
  have b : ∀ᶠ n : ℕ in atTop, 32/3 * (1 - 1/(n:ℝ)^2) ≤ 16 * edge n / n ∧
      16 * edge n / n ≤ 32/3 * (1 + 2/(n:ℝ)^2) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have e : (32:ℝ)/3 * (1 - 1/(n:ℝ)^2) ≤ 32/3 * (1 + 2/(n:ℝ)^2) := by
      have h1 : 0 ≤ 1/(n:ℝ)^2 := by positivity
      have h2 : 0 ≤ 2/(n:ℝ)^2 := by positivity
      linarith
    rcases Nat.even_or_odd n with he|he
    · rw [even_edge hn he]
      exact ⟨e,le_rfl⟩
    · rw [odd_edge hn he]
      exact ⟨le_rfl,e⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
    (b.mono fun _ h => h.1) (b.mono fun _ h => h.2)

end
end OFDMISAC.Paper3.Wave

#print axioms OFDMISAC.Paper3.Wave.gap_bound
#print axioms OFDMISAC.Paper3.Wave.linear_error
#print axioms OFDMISAC.Paper3.Wave.edge_limit
