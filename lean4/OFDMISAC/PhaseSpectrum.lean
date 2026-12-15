import PhaseDifference
import Mathlib.Tactic.GCongr

/-! # The exact circulant spectrum in Paper 3, equation Q_and_T

Both finite trigonometric sums are fixed by a periodic second-difference
equation and their zero means. The polynomial sums telescope.
-/
namespace OFDMISAC.Paper3.Phase
open Real Finset
noncomputable section

def u (N r : ℕ) : ℝ := (r : ℝ)*(N-r)

def green (N r : ℕ) : ℝ := ((N:ℝ)^2 - 1 - 6*u N r)/(3*N)

def T (N r : ℕ) : ℝ :=
  ((N:ℝ)^4 + 10*(N:ℝ)^2 - 11 - 30*(u N r)^2 - 60*u N r)/(45*N)

theorem green_sum (N : ℕ) : ∑ r ∈ range N, green N r = 0 := by
  let n := (N : ℝ)
  let P : ℕ → ℝ := fun k => (k:ℝ)*(k-n)*(2*k-n-3)/(3*n)
  have step (k : ℕ) : green N k = P (k+1) - P k := by
    simp only [P,n,green,u,Nat.cast_succ]
    ring
  simp_rw [step]
  rw [sum_range_sub]
  simp [P,n]

theorem T_sum (N : ℕ) : ∑ r ∈ range N, T N r = 0 := by
  let n := (N : ℝ)
  let P : ℕ → ℝ := fun k => -(k:ℝ)*(k-n) *
    (6*(k:ℝ)^3 - 9*(k:ℝ)^2*n - 15*(k:ℝ)^2 + k*n^2 +
      15*k*n - 10*k + n^3 + 5*n + 30)/(45*n)
  have step (k : ℕ) : T N k = P (k+1) - P k := by
    simp only [P,n,T,u,Nat.cast_succ]
    ring
  simp_rw [step]
  rw [sum_range_sub]
  simp [P,n]

variable {N : ℕ}

theorem csc_two (hN : 0 < N) (r : ℕ) (hr : r ≤ N) :
    spec 2 N r = green N r := by
  apply unique_cycle hN _ _ (zero_mean N 2 (by decide)) (green_sum N)
    (spec_period 2 hN) (by simp [green,u]) _ r hr
  intro k hk
  rw [spec_two_lap k hk]
  simp only [lap,green,u,Nat.cast_succ]
  ring

/-- The csc to the fourth power sum, including r=0. -/
theorem csc_four (hN : 0 < N) (r : ℕ) (hr : r ≤ N) :
    (∑ d ∈ (range N).erase 0,
      cos (2*π*r*d/N) / sin (π*d/N)^4) / N = T N r := by
  have e : spec 4 N r = T N r := by
    apply unique_cycle hN _ _ (zero_mean N 4 (by decide)) (T_sum N)
      (spec_period 4 hN) (by simp [T,u]) _ r hr
    intro k hk
    rw [show lap (spec 4 N) k = 4 * spec 2 N (k+1) from spec_lap k 2 (by decide),
      csc_two hN _ hk.le]
    simp only [lap,T,green,u,Nat.cast_succ]
    ring
  rw [← e,spec,sum_erase_eq_sub (mem_range.mpr hN)]
  have eq (d : ℕ) : wave N d r = cos (2*π*r*d/N) := by
    unfold wave ang
    congr 1
    ring
  simp [eq,ang]

/-- Strict ordering on frequency classes, allowing equality under reflection. -/
theorem order (hN : 0 < N) {r s : ℕ} (hr : r ≤ N) (hs : s ≤ N) :
    T N r ≤ T N s ↔ u N s ≤ u N r := by
  have hn : (0:ℝ) < N := by positivity
  have h1 : 0 ≤ u N r := mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hr))
  have h2 : 0 ≤ u N s := mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hs))
  unfold T
  rw [div_le_div_iff_of_pos_right (by positivity)]
  constructor
  · intro h
    by_contra! e
    nlinarith [mul_pos (sub_pos.mpr e) (show 0 < u N r + u N s + 2 by positivity)]
  · intro h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ u N r + u N s + 2 by positivity)]

theorem minimum (hN : 0 < N) (r : ℕ) (hr : r ≤ N) :
    T N (N/2) ≤ T N r := by
  rw [order hN (by omega) hr]
  unfold u
  by_cases e : r ≤ N/2
  · have h : (r:ℝ) ≤ ↑(N/2 : ℕ) := by exact_mod_cast e
    have z : (r:ℝ) + ↑(N/2 : ℕ) ≤ (N:ℝ) := by exact_mod_cast (show r + N/2 ≤ N by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr z)]
  · have h : (↑(N/2 : ℕ) : ℝ) ≤ r := by exact_mod_cast (show N/2 ≤ r by omega)
    have z : (N:ℝ) ≤ (r:ℝ) + ↑(N/2 : ℕ) := by exact_mod_cast (show N ≤ r + N/2 by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr z)]

theorem equal_minimum (hN : 0 < N) (r : ℕ) (hr : r ≤ N) :
    T N r = T N (N/2) ↔ r = N/2 ∨ r = N - N/2 := by
  have hm : N/2 ≤ N := by omega
  rw [le_antisymm_iff,order hN hr hm,order hN hm hr,← le_antisymm_iff]
  unfold u
  have hcast : (↑(N-N/2 : ℕ) : ℝ) = (N:ℝ) - ↑(N/2 : ℕ) := Nat.cast_sub hm
  constructor
  · intro h
    have z : ((r:ℝ)-↑(N/2 : ℕ))*((r:ℝ)-↑(N-N/2 : ℕ)) = 0 := by
      rw [hcast]
      linear_combination h
    rcases mul_eq_zero.mp z with e|e
    · left
      exact_mod_cast sub_eq_zero.mp e
    · right
      exact_mod_cast sub_eq_zero.mp e
  · rintro (rfl|rfl)
    · rfl
    · rw [hcast]
      ring

end
end OFDMISAC.Paper3.Phase

#print axioms OFDMISAC.Paper3.Phase.csc_two
#print axioms OFDMISAC.Paper3.Phase.csc_four
#print axioms OFDMISAC.Paper3.Phase.minimum
#print axioms OFDMISAC.Paper3.Phase.equal_minimum
