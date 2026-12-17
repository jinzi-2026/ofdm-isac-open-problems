import WaveDirections
import Mathlib.Tactic.FinCases

/-! # Positive curvature at plain IDFT for N = 6 and 7
The spectral margin is at least 2 in both dimensions, except for the
zero frequency. It is uniformly positive on the mean-zero subspace. -/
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

variable [NeZero N]

theorem low_symbol (hn : N = 6 ∨ N = 7) (r : Fin N) (hr : r.val = 2)
    (q : Fin N) (hq : q ≠ 0) : 2 ≤ symbol r q := by
  rcases hn with rfl|rfl
  · have er : r = (2 : Fin 6) := Fin.ext hr
    subst r
    fin_cases q <;> norm_num [symbol,T,u,Fin.val_add,Fin.val_sub] at *
  · have er : r = (2 : Fin 7) := Fin.ext hr
    subst r
    fin_cases q <;> norm_num [symbol,T,u,Fin.val_add,Fin.val_sub] at *

theorem plain_positive (hn : N = 6 ∨ N = 7) (r : Fin N) (hr : r.val = 2)
    (v : Fin N → ℝ) (hz : ∑ i, v i = 0) (hv : v ≠ 0) : 0 < curvature r v := by
  have pos : (0:ℝ) < N := by exact_mod_cast (NeZero.pos N)
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have ht : 0 < ∑ j, v j ^ 2 := sum_pos' (fun j _ => sq_nonneg _)
    ⟨i,mem_univ i,sq_pos_of_ne_zero hi⟩
  have aux : 2 * (N * ∑ i, v i ^ 2) ≤ ∑ q, symbol r q * mass v q := by
    rw [← total_mass v,mul_sum]
    refine sum_le_sum fun q _ => ?_
    by_cases h : q = 0
    · rw [h,zero_mass,hz]
      simp
    refine mul_le_mul_of_nonneg_right (low_symbol hn r hr q h) ?_
    rw [mass_sq]
    positivity
  rw [curvature_spectral]
  exact div_pos (mul_pos (by norm_num) (lt_of_lt_of_le (by positivity) aux)) (by positivity)

end
end OFDMISAC.Paper3.Wave

#print axioms OFDMISAC.Paper3.Wave.low_symbol
#print axioms OFDMISAC.Paper3.Wave.plain_positive
