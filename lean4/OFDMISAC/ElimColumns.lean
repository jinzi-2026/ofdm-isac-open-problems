import FourierOrbit

/-! # The actual column energies in the first Hoeffding polynomial -/
namespace OFDMISAC.Paper3.Elimination
open Finset
open OFDMISAC.Paper1 OFDMISAC.Paper1.Fourier
noncomputable section
variable {N : ℕ}
abbrev Transform (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

def alpha (U : Transform N) (i : Fin N) :=
  2 * (N:ℝ) * ∑ k, ‖(truncated N * U) k i‖^4

def peak (N : ℕ) : ℝ := (2 * (N:ℝ)^2 + 1) / (3 * (N:ℝ))
def loss (U : Transform N) : ℝ := peak N - 2 * fourth N U

lemma total (U : Transform N) : ∑ i, alpha U i = (N:ℝ) * (peak N - loss U) := by
  simp only [alpha,← mul_sum,loss,fourth]
  ring

theorem loss_criterion (hn : 2 ≤ N) (U : Transform N) (hu : IsUnitaryMatrix N U) :
    0 ≤ loss U ∧ (loss U = 0 ↔ Orbit U) := by
  obtain ⟨bound,he⟩ := sharp_bound_and_orbit hn U hu
  have e : peak N = 2 * ((2 * (N:ℝ)^2 + 1) / (6 * (N:ℝ))) := by
    have h : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    unfold peak
    field_simp
    ring
  rw [loss,e,← he]
  exact ⟨by linarith,by constructor <;> intro h <;> linarith⟩

lemma alpha_lags (hn : 2 ≤ N) (U : Transform N) (i : Fin N) :
    alpha U i = ‖aperiodicACF N (matEntry N U i.val) 0‖^2 +
      ∑ t ∈ Icc 1 (N-1), 2 * ‖aperiodicACF N (matEntry N U i.val) t‖^2 := by
  have hn' : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have e : (∑ k, ‖(truncated N * U) k i‖ ^ 4) =
      ∑ k, ‖transform N (matEntry N U i.val) k‖ ^ 4 := by
    refine sum_congr rfl fun k _ => ?_
    simp [transform, Matrix.mul_apply, matEntry, i.isLt]
  rw [alpha,e,column_fourth_eq (by omega)]
  field_simp

theorem orbit_columns (hn : 2 ≤ N) (U : Transform N) (hu : Orbit U) (i : Fin N) :
    alpha U i = peak N := by
  obtain ⟨p,hp⟩ := orbit_lags U hu
  have e (j : Fin N) : alpha U j = alpha U i := by
    rw [alpha_lags hn,alpha_lags hn]
    simp_rw [hp j,hp i]
    rw [L1_3_idft_aperiodic_acf_norm_sq N (by omega) _ 0 (p j).isLt (by omega),
      L1_3_idft_aperiodic_acf_norm_sq N (by omega) _ 0 (p i).isLt (by omega)]
    congr 1
    refine sum_congr rfl fun t ht => ?_
    have ht' := (mem_Icc.mp ht).2
    rw [L1_3_idft_aperiodic_acf_norm_sq N (by omega) _ _ (p j).isLt (by omega),
      L1_3_idft_aperiodic_acf_norm_sq N (by omega) _ _ (p i).isLt (by omega)]
  have he := total U
  have hl := (loss_criterion hn U (orbit_unitary hn U hu)).2.mpr hu
  rw [sum_congr rfl (fun j _ => e j),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hl,sub_zero] at he
  exact mul_left_cancel₀ (by exact_mod_cast (by omega : N ≠ 0) : (N:ℝ) ≠ 0) he

end
end OFDMISAC.Paper3.Elimination

#print axioms OFDMISAC.Paper3.Elimination.loss_criterion
#print axioms OFDMISAC.Paper3.Elimination.alpha_lags
#print axioms OFDMISAC.Paper3.Elimination.orbit_columns
