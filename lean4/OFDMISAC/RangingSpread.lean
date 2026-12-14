import RangingTarget
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # One target and arbitrary nonnegative power profiles

The weighted variance is positive exactly when two different bins carry
power. This criterion will be used for every word, without truncation.
-/

namespace OFDMISAC.Paper2.Ranging
open Finset Matrix
open scoped Matrix
noncomputable section

variable {N : ℕ}

def TwoBins (w : Fin N → ℝ) := ∃ i j, i ≠ j ∧ 0 < w i ∧ 0 < w j

def mass (w : Fin N → ℝ) := ∑ i, w i

def first (w : Fin N → ℝ) := ∑ i, w i * grid i

def second (w : Fin N → ℝ) := ∑ i, w i * grid i ^ 2

def spread (w : Fin N → ℝ) := second w - first w ^ 2 / mass w

lemma grid_inj : Function.Injective (@grid N) := by
  intro i j h
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by have := i.isLt; omega)
  apply Fin.ext
  exact_mod_cast (div_left_inj' hn).mp h

lemma mass_pos {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (ht : TwoBins w) :
    0 < mass w := by
  obtain ⟨i,_,_,hi,_⟩ := ht
  exact hi.trans_le (single_le_sum (fun j _ => hw j) (mem_univ i))

lemma centered (w : Fin N → ℝ) (c : ℝ) :
    ∑ i, w i * (grid i - c)^2 = second w - 2*c * first w + c^2 * mass w := by
  unfold second first mass
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem spread_centered (w : Fin N → ℝ) (h : 0 < mass w) :
    spread w = ∑ i, w i * (grid i - first w / mass w)^2 := by
  rw [centered, spread]
  field_simp
  ring

theorem spread_pairwise (w : Fin N → ℝ) (h : 0 < mass w) :
    spread w = (∑ i, ∑ j, w i * w j * (grid i - grid j)^2) / (2 * mass w) := by
  have he (i : Fin N) :
      ∑ j, w i * w j * (grid i - grid j)^2 =
        w i * second w - 2 * first w * (w i * grid i) + mass w * (w i * grid i^2) := by
    rw [show _ = w i * ∑ j, w j * (grid j - grid i)^2 from
      (show (∑ j, w i * w j * (grid i - grid j)^2) = _ by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring)]
    rw [centered]
    ring
  simp_rw [he]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ← mul_sum]
  change spread w = (mass w * second w - 2 * first w * first w + mass w * second w) / _
  unfold spread
  field_simp
  ring

lemma spread_le (w : Fin N → ℝ) (h : 0 < mass w) (c : ℝ) :
    spread w ≤ ∑ i, w i * (grid i - c)^2 := by
  rw [centered, spread]
  have hh := sq_nonneg (first w - c * mass w)
  have he : 2*c * first w - c^2 * mass w ≤ first w ^ 2 / mass w := by
    rw [le_div_iff₀ h]
    nlinarith
  linarith

lemma spread_pos {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (ht : TwoBins w) :
    0 < spread w := by
  rw [spread_pairwise w (mass_pos hw ht)]
  apply div_pos _ (mul_pos (by norm_num) (mass_pos hw ht))
  obtain ⟨i,j,hij,h1,h2⟩ := ht
  have hn (a b : Fin N) : 0 ≤ w a * w b * (grid a - grid b)^2 :=
    mul_nonneg (mul_nonneg (hw _) (hw _)) (sq_nonneg _)
  have he := sub_ne_zero.mpr (grid_inj.ne hij)
  exact (mul_pos (mul_pos h1 h2) (sq_pos_of_ne_zero he)).trans_le
    ((single_le_sum (fun k _ => hn i k) (mem_univ j)).trans
      (single_le_sum (fun a _ => sum_nonneg fun b _ => hn a b) (mem_univ i)))

theorem spread_criterion (w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 < mass w ∧ 0 < spread w ↔ TwoBins w := by
  refine ⟨fun ⟨hm,hd⟩ => ?_, fun ht => ⟨mass_pos hw ht,spread_pos hw ht⟩⟩
  by_contra h
  rw [spread_pairwise w hm] at hd
  have e (i j : Fin N) : w i * w j * (grid i - grid j)^2 = 0 := by
    by_cases hij : i = j
    · simp [hij]
    by_cases hi : 0 < w i
    · have hj : w j = 0 := le_antisymm
        (le_of_not_gt fun hj => h ⟨i,j,hij,hi,hj⟩) (hw j)
      simp [hj]
    simp [le_antisymm (le_of_not_gt hi) (hw i)]
  simp [e] at hd

lemma scale_spread (c : ℝ) (hc : 0 < c) (w : Fin N → ℝ) :
    spread (fun i => c * w i) = c * spread w := by
  have hm : mass (fun i => c * w i) = c * mass w := by simp only [mass, mul_sum]
  have hf : first (fun i => c * w i) = c * first w := by simp only [first, mul_sum, mul_assoc]
  have hs : second (fun i => c * w i) = c * second w := by simp only [second, mul_sum, mul_assoc]
  rw [spread, hm, hf, hs, spread, mul_pow, mul_sub, ← mul_div_assoc]
  by_cases h : mass w = 0
  · simp [h]
  field_simp

end
end OFDMISAC.Paper2.Ranging

#print axioms OFDMISAC.Paper2.Ranging.spread_centered
#print axioms OFDMISAC.Paper2.Ranging.spread_pairwise
#print axioms OFDMISAC.Paper2.Ranging.spread_criterion
#print axioms OFDMISAC.Paper2.Ranging.scale_spread
