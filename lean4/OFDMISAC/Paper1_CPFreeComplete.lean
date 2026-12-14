import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# CP-free OFDM: unitary bounds and IDFT attainment

**Scope.** These are companion results, not a proof of the entire manuscript.
They refer to the CP-free OFDM manuscript and the SOS certificates in this repository.
The main theorem compares the defined EISL functional on unitary matrices for N ≥ 2.
The G = 1 comparison is a separate inequality for N ≥ 3.
-/

namespace OFDMISAC.Paper1

open Finset BigOperators
open scoped Matrix

/-! ## Part I. Refactored All-$N$, All-$L$ Prefix-Sum SOS & 2D Kernel Backbone -/

lemma abs_diff_sum_eq_two_sum_prefix (M : ℕ) (z : ℕ → ℝ) :
    ∑ s ∈ range M, ∑ t ∈ range M, |(t : ℝ) - (s : ℝ)| * z s * z t =
      2 * ∑ r ∈ Ico 1 M, (∑ s ∈ range r, z s) * ((∑ s ∈ range M, z s) - ∑ s ∈ range r, z s) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    simp_rw [sum_range_succ]
    rw [Finset.sum_add_distrib]
    have hdiag : |(m : ℝ) - (m : ℝ)| * z m * z m = 0 := by simp
    rw [hdiag, add_zero]
    have hms : ∑ s ∈ range m, |(m : ℝ) - (s : ℝ)| * z s * z m =
        (∑ s ∈ range m, ((m : ℝ) - (s : ℝ)) * z s) * z m := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsm : (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt (mem_range.mp hs)
      rw [abs_of_nonneg (sub_nonneg.mpr hsm)]
    have hsm' : ∑ t ∈ range m, |(t : ℝ) - (m : ℝ)| * z m * z t =
        (∑ t ∈ range m, ((m : ℝ) - (t : ℝ)) * z t) * z m := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htm : (t : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt (mem_range.mp ht)
      rw [abs_of_nonpos (sub_nonpos.mpr htm)]
      ring
    rw [ih, hms, hsm']
    have hlin : ∑ s ∈ range m, ((m : ℝ) - (s : ℝ)) * z s =
        ∑ r ∈ Ico 1 (m + 1), ∑ s ∈ range r, z s := by
      clear ih hdiag hms hsm'
      induction m with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), ← ihk, sum_range_succ]
        have hshift : ∑ s ∈ range k, (((k + 1 : ℕ) : ℝ) - (s : ℝ)) * z s =
            (∑ s ∈ range k, ((k : ℝ) - (s : ℝ)) * z s) + ∑ s ∈ range k, z s := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          push_cast
          ring
        rw [hshift, sum_range_succ]
        push_cast
        ring
    rw [hlin]
    cases m with
    | zero => simp
    | succ k =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
      conv_rhs => rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
      have hsplit :
          ∑ x ∈ Ico 1 (k + 1),
            (∑ s ∈ range x, z s) * (∑ s ∈ range (k + 1), z s + z (k + 1) - ∑ s ∈ range x, z s) =
          (∑ r ∈ Ico 1 (k + 1),
            (∑ s ∈ range r, z s) * (∑ s ∈ range (k + 1), z s - ∑ s ∈ range r, z s)) +
          (∑ r ∈ Ico 1 (k + 1), ∑ s ∈ range r, z s) * z (k + 1) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hsplit]
      ring

lemma two_sum_tri_eq (L : ℕ) (O : ℕ → ℝ) :
    2 * ∑ k ∈ Icc 1 L, O k * (∑ m ∈ Icc 1 k, O m) =
      (∑ k ∈ Icc 1 L, O k) ^ 2 + ∑ k ∈ Icc 1 L, O k ^ 2 := by
  induction L with
  | zero => simp
  | succ l ih =>
    have h1 : Icc 1 (l + 1) = insert (l + 1) (Icc 1 l) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : l + 1 ∉ Icc 1 l := by simp
    rw [h1, sum_insert hnot, sum_insert hnot, sum_insert hnot, mul_add, ih, h1, sum_insert hnot]
    ring

lemma two_sum_pair_sq_eq (L : ℕ) (O : ℕ → ℝ) :
    2 * ∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i + 1) L, (O j - O i) ^ 2 =
      2 * (L : ℝ) * (∑ k ∈ Icc 1 L, O k ^ 2) - 2 * (∑ k ∈ Icc 1 L, O k) ^ 2 := by
  induction L with
  | zero => simp
  | succ l ih =>
    have h1 : Icc 1 (l + 1) = insert (l + 1) (Icc 1 l) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : l + 1 ∉ Icc 1 l := by simp
    rw [h1, sum_insert hnot]
    have hempty : Icc (l + 1 + 1) (l + 1) = ∅ := by
      ext x
      simp
    rw [hempty, sum_empty, zero_add]
    have hinner :
        ∑ i ∈ Icc 1 l, ∑ j ∈ Icc (i + 1) (l + 1), (O j - O i) ^ 2 =
        (∑ i ∈ Icc 1 l, ∑ j ∈ Icc (i + 1) l, (O j - O i) ^ 2) +
        ∑ i ∈ Icc 1 l, (O (l + 1) - O i) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have h2 : Icc (i + 1) (l + 1) = insert (l + 1) (Icc (i + 1) l) := by
        have _ := (mem_Icc.mp hi).2
        ext x
        simp only [mem_Icc, mem_insert]
        omega
      have hnot2 : l + 1 ∉ Icc (i + 1) l := by simp
      rw [h2, sum_insert hnot2, add_comm]
    rw [hinner, mul_add, ih]
    have hexp :
        ∑ i ∈ Icc 1 l, (O (l + 1) - O i) ^ 2 =
        (l : ℝ) * O (l + 1) ^ 2 - 2 * O (l + 1) * (∑ i ∈ Icc 1 l, O i) + ∑ i ∈ Icc 1 l, O i ^ 2 := by
      have h3 : ∑ i ∈ Icc 1 l, (O (l + 1) - O i) ^ 2 =
          ∑ i ∈ Icc 1 l, (O (l + 1) ^ 2 - 2 * O (l + 1) * O i + O i ^ 2) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [h3]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard : ((l + 1 - 1 : ℕ) : ℝ) = (l : ℝ) := by norm_cast
      rw [hcard]
    rw [hexp, sum_insert hnot, sum_insert hnot]
    push_cast
    ring

noncomputable def prefP (N : ℕ) (y : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ range m, (y j - (∑ i ∈ range N, y i) / (N : ℝ))

noncomputable def evenE (N : ℕ) (y : ℕ → ℝ) (m : ℕ) : ℝ :=
  (prefP N y m + prefP N y (N - m)) / 2

noncomputable def oddO (N : ℕ) (y : ℕ → ℝ) (m : ℕ) : ℝ :=
  (prefP N y m - prefP N y (N - m)) / 2

lemma prefP_zero (N : ℕ) (y : ℕ → ℝ) : prefP N y 0 = 0 := by simp [prefP]

lemma prefP_self (N : ℕ) (hN : 1 ≤ N) (y : ℕ → ℝ) : prefP N y N = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  unfold prefP
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hN0]
  ring

lemma prefP_eq_add_EO (N : ℕ) (y : ℕ → ℝ) (m : ℕ) :
    prefP N y m = evenE N y m + oddO N y m := by
  unfold evenE oddO
  ring

lemma prefP_refl_eq_sub_EO (N : ℕ) (y : ℕ → ℝ) (m : ℕ) :
    prefP N y (N - m) = evenE N y m - oddO N y m := by
  unfold evenE oddO
  ring

lemma evenE_refl (N : ℕ) (y : ℕ → ℝ) (m : ℕ) (hm : m ≤ N) :
    evenE N y (N - m) = evenE N y m := by
  unfold evenE
  rw [Nat.sub_sub_self hm]
  ring

lemma oddO_refl (N : ℕ) (y : ℕ → ℝ) (m : ℕ) (hm : m ≤ N) :
    oddO N y (N - m) = -oddO N y m := by
  unfold oddO
  rw [Nat.sub_sub_self hm]
  ring

noncomputable def dLag (N k m : ℕ) : ℝ :=
  2 * ((N : ℝ) - (k : ℝ)) / (N : ℝ) *
    ((if k ≤ m then (1 : ℝ) else 0) + (if m ≤ N - 1 - k then (1 : ℝ) else 0)) -
  2 * ((N : ℝ) - (k : ℝ)) ^ 2 / (N : ℝ) ^ 2

noncomputable def PLag (N k : ℕ) (x : ℕ → ℝ) : ℝ :=
  (∑ m ∈ range N, dLag N k m * x m ^ 2) * (∑ n ∈ range N, x n ^ 2) -
    2 * (∑ s ∈ range (N - k), x (s + k) * x s) ^ 2

noncomputable def QQuadLag (N k : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ s ∈ range (N - k), ∑ t ∈ Ico (s + 1) (N - k),
    (2 * (((t : ℝ) - (s : ℝ)) / (N : ℝ)) * (x (s + k) * x (t + k) - x s * x t) ^ 2 +
     2 * (1 - ((t : ℝ) - (s : ℝ)) / (N : ℝ)) * (x (s + k) * x t - x s * x (t + k)) ^ 2)

lemma QQuadLag_nonneg (N k : ℕ) (_hk : 1 ≤ k) (hkN : k < N) (x : ℕ → ℝ) :
    0 ≤ QQuadLag N k x := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  unfold QQuadLag
  refine Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t ht => ?_
  have hst : s < t := (mem_Ico.mp ht).1
  have htM : t < N - k := (mem_Ico.mp ht).2
  have hts_pos : (0 : ℝ) ≤ (t : ℝ) - (s : ℝ) := by
    have h1 : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.le_of_lt hst
    linarith
  have hts_le : (t : ℝ) - (s : ℝ) ≤ (N : ℝ) := by
    have htN : (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show t ≤ N by omega)
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    linarith
  have h1 : 0 ≤ ((t : ℝ) - (s : ℝ)) / (N : ℝ) := div_nonneg hts_pos hNpos.le
  have h2 : 0 ≤ 1 - ((t : ℝ) - (s : ℝ)) / (N : ℝ) := by
    rw [sub_nonneg, div_le_one hNpos]
    exact hts_le
  positivity

lemma step1_per_lag_residual (N k : ℕ) (hN : 2 ≤ N) (_hk : 1 ≤ k) (hkN : k < N) (x : ℕ → ℝ) :
    let y := fun m => x m ^ 2
    PLag N k x - QQuadLag N k x =
      2 * prefP N y k * prefP N y (N - k) -
      (1 / (N : ℝ)) * ∑ s ∈ range (N - k), ∑ t ∈ range (N - k),
        |(t : ℝ) - (s : ℝ)| * (y (s + k) - y s) * (y (t + k) - y t) := by
  dsimp only
  set y : ℕ → ℝ := fun m => x m ^ 2 with hy_def
  set M : ℕ := N - k with hM_def
  set S : ℝ := ∑ m ∈ range N, y m with hS_def
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  set Ak : ℝ := ∑ s ∈ range M, y (s + k) with hAk_def
  set Bk : ℝ := ∑ s ∈ range M, y s with hBk_def
  have hsum_d : ∑ m ∈ range N, dLag N k m * y m =
      2 * ((N : ℝ) - (k : ℝ)) / (N : ℝ) * (Ak + Bk) -
      2 * ((N : ℝ) - (k : ℝ)) ^ 2 / (N : ℝ) ^ 2 * S := by
    have h1 : ∑ m ∈ range N, (if k ≤ m then (1 : ℝ) else 0) * y m = Ak := by
      simp_rw [ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter]
      have hf : (range N).filter (fun m => k ≤ m) = Ico k N := by
        ext m
        simp only [mem_filter, mem_range, mem_Ico]
        omega
      rw [hf, hAk_def, hM_def, Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun s _ => by rw [add_comm]
    have h2 : ∑ m ∈ range N, (if m ≤ N - 1 - k then (1 : ℝ) else 0) * y m = Bk := by
      simp_rw [ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter]
      have hf : (range N).filter (fun m => m ≤ N - 1 - k) = range M := by
        ext m
        simp only [mem_filter, mem_range]
        omega
      rw [hf, hBk_def]
    unfold dLag
    have hexp : ∑ m ∈ range N,
        (2 * ((N : ℝ) - (k : ℝ)) / (N : ℝ) *
          ((if k ≤ m then (1 : ℝ) else 0) + (if m ≤ N - 1 - k then (1 : ℝ) else 0)) -
         2 * ((N : ℝ) - (k : ℝ)) ^ 2 / (N : ℝ) ^ 2) * y m =
        2 * ((N : ℝ) - (k : ℝ)) / (N : ℝ) *
          ((∑ m ∈ range N, (if k ≤ m then (1 : ℝ) else 0) * y m) +
           (∑ m ∈ range N, (if m ≤ N - 1 - k then (1 : ℝ) else 0) * y m)) -
        2 * ((N : ℝ) - (k : ℝ)) ^ 2 / (N : ℝ) ^ 2 * S := by
      simp only [sub_mul, add_mul, mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hS_def]
    rw [hexp, h1, h2]
  have hAk_P : Ak - ((N : ℝ) - (k : ℝ)) / (N : ℝ) * S = -prefP N y k := by
    have hsplit : S = (∑ j ∈ range k, y j) + Ak := by
      rw [hS_def, hAk_def, hM_def]
      have hadd : k + (N - k) = N := Nat.add_sub_of_le (Nat.le_of_lt hkN)
      conv_lhs => rw [← hadd, Finset.sum_range_add]
      refine congrArg _ (Finset.sum_congr rfl fun s _ => by rw [add_comm])
    unfold prefP
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hS_def, hsplit]
    field_simp [hN0]
    ring
  have hBk_P : Bk - ((N : ℝ) - (k : ℝ)) / (N : ℝ) * S = prefP N y (N - k) := by
    unfold prefP
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hS_def, ← hM_def, ← hBk_def]
    have hcast : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub (Nat.le_of_lt hkN)
    rw [hcast]
    field_simp [hN0]
  have hfirst : (∑ m ∈ range N, dLag N k m * y m) * S - 2 * Ak * Bk =
      2 * prefP N y k * prefP N y (N - k) := by
    rw [hsum_d]
    have hkey :
        (2 * ((N : ℝ) - (k : ℝ)) / (N : ℝ) * (Ak + Bk) -
          2 * ((N : ℝ) - (k : ℝ)) ^ 2 / (N : ℝ) ^ 2 * S) * S - 2 * Ak * Bk =
        -2 * (Ak - ((N : ℝ) - (k : ℝ)) / (N : ℝ) * S) *
          (Bk - ((N : ℝ) - (k : ℝ)) / (N : ℝ) * S) := by ring
    rw [hkey, hAk_P, hBk_P]
    ring
  have hcross :
      2 * (∑ s ∈ range M, x (s + k) * x s) ^ 2 + QQuadLag N k x =
      2 * Ak * Bk +
      (1 / (N : ℝ)) * ∑ s ∈ range M, ∑ t ∈ range M,
        |(t : ℝ) - (s : ℝ)| * (y (s + k) - y s) * (y (t + k) - y t) := by
    have hsq : ∀ (f : ℕ → ℝ),
        (∑ s ∈ range M, f s) ^ 2 =
        (∑ s ∈ range M, f s ^ 2) + 2 * ∑ s ∈ range M, ∑ t ∈ Ico (s + 1) M, f s * f t := by
      intro f
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have hpart : ∀ s ∈ range M,
          ∑ t ∈ range M, f s * f t =
          (∑ t ∈ range s, f s * f t) + f s * f s + ∑ t ∈ Ico (s + 1) M, f s * f t := by
        intro s hs
        rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt (mem_range.mp hs)), sum_range_succ]
      rw [Finset.sum_congr rfl hpart]
      simp only [Finset.sum_add_distrib]
      have hsym : ∑ s ∈ range M, ∑ t ∈ range s, f s * f t =
          ∑ s ∈ range M, ∑ t ∈ Ico (s + 1) M, f s * f t := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro ⟨s, t⟩ hp
          simp only [mem_sigma, mem_range, mem_Ico] at hp ⊢
          omega
        · intro ⟨s1, t1⟩ _ ⟨s2, t2⟩ _ h
          simp only [Sigma.mk.inj_iff] at h
          rcases h with ⟨rfl, h2⟩
          cases eq_of_heq h2
          rfl
        · intro ⟨s, t⟩ hp
          simp only [mem_sigma, mem_range, mem_Ico] at hp ⊢
          exact ⟨⟨t, s⟩, by dsimp only; omega, rfl⟩
        · intro ⟨s, t⟩ _
          ring
      rw [hsym]
      have hdiag : ∑ s ∈ range M, f s * f s = ∑ s ∈ range M, f s ^ 2 :=
        Finset.sum_congr rfl fun s _ => (sq (f s)).symm
      rw [hdiag]
      simp_rw [← Finset.mul_sum]
      linarith
    have hsym_dbl : ∀ (g : ℕ → ℕ → ℝ), (∀ s, g s s = 0) → (∀ s t, g t s = g s t) →
        ∑ s ∈ range M, ∑ t ∈ range M, g s t =
        2 * ∑ s ∈ range M, ∑ t ∈ Ico (s + 1) M, g s t := by
      intro g h0 hsym
      have hpart : ∀ s ∈ range M,
          ∑ t ∈ range M, g s t =
          (∑ t ∈ range s, g s t) + g s s + ∑ t ∈ Ico (s + 1) M, g s t := by
        intro s hs
        rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt (mem_range.mp hs)), sum_range_succ]
      rw [Finset.sum_congr rfl hpart]
      simp only [h0, add_zero, Finset.sum_add_distrib]
      have hlow : ∑ s ∈ range M, ∑ t ∈ range s, g s t =
          ∑ s ∈ range M, ∑ t ∈ Ico (s + 1) M, g s t := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro ⟨s, t⟩ hp
          simp only [mem_sigma, mem_range, mem_Ico] at hp ⊢
          omega
        · intro ⟨s1, t1⟩ _ ⟨s2, t2⟩ _ h
          simp only [Sigma.mk.inj_iff] at h
          rcases h with ⟨rfl, h2⟩
          cases eq_of_heq h2
          rfl
        · intro ⟨s, t⟩ hp
          simp only [mem_sigma, mem_range, mem_Ico] at hp ⊢
          exact ⟨⟨t, s⟩, by dsimp only; omega, rfl⟩
        · intro ⟨s, t⟩ _
          exact hsym t s
      rw [hlow]
      linarith
    rw [hsq (fun s => x (s + k) * x s)]
    unfold QQuadLag
    rw [← hM_def]
    have hRHS_abs :
        ∑ s ∈ range M, ∑ t ∈ range M, |(t : ℝ) - (s : ℝ)| * (y (s + k) - y s) * (y (t + k) - y t) =
        2 * ∑ s ∈ range M, ∑ t ∈ Ico (s + 1) M,
          ((t : ℝ) - (s : ℝ)) * (y (s + k) - y s) * (y (t + k) - y t) := by
      rw [hsym_dbl (fun s t => |(t : ℝ) - (s : ℝ)| * (y (s + k) - y s) * (y (t + k) - y t))
        (fun _ => by simp)
        (fun s t => by
          rw [abs_sub_comm]
          ring)]
      congr 1
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t ht => ?_
      have hst : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.le_of_lt (mem_Ico.mp ht).1
      rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    rw [hRHS_abs]
    have hAkBk : 2 * Ak * Bk =
        2 * (∑ s ∈ range M, y (s + k) * y s) +
        2 * ∑ s ∈ range M, ∑ t ∈ Ico (s + 1) M, (y (s + k) * y t + y s * y (t + k)) := by
      have hprod : Ak * Bk =
          (∑ s ∈ range M, y (s + k) * y s) +
          ∑ s ∈ range M, ∑ t ∈ Ico (s + 1) M, (y (s + k) * y t + y s * y (t + k)) := by
        rw [hAk_def, hBk_def, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        have hpart : ∀ s ∈ range M,
            ∑ t ∈ range M, y (s + k) * y t =
            (∑ t ∈ range s, y (s + k) * y t) + y (s + k) * y s + ∑ t ∈ Ico (s + 1) M, y (s + k) * y t := by
          intro s hs
          rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt (mem_range.mp hs)), sum_range_succ]
        rw [Finset.sum_congr rfl hpart]
        simp only [Finset.sum_add_distrib]
        have hlow : ∑ s ∈ range M, ∑ t ∈ range s, y (s + k) * y t =
            ∑ s ∈ range M, ∑ t ∈ Ico (s + 1) M, y s * y (t + k) := by
          rw [Finset.sum_sigma', Finset.sum_sigma']
          refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
          · intro ⟨s, t⟩ hp
            simp only [mem_sigma, mem_range, mem_Ico] at hp ⊢
            omega
          · intro ⟨s1, t1⟩ _ ⟨s2, t2⟩ _ h
            simp only [Sigma.mk.inj_iff] at h
            rcases h with ⟨rfl, h2⟩
            cases eq_of_heq h2
            rfl
          · intro ⟨s, t⟩ hp
            simp only [mem_sigma, mem_range, mem_Ico] at hp ⊢
            exact ⟨⟨t, s⟩, by dsimp only; omega, rfl⟩
          · intro ⟨s, t⟩ _
            ring
        rw [hlow]
        have hcomb :
            (∑ s ∈ range M, ∑ t ∈ Ico (s + 1) M, y s * y (t + k)) +
            (∑ s ∈ range M, ∑ t ∈ Ico (s + 1) M, y (s + k) * y t) =
            ∑ s ∈ range M, ∑ t ∈ Ico (s + 1) M, (y (s + k) * y t + y s * y (t + k)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => by ring
        linarith
      linarith
    rw [hAkBk]
    have hdiag_eq : ∑ s ∈ range M, (x (s + k) * x s) ^ 2 = ∑ s ∈ range M, y (s + k) * y s :=
      Finset.sum_congr rfl fun _ _ => by
        simp only [hy_def]
        ring
    rw [hdiag_eq]
    have htri :
        4 * (∑ s ∈ range M, ∑ t ∈ Ico (s + 1) M, (x (s + k) * x s) * (x (t + k) * x t)) +
        (∑ s ∈ range M, ∑ t ∈ Ico (s + 1) M,
          (2 * (((t : ℝ) - (s : ℝ)) / (N : ℝ)) * (x (s + k) * x (t + k) - x s * x t) ^ 2 +
           2 * (1 - ((t : ℝ) - (s : ℝ)) / (N : ℝ)) * (x (s + k) * x t - x s * x (t + k)) ^ 2)) =
        2 * (∑ s ∈ range M, ∑ t ∈ Ico (s + 1) M, (y (s + k) * y t + y s * y (t + k))) +
        (1 / (N : ℝ)) * (2 * ∑ s ∈ range M, ∑ t ∈ Ico (s + 1) M,
          ((t : ℝ) - (s : ℝ)) * (y (s + k) - y s) * (y (t + k) - y t)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      simp only [hy_def]
      field_simp [hN0]
      ring
    linarith
  unfold PLag
  rw [← hM_def, ← hS_def]
  linarith

lemma step2_U_telescope (N k : ℕ) (hk : 1 ≤ k) (hkN : k < N) (y : ℕ → ℝ) :
    ∑ r ∈ Ico 1 (N - k), (prefP N y (r + k) - prefP N y r) =
      -2 * ∑ m ∈ Icc 1 k, oddO N y m := by
  rw [Finset.sum_sub_distrib]
  have hshift : ∑ r ∈ Ico 1 (N - k), prefP N y (r + k) = ∑ s ∈ Ico (1 + k) N, prefP N y s := by
    refine Finset.sum_bij (fun r _ => r + k) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [mem_Ico] at hr ⊢
      omega
    · intro r1 _ r2 _ h
      omega
    · intro s hs
      simp only [mem_Ico] at hs ⊢
      exact ⟨s - k, by omega, by omega⟩
    · intro _ _
      rfl
  rw [hshift]
  have h1 : (∑ s ∈ Ico 1 (1 + k), prefP N y s) + ∑ s ∈ Ico (1 + k) N, prefP N y s =
      ∑ s ∈ Ico 1 N, prefP N y s :=
    Finset.sum_Ico_consecutive _ (by omega) (by omega)
  have h2 : (∑ s ∈ Ico 1 (N - k), prefP N y s) + ∑ s ∈ Ico (N - k) N, prefP N y s =
      ∑ s ∈ Ico 1 N, prefP N y s :=
    Finset.sum_Ico_consecutive _ (by omega) (by omega)
  have hdiff : (∑ s ∈ Ico (1 + k) N, prefP N y s) - ∑ s ∈ Ico 1 (N - k), prefP N y s =
      (∑ s ∈ Ico (N - k) N, prefP N y s) - ∑ s ∈ Ico 1 (1 + k), prefP N y s := by linarith
  rw [hdiff]
  have hrefl : ∑ s ∈ Ico (N - k) N, prefP N y s = ∑ m ∈ Icc 1 k, prefP N y (N - m) := by
    refine Finset.sum_bij (fun s _ => N - s) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [mem_Ico, mem_Icc] at hs ⊢
      omega
    · intro s1 hs1 s2 hs2 h
      simp only [mem_Ico] at hs1 hs2
      omega
    · intro m hm
      simp only [mem_Ico, mem_Icc] at hm ⊢
      exact ⟨N - m, by omega, by omega⟩
    · intro s hs
      simp only [mem_Ico] at hs
      rw [Nat.sub_sub_self (Nat.le_of_lt hs.2)]
  have hlow : ∑ s ∈ Ico 1 (1 + k), prefP N y s = ∑ m ∈ Icc 1 k, prefP N y m := by
    refine congrArg (fun S => ∑ s ∈ S, prefP N y s) ?_
    ext s
    simp only [mem_Ico, mem_Icc]
    omega
  rw [hrefl, hlow, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold oddO
  ring

lemma step2_EO_cross_zero (N k : ℕ) (_hk : 1 ≤ k) (hkN : k < N) (y : ℕ → ℝ) :
    ∑ r ∈ Ico 1 (N - k),
      (evenE N y (r + k) - evenE N y r) * (oddO N y (r + k) - oddO N y r) = 0 := by
  set S : ℝ := ∑ r ∈ Ico 1 (N - k),
      (evenE N y (r + k) - evenE N y r) * (oddO N y (r + k) - oddO N y r)
  have hrev : S = -S := by
    have hbij : S = ∑ r ∈ Ico 1 (N - k),
        (evenE N y ((N - k - r) + k) - evenE N y (N - k - r)) *
        (oddO N y ((N - k - r) + k) - oddO N y (N - k - r)) := by
      refine Finset.sum_bij (fun r _ => N - k - r) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [mem_Ico] at hr ⊢
        omega
      · intro r1 hr1 r2 hr2 h
        simp only [mem_Ico] at hr1 hr2
        omega
      · intro s hs
        simp only [mem_Ico] at hs ⊢
        exact ⟨N - k - s, by omega, by omega⟩
      · intro r hr
        simp only [mem_Ico] at hr
        have hsub : N - k - (N - k - r) = r := by omega
        rw [hsub]
    have hterm : ∑ r ∈ Ico 1 (N - k),
        (evenE N y ((N - k - r) + k) - evenE N y (N - k - r)) *
        (oddO N y ((N - k - r) + k) - oddO N y (N - k - r)) = -S := by
      dsimp only [S]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [mem_Ico] at hr
      have h1 : (N - k - r) + k = N - r := by omega
      have h2 : N - k - r = N - (r + k) := by omega
      rw [h1, h2, evenE_refl N y r (by omega), evenE_refl N y (r + k) (by omega),
        oddO_refl N y r (by omega), oddO_refl N y (r + k) (by omega)]
      ring
    exact hbij.trans hterm
  linarith

lemma step2_per_lag_EO_split (N k : ℕ) (hN : 2 ≤ N) (hk : 1 ≤ k) (hkN : k < N) (x : ℕ → ℝ) :
    let y := fun m => x m ^ 2
    (N : ℝ) * (PLag N k x - QQuadLag N k x) =
      (2 * ∑ r ∈ Ico 1 (N - k), (evenE N y (r + k) - evenE N y r) ^ 2 +
        2 * ((k : ℝ) + 1) * evenE N y k ^ 2) +
      (2 * ∑ r ∈ Ico 1 (N - k), (oddO N y (r + k) - oddO N y r) ^ 2 +
        8 * oddO N y k * (∑ m ∈ Icc 1 k, oddO N y m) -
        2 * ((k : ℝ) + 1) * oddO N y k ^ 2) := by
  dsimp only
  set y : ℕ → ℝ := fun m => x m ^ 2 with hy_def
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [step1_per_lag_residual N k hN hk hkN x]
  have hmulN :
      (N : ℝ) * (2 * prefP N y k * prefP N y (N - k) -
        (1 / (N : ℝ)) * ∑ s ∈ range (N - k), ∑ t ∈ range (N - k),
          |(t : ℝ) - (s : ℝ)| * (y (s + k) - y s) * (y (t + k) - y t)) =
      2 * (N : ℝ) * prefP N y k * prefP N y (N - k) -
        ∑ s ∈ range (N - k), ∑ t ∈ range (N - k),
          |(t : ℝ) - (s : ℝ)| * (y (s + k) - y s) * (y (t + k) - y t) := by
    field_simp [hN0]
  rw [hmulN, abs_diff_sum_eq_two_sum_prefix (N - k) (fun s => y (s + k) - y s)]
  have hZ : ∀ r ≤ N - k, ∑ s ∈ range r, (y (s + k) - y s) =
      prefP N y (r + k) - prefP N y k - prefP N y r := by
    intro r _
    unfold prefP
    have hsplit : ∑ j ∈ range (r + k), (y j - (∑ i ∈ range N, y i) / (N : ℝ)) =
        (∑ j ∈ range k, (y j - (∑ i ∈ range N, y i) / (N : ℝ))) +
        ∑ s ∈ range r, (y (s + k) - (∑ i ∈ range N, y i) / (N : ℝ)) := by
      rw [add_comm r k, Finset.sum_range_add]
      refine congrArg _ (Finset.sum_congr rfl fun s _ => by rw [add_comm])
    rw [hsplit]
    have hsub : ∑ s ∈ range r, (y (s + k) - y s) =
        (∑ s ∈ range r, (y (s + k) - (∑ i ∈ range N, y i) / (N : ℝ))) -
        ∑ s ∈ range r, (y s - (∑ i ∈ range N, y i) / (N : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    linarith
  have hZM : ∑ s ∈ range (N - k), (y (s + k) - y s) = -prefP N y k - prefP N y (N - k) := by
    rw [hZ (N - k) le_rfl]
    have hNk : N - k + k = N := Nat.sub_add_cancel (Nat.le_of_lt hkN)
    rw [hNk, prefP_self N (by omega) y]
    ring
  have hsum_Z :
      2 * ∑ r ∈ Ico 1 (N - k),
        (∑ s ∈ range r, (y (s + k) - y s)) *
        ((∑ s ∈ range (N - k), (y (s + k) - y s)) - ∑ s ∈ range r, (y (s + k) - y s)) =
      2 * ∑ r ∈ Ico 1 (N - k),
        (prefP N y (r + k) - prefP N y r - prefP N y k) *
        (-prefP N y (N - k) - (prefP N y (r + k) - prefP N y r)) := by
    rw [hZM]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrM : r ≤ N - k := Nat.le_of_lt (mem_Ico.mp hr).2
    rw [hZ r hrM]
    ring
  rw [hsum_Z]
  set U : ℝ := ∑ r ∈ Ico 1 (N - k), (prefP N y (r + k) - prefP N y r) with hU_def
  set V : ℝ := ∑ r ∈ Ico 1 (N - k), (prefP N y (r + k) - prefP N y r) ^ 2 with hV_def
  have hexp_UV :
      2 * ∑ r ∈ Ico 1 (N - k),
        (prefP N y (r + k) - prefP N y r - prefP N y k) *
        (-prefP N y (N - k) - (prefP N y (r + k) - prefP N y r)) =
      -2 * V + 2 * (prefP N y k - prefP N y (N - k)) * U +
        2 * ((N : ℝ) - (k : ℝ) - 1) * prefP N y k * prefP N y (N - k) := by
    have hcard : ((Ico 1 (N - k)).card : ℝ) = (N : ℝ) - (k : ℝ) - 1 := by
      rw [Nat.card_Ico]
      have h1 : 1 ≤ N - k := by omega
      have h2 : k ≤ N := Nat.le_of_lt hkN
      rw [Nat.cast_sub h1, Nat.cast_sub h2]
      norm_num
    have hlin :
        ∑ r ∈ Ico 1 (N - k),
          (prefP N y (r + k) - prefP N y r - prefP N y k) *
          (-prefP N y (N - k) - (prefP N y (r + k) - prefP N y r)) =
        -V + (prefP N y k - prefP N y (N - k)) * U +
          ((Ico 1 (N - k)).card : ℝ) * (prefP N y k * prefP N y (N - k)) := by
      have hpoint :
          ∑ r ∈ Ico 1 (N - k),
            (prefP N y (r + k) - prefP N y r - prefP N y k) *
            (-prefP N y (N - k) - (prefP N y (r + k) - prefP N y r)) =
          ∑ r ∈ Ico 1 (N - k),
            (-(prefP N y (r + k) - prefP N y r) ^ 2 +
              (prefP N y k - prefP N y (N - k)) * (prefP N y (r + k) - prefP N y r) +
              prefP N y k * prefP N y (N - k)) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hpoint]
      simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, ← hU_def, ← hV_def]
      ring
    rw [hlin, hcard]
    ring
  rw [hexp_UV]
  have hU_val : U = -2 * ∑ m ∈ Icc 1 k, oddO N y m := step2_U_telescope N k hk hkN y
  have hV_val : V =
      (∑ r ∈ Ico 1 (N - k), (evenE N y (r + k) - evenE N y r) ^ 2) +
      (∑ r ∈ Ico 1 (N - k), (oddO N y (r + k) - oddO N y r) ^ 2) := by
    have hsplit_sq :
        V = (∑ r ∈ Ico 1 (N - k), (evenE N y (r + k) - evenE N y r) ^ 2) +
          2 * (∑ r ∈ Ico 1 (N - k),
            (evenE N y (r + k) - evenE N y r) * (oddO N y (r + k) - oddO N y r)) +
          (∑ r ∈ Ico 1 (N - k), (oddO N y (r + k) - oddO N y r) ^ 2) := by
      dsimp only [V]
      have hpt :
          ∑ r ∈ Ico 1 (N - k), (prefP N y (r + k) - prefP N y r) ^ 2 =
          ∑ r ∈ Ico 1 (N - k),
            ((evenE N y (r + k) - evenE N y r) ^ 2 +
             2 * ((evenE N y (r + k) - evenE N y r) * (oddO N y (r + k) - oddO N y r)) +
             (oddO N y (r + k) - oddO N y r) ^ 2) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [prefP_eq_add_EO N y (r + k), prefP_eq_add_EO N y r]
        ring
      rw [hpt]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit_sq, step2_EO_cross_zero N k hk hkN y]
    ring
  rw [hU_val, hV_val, prefP_eq_add_EO N y k, prefP_refl_eq_sub_EO N y k]
  ring

noncomputable def PNL (N L : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Icc 1 L, PLag N k x

/-- Exact even/odd prefix decomposition, multiplied by N. -/
theorem prefix_sos (N L : ℕ) (hN : 2 ≤ N) (hLN : L < N) (x : ℕ → ℝ) :
    let y := fun m => x m ^ 2
    let O := oddO N y
    (N : ℝ) * PNL N L x =
      (N : ℝ) * (∑ k ∈ Icc 1 L, QQuadLag N k x) +
      (∑ k ∈ Icc 1 L,
        (2 * ∑ r ∈ Ico 1 (N - k), (evenE N y (r + k) - evenE N y r) ^ 2 +
          2 * ((k : ℝ) + 1) * evenE N y k ^ 2)) +
      (2 * (∑ k ∈ Icc 1 L, ∑ r ∈ (Ico 1 (N - k)).filter (fun r => L < r + k), (O (r + k) - O r) ^ 2) +
        2 * (∑ k ∈ Icc 1 L, O k) ^ 2 +
        2 * ∑ k ∈ Icc 1 L, ((L : ℝ) - (k : ℝ) + 1) * O k ^ 2) := by
  dsimp only
  set y : ℕ → ℝ := fun m => x m ^ 2
  set O : ℕ → ℝ := oddO N y
  have hdecomp :
      (N : ℝ) * PNL N L x =
      (N : ℝ) * (∑ k ∈ Icc 1 L, QQuadLag N k x) +
      (∑ k ∈ Icc 1 L,
        (2 * ∑ r ∈ Ico 1 (N - k), (evenE N y (r + k) - evenE N y r) ^ 2 +
          2 * ((k : ℝ) + 1) * evenE N y k ^ 2)) +
      (∑ k ∈ Icc 1 L,
        (2 * ∑ r ∈ Ico 1 (N - k), (O (r + k) - O r) ^ 2 +
          8 * O k * (∑ m ∈ Icc 1 k, O m) -
          2 * ((k : ℝ) + 1) * O k ^ 2)) := by
    unfold PNL
    rw [Finset.mul_sum, Finset.mul_sum]
    have hstep : ∑ k ∈ Icc 1 L, (N : ℝ) * PLag N k x =
        ∑ k ∈ Icc 1 L, ((N : ℝ) * QQuadLag N k x + (N : ℝ) * (PLag N k x - QQuadLag N k x)) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hstep, Finset.sum_add_distrib]
    have hEO : ∑ k ∈ Icc 1 L, (N : ℝ) * (PLag N k x - QQuadLag N k x) =
        (∑ k ∈ Icc 1 L,
          (2 * ∑ r ∈ Ico 1 (N - k), (evenE N y (r + k) - evenE N y r) ^ 2 +
            2 * ((k : ℝ) + 1) * evenE N y k ^ 2)) +
        (∑ k ∈ Icc 1 L,
          (2 * ∑ r ∈ Ico 1 (N - k), (O (r + k) - O r) ^ 2 +
            8 * O k * (∑ m ∈ Icc 1 k, O m) -
            2 * ((k : ℝ) + 1) * O k ^ 2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := mem_Icc.mp hk
      exact step2_per_lag_EO_split N k hN hk'.1 (by omega) x
    rw [hEO]
    ring
  have hOdd_eq :
      ∑ k ∈ Icc 1 L,
        (2 * ∑ r ∈ Ico 1 (N - k), (O (r + k) - O r) ^ 2 +
          8 * O k * (∑ m ∈ Icc 1 k, O m) -
          2 * ((k : ℝ) + 1) * O k ^ 2) =
      2 * (∑ k ∈ Icc 1 L, ∑ r ∈ (Ico 1 (N - k)).filter (fun r => L < r + k), (O (r + k) - O r) ^ 2) +
      2 * (∑ k ∈ Icc 1 L, O k) ^ 2 +
      2 * ∑ k ∈ Icc 1 L, ((L : ℝ) - (k : ℝ) + 1) * O k ^ 2 := by
    have hsplit_dbl :
        ∑ k ∈ Icc 1 L, ∑ r ∈ Ico 1 (N - k), (O (r + k) - O r) ^ 2 =
        (∑ k ∈ Icc 1 L, ∑ r ∈ (Ico 1 (N - k)).filter (fun r => r + k ≤ L), (O (r + k) - O r) ^ 2) +
        (∑ k ∈ Icc 1 L, ∑ r ∈ (Ico 1 (N - k)).filter (fun r => L < r + k), (O (r + k) - O r) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hpart := (Finset.sum_filter_add_sum_filter_not (Ico 1 (N - k)) (fun r => r + k ≤ L)
        (fun r => (O (r + k) - O r) ^ 2)).symm
      rw [hpart]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r
      simp only [mem_filter, not_le]
    have hbij :
        ∑ k ∈ Icc 1 L, ∑ r ∈ (Ico 1 (N - k)).filter (fun r => r + k ≤ L), (O (r + k) - O r) ^ 2 =
        ∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i + 1) L, (O j - O i) ^ 2 := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.2 + p.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨k, r⟩ hp
        simp only [mem_sigma, mem_Icc, mem_filter, mem_Ico] at hp ⊢
        omega
      · intro ⟨k1, r1⟩ _ ⟨k2, r2⟩ _ h
        simp only [Sigma.mk.inj_iff] at h
        rcases h with ⟨hr, hsum⟩
        have hsum' : r1 + k1 = r2 + k2 := eq_of_heq hsum
        have hk : k1 = k2 := by omega
        subst hr
        subst hk
        rfl
      · intro ⟨i, j⟩ hp
        simp only [mem_sigma, mem_Icc, mem_filter, mem_Ico] at hp ⊢
        refine ⟨⟨j - i, i⟩, by dsimp only; omega, ?_⟩
        refine Sigma.ext rfl (heq_of_eq ?_)
        dsimp only
        omega
      · intro ⟨_, _⟩ _
        rfl
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit_dbl, hbij]
    have htri := two_sum_tri_eq L O
    have hpair := two_sum_pair_sq_eq L O
    have h8 : ∑ k ∈ Icc 1 L, 8 * O k * (∑ m ∈ Icc 1 k, O m) =
        4 * (2 * ∑ k ∈ Icc 1 L, O k * (∑ m ∈ Icc 1 k, O m)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by ring
    have h2k : ∑ k ∈ Icc 1 L, 2 * ((k : ℝ) + 1) * O k ^ 2 =
        2 * (∑ k ∈ Icc 1 L, (k : ℝ) * O k ^ 2) + 2 * (∑ k ∈ Icc 1 L, O k ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    have hLk : 2 * ∑ k ∈ Icc 1 L, ((L : ℝ) - (k : ℝ) + 1) * O k ^ 2 =
        2 * (L : ℝ) * (∑ k ∈ Icc 1 L, O k ^ 2) - 2 * (∑ k ∈ Icc 1 L, (k : ℝ) * O k ^ 2) +
          2 * (∑ k ∈ Icc 1 L, O k ^ 2) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h8, htri, h2k, hLk]
    linarith
  rw [hdecomp, hOdd_eq]

/-- At equality every centered power prefix vanishes, including those beyond L. -/
theorem prefix_all_zero (N L : ℕ) (hN : 2 ≤ N) (hL : 1 ≤ L) (hLN : L < N) (x : ℕ → ℝ) :
    0 ≤ PNL N L x ∧
    (PNL N L x = 0 → ∀ k ≤ N, prefP N (fun m => x m ^ 2) k = 0) := by
  set y : ℕ → ℝ := fun m => x m ^ 2
  set O : ℕ → ℝ := oddO N y
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hQ_nonneg : 0 ≤ (N : ℝ) * ∑ k ∈ Icc 1 L, QQuadLag N k x := by
    apply mul_nonneg hNpos.le
    refine Finset.sum_nonneg fun k hk => ?_
    have hk' := mem_Icc.mp hk
    exact QQuadLag_nonneg N k hk'.1 (by omega) x
  have hdecomp := prefix_sos N L hN hLN x
  dsimp only at hdecomp
  let E := evenE N y
  have epos (k : ℕ) (_ : k ∈ Icc 1 L) :
      0 ≤ 2 * (∑ r ∈ Ico 1 (N - k), (E (r + k) - E r) ^ 2) +
        2 * ((k : ℝ) + 1) * E k ^ 2 := by positivity
  have out (j : ℕ) (_ : j ∈ Icc 1 L) : 0 ≤
      ∑ r ∈ (Ico 1 (N - j)).filter (fun r => L < r + j), (O (r + j) - O r) ^ 2 := by
    positivity
  have hn (j : ℕ) (hj : j ∈ Icc 1 L) : 0 ≤ ((L : ℝ) - (j : ℝ) + 1) * O j ^ 2 := by
    have hjL : (j : ℝ) ≤ (L : ℝ) := by exact_mod_cast (mem_Icc.mp hj).2
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have he := sum_nonneg epos
  have hout := sum_nonneg out
  have ho := sum_nonneg hn
  have hs := sq_nonneg (∑ j ∈ Icc 1 L, O j)
  constructor
  · apply nonneg_of_mul_nonneg_right _ hNpos
    linarith
  intro hz
  rw [hz, mul_zero] at hdecomp
  have hev := (sum_eq_zero_iff_of_nonneg epos).mp (by linarith)
  have hzO := (sum_eq_zero_iff_of_nonneg hn).mp (by linarith)
  have hzOut := (sum_eq_zero_iff_of_nonneg out).mp (by linarith)
  have hone : 1 ∈ Icc 1 L := mem_Icc.mpr ⟨le_rfl,hL⟩
  have hfirst := hev 1 hone
  have dE (r : ℕ) (_ : r ∈ Ico 1 (N-1)) : 0 ≤ (E (r+1) - E r)^2 := sq_nonneg _
  have hE1 : E 1 = 0 := by
    norm_num at hfirst
    nlinarith [sum_nonneg dE]
  have step := (sum_eq_zero_iff_of_nonneg dE).mp (by
    rw [hE1] at hfirst
    norm_num at hfirst
    linarith)
  have hevery (k : ℕ) (ha : 1 ≤ k) (hb : k < N) : E k = 0 ∧ O k = 0 := by
    induction k with
    | zero => omega
    | succ k ih =>
      constructor
      · by_cases hk : k = 0
        · subst k; exact hE1
        have hp := sub_eq_zero.mp (sq_eq_zero_iff.mp (step k (mem_Ico.mpr (by omega))))
        exact hp.trans (ih (by omega) (by omega)).1
      · by_cases hk : k+1 ≤ L
        · have hle : ((k+1 : ℕ) : ℝ) ≤ L := by exact_mod_cast hk
          have hpos : 0 < (L : ℝ) - ((k+1 : ℕ) : ℝ) + 1 := by linarith
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (hzO _ (mem_Icc.mpr ⟨ha,hk⟩))).resolve_left hpos.ne')
        have hmem : k ∈ (Ico 1 (N-1)).filter (fun r => L < r+1) :=
          mem_filter.mpr ⟨mem_Ico.mpr (by omega),by omega⟩
        have ht := (sum_eq_zero_iff_of_nonneg (fun r _ => sq_nonneg (O (r+1) - O r))).mp
          (hzOut 1 hone) k hmem
        exact (sub_eq_zero.mp (sq_eq_zero_iff.mp ht)).trans (ih (by omega) (by omega)).2
  intro k hk
  by_cases h : k = 0
  · rw [h, prefP_zero]
  by_cases h' : k = N
  · rw [h', prefP_self _ (by omega)]
  obtain ⟨he',ho'⟩ := hevery k (by omega) (by omega)
  rw [prefP_eq_add_EO]
  exact (congrArg₂ (· + ·) he' ho').trans (zero_add _)

theorem prefix_rigidity (N L : ℕ) (hN : 2 ≤ N) (_hL1 : 1 ≤ L) (hLN : L < N) (x : ℕ → ℝ) :
    0 ≤ PNL N L x ∧
    (PNL N L x = 0 → ∀ k ∈ Icc 1 L, prefP N (fun m => x m ^ 2) k = 0) := by
  obtain ⟨hp,he⟩ := prefix_all_zero N L hN _hL1 hLN x
  exact ⟨hp,fun h k hk => he h k (le_trans (mem_Icc.mp hk).2 hLN.le)⟩

theorem P_NL_nonneg (N L : ℕ) (hN : 2 ≤ N) (_hL1 : 1 ≤ L) (hLN : L < N) (x : ℕ → ℝ) :
    0 ≤ PNL N L x := by
  exact (prefix_rigidity N L hN _hL1 hLN x).1

lemma sum_dLag_eq (N k : ℕ) (hN : 2 ≤ N) (_hk : 1 ≤ k) (hkN : k < N) :
    ∑ m ∈ range N, dLag N k m = 2 * ((N : ℝ) - (k : ℝ)) ^ 2 / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  unfold dLag
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1 : ∑ m ∈ range N, (if k ≤ m then (1 : ℝ) else 0) = (N : ℝ) - (k : ℝ) := by
    rw [← Finset.sum_filter]
    have hf : (range N).filter (fun m => k ≤ m) = Ico k N := by
      ext m
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    rw [hf, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    exact Nat.cast_sub (Nat.le_of_lt hkN)
  have h2 : ∑ m ∈ range N, (if m ≤ N - 1 - k then (1 : ℝ) else 0) = (N : ℝ) - (k : ℝ) := by
    rw [← Finset.sum_filter]
    have hf : (range N).filter (fun m => m ≤ N - 1 - k) = range (N - k) := by
      ext m
      simp only [mem_filter, mem_range]
      omega
    rw [hf, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact Nat.cast_sub (Nat.le_of_lt hkN)
  rw [h1, h2]
  field_simp [hN0]
  ring

noncomputable def aperiodicACF (N : ℕ) (u : ℕ → ℂ) (t : ℕ) : ℂ :=
  ∑ s ∈ range (N - t), u (s + t) * starRingEnd ℂ (u s)

lemma norm_aperiodicACF_le (N : ℕ) (u : ℕ → ℂ) (t : ℕ) :
    ‖aperiodicACF N u t‖ ≤ ∑ s ∈ range (N - t), ‖u (s + t)‖ * ‖u s‖ := by
  unfold aperiodicACF
  calc ‖∑ s ∈ range (N - t), u (s + t) * starRingEnd ℂ (u s)‖
      ≤ ∑ s ∈ range (N - t), ‖u (s + t) * starRingEnd ℂ (u s)‖ := norm_sum_le _ _
    _ = ∑ s ∈ range (N - t), ‖u (s + t)‖ * ‖u s‖ := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [norm_mul, Complex.norm_conj]

theorem unconditional_unitary_prefix_bound (N L : ℕ) (hN : 2 ≤ N) (hL1 : 1 ≤ L) (hLN : L < N)
    (U : ℕ → ℕ → ℂ)
    (hcol : ∀ j < N, ∑ n ∈ range N, ‖U j n‖ ^ 2 = 1)
    (hrow : ∀ m < N, ∑ j ∈ range N, ‖U j m‖ ^ 2 = 1) :
    ∑ j ∈ range N, ∑ t ∈ Icc 1 L, 2 * ‖aperiodicACF N (U j) t‖ ^ 2 ≤
      (2 / (N : ℝ)) * ∑ t ∈ Icc 1 L, ((N : ℝ) - (t : ℝ)) ^ 2 := by
  have hcol_bound : ∀ j ∈ range N,
      ∑ t ∈ Icc 1 L, 2 * ‖aperiodicACF N (U j) t‖ ^ 2 ≤
      ∑ k ∈ Icc 1 L, ∑ m ∈ range N, dLag N k m * ‖U j m‖ ^ 2 := by
    intro j hj
    have hjN : j < N := mem_range.mp hj
    have htri : ∑ t ∈ Icc 1 L, 2 * ‖aperiodicACF N (U j) t‖ ^ 2 ≤
        ∑ t ∈ Icc 1 L, 2 * (∑ s ∈ range (N - t), ‖U j (s + t)‖ * ‖U j s‖) ^ 2 := by
      refine Finset.sum_le_sum fun t _ => ?_
      have h1 := norm_aperiodicACF_le N (U j) t
      have h2 : 0 ≤ ‖aperiodicACF N (U j) t‖ := norm_nonneg _
      nlinarith
    have hP := P_NL_nonneg N L hN hL1 hLN (fun m => ‖U j m‖)
    unfold PNL PLag at hP
    simp only [hcol j hjN, mul_one, Finset.sum_sub_distrib] at hP
    linarith
  calc ∑ j ∈ range N, ∑ t ∈ Icc 1 L, 2 * ‖aperiodicACF N (U j) t‖ ^ 2
      ≤ ∑ j ∈ range N, ∑ k ∈ Icc 1 L, ∑ m ∈ range N, dLag N k m * ‖U j m‖ ^ 2 :=
        Finset.sum_le_sum hcol_bound
    _ = ∑ k ∈ Icc 1 L, ∑ m ∈ range N, dLag N k m * (∑ j ∈ range N, ‖U j m‖ ^ 2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ k ∈ Icc 1 L, ∑ m ∈ range N, dLag N k m := by
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun m hm => ?_
        rw [hrow m (mem_range.mp hm), mul_one]
    _ = ∑ k ∈ Icc 1 L, 2 * ((N : ℝ) - (k : ℝ)) ^ 2 / (N : ℝ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := mem_Icc.mp hk
        exact sum_dLag_eq N k hN hk'.1 (by omega)
    _ = (2 / (N : ℝ)) * ∑ t ∈ Icc 1 L, ((N : ℝ) - (t : ℝ)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring

lemma abel_summation_Icc (M : ℕ) (K E : ℕ → ℝ) (hKM : K (M + 1) = 0) :
    ∑ t ∈ Icc 1 M, K t * E t =
      ∑ L ∈ Icc 1 M, (K L - K (L + 1)) * (∑ t ∈ Icc 1 L, E t) := by
  induction M generalizing K with
  | zero => simp
  | succ m ih =>
    have h1 : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : m + 1 ∉ Icc 1 m := by simp
    rw [h1, sum_insert hnot, sum_insert hnot, hKM, sub_zero]
    let K' : ℕ → ℝ := fun t => if t ≤ m then K t - K (m + 1) else 0
    have hK'm : K' (m + 1) = 0 := by simp [K']
    have hih := ih K' hK'm
    have hLHS_K' : ∑ t ∈ Icc 1 m, K' t * E t =
        (∑ t ∈ Icc 1 m, K t * E t) - K (m + 1) * (∑ t ∈ Icc 1 m, E t) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htm : t ≤ m := (mem_Icc.mp ht).2
      simp only [K', htm, ↓reduceIte]
      ring
    have hRHS_K' : ∑ L ∈ Icc 1 m, (K' L - K' (L + 1)) * (∑ t ∈ Icc 1 L, E t) =
        ∑ L ∈ Icc 1 m, (K L - K (L + 1)) * (∑ t ∈ Icc 1 L, E t) := by
      refine Finset.sum_congr rfl fun L hL => ?_
      have hLm : L ≤ m := (mem_Icc.mp hL).2
      by_cases hLlt : L < m
      · have hL1 : L + 1 ≤ m := hLlt
        simp only [K', hLm, hL1, ↓reduceIte]
        ring
      · have hLeq : L = m := by omega
        subst hLeq
        have hnot1 : ¬ (L + 1 ≤ L) := by omega
        simp only [K', le_refl, ↓reduceIte, hnot1]
        ring
    rw [hLHS_K', hRHS_K'] at hih
    rw [h1, sum_insert hnot]
    linarith

theorem unconditional_2D_monotone_kernel_bound (N : ℕ) (hN : 2 ≤ N)
    (U : ℕ → ℕ → ℂ)
    (hcol : ∀ j < N, ∑ n ∈ range N, ‖U j n‖ ^ 2 = 1)
    (hrow : ∀ m < N, ∑ j ∈ range N, ‖U j m‖ ^ 2 = 1)
    (K : ℕ → ℝ) (hKN : K N = 0) (hK_anti : ∀ L, 1 ≤ L → L < N → K (L + 1) ≤ K L) :
    ∑ j ∈ range N, (K 0 + ∑ t ∈ Icc 1 (N - 1), 2 * K t * ‖aperiodicACF N (U j) t‖ ^ 2) ≤
      (N : ℝ) * K 0 + (2 / (N : ℝ)) * ∑ t ∈ Icc 1 (N - 1), K t * ((N : ℝ) - (t : ℝ)) ^ 2 := by
  have hNm1 : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
  have hK0 : K (N - 1 + 1) = 0 := by
    rw [hNm1]
    exact hKN
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  apply add_le_add le_rfl
  have hswap :
      ∑ j ∈ range N, ∑ t ∈ Icc 1 (N - 1), 2 * K t * ‖aperiodicACF N (U j) t‖ ^ 2 =
      ∑ t ∈ Icc 1 (N - 1), K t * (∑ j ∈ range N, 2 * ‖aperiodicACF N (U j) t‖ ^ 2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hswap, abel_summation_Icc (N - 1) K (fun t => ∑ j ∈ range N, 2 * ‖aperiodicACF N (U j) t‖ ^ 2) hK0]
  have hRHS_abel :
      (2 / (N : ℝ)) * ∑ t ∈ Icc 1 (N - 1), K t * ((N : ℝ) - (t : ℝ)) ^ 2 =
      ∑ L ∈ Icc 1 (N - 1), (K L - K (L + 1)) *
        ((2 / (N : ℝ)) * ∑ t ∈ Icc 1 L, ((N : ℝ) - (t : ℝ)) ^ 2) := by
    rw [abel_summation_Icc (N - 1) K (fun t => ((N : ℝ) - (t : ℝ)) ^ 2) hK0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hRHS_abel]
  refine Finset.sum_le_sum fun L hL => ?_
  have hL' := mem_Icc.mp hL
  have hdiff : 0 ≤ K L - K (L + 1) := sub_nonneg.mpr (hK_anti L hL'.1 (by omega))
  apply mul_le_mul_of_nonneg_left _ hdiff
  rw [Finset.sum_comm]
  exact unconditional_unitary_prefix_bound N L hN hL'.1 (by omega) U hcol hrow

lemma sum_sub_sq_Icc (N : ℕ) (hN : 2 ≤ N) :
    ∑ t ∈ Icc 1 (N - 1), ((N : ℝ) - (t : ℝ)) ^ 2 =
      (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / 6 := by
  have hrev : ∑ t ∈ Icc 1 (N - 1), ((N : ℝ) - (t : ℝ)) ^ 2 = ∑ s ∈ range N, (s : ℝ) ^ 2 := by
    have h0 : ∑ s ∈ range N, (s : ℝ) ^ 2 = ∑ s ∈ Ico 1 N, (s : ℝ) ^ 2 := by
      have h1 := (Finset.sum_range_add_sum_Ico (fun s => (s : ℝ) ^ 2) (by omega : 1 ≤ N)).symm
      rw [h1]
      simp
    rw [h0]
    refine Finset.sum_bij (fun t _ => N - t) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [mem_Icc, mem_Ico] at ht ⊢
      omega
    · intro t1 ht1 t2 ht2 h
      simp only [mem_Icc] at ht1 ht2
      omega
    · intro s hs
      simp only [mem_Icc, mem_Ico] at hs ⊢
      exact ⟨N - s, by omega, by omega⟩
    · intro t ht
      simp only [mem_Icc] at ht
      have hcast : ((N - t : ℕ) : ℝ) = (N : ℝ) - (t : ℝ) := Nat.cast_sub (by omega)
      rw [hcast]
  rw [hrev]
  clear hrev hN
  induction N with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem unconditional_cp_free_ofdm_l4_bound (N : ℕ) (hN : 2 ≤ N)
    (U : ℕ → ℕ → ℂ)
    (hcol : ∀ j < N, ∑ n ∈ range N, ‖U j n‖ ^ 2 = 1)
    (hrow : ∀ m < N, ∑ j ∈ range N, ‖U j m‖ ^ 2 = 1) :
    (1 / (2 * (N : ℝ))) *
      ∑ j ∈ range N, (‖aperiodicACF N (U j) 0‖ ^ 2 +
        ∑ t ∈ Icc 1 (N - 1), 2 * ‖aperiodicACF N (U j) t‖ ^ 2) ≤
      (2 * (N : ℝ) ^ 2 + 1) / (6 * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hlag0 : ∀ j ∈ range N, ‖aperiodicACF N (U j) 0‖ ^ 2 = 1 := by
    intro j hj
    have hjN : j < N := mem_range.mp hj
    have heq : aperiodicACF N (U j) 0 = ((1 : ℝ) : ℂ) := by
      unfold aperiodicACF
      simp only [Nat.sub_zero, add_zero]
      have hterm : ∑ s ∈ range N, U j s * starRingEnd ℂ (U j s) =
          ((∑ s ∈ range N, ‖U j s‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hterm, hcol j hjN]
    rw [heq]
    norm_num
  let K1 : ℕ → ℝ := fun t => if t < N then 1 else 0
  have hsum_eq :
      ∑ j ∈ range N, (‖aperiodicACF N (U j) 0‖ ^ 2 +
        ∑ t ∈ Icc 1 (N - 1), 2 * ‖aperiodicACF N (U j) t‖ ^ 2) =
      ∑ j ∈ range N, (K1 0 + ∑ t ∈ Icc 1 (N - 1), 2 * K1 t * ‖aperiodicACF N (U j) t‖ ^ 2) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hlag0 j hj]
    have h0 : K1 0 = 1 := by
      simp [K1, show 0 < N by omega]
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    have htN : t < N := by
      have _ := (mem_Icc.mp ht).2
      omega
    simp [K1, htN]
  rw [hsum_eq]
  have h2D := unconditional_2D_monotone_kernel_bound N hN U hcol hrow K1
    (by simp [K1])
    (fun L _ hLN => by
      by_cases hlt : L + 1 < N
      · simp [K1, hLN, hlt]
      · simp [K1, hLN, hlt])
  have hRHS_val :
      (N : ℝ) * K1 0 + (2 / (N : ℝ)) * ∑ t ∈ Icc 1 (N - 1), K1 t * ((N : ℝ) - (t : ℝ)) ^ 2 =
      (2 * (N : ℝ) ^ 2 + 1) / 3 := by
    have h0 : K1 0 = 1 := by
      simp [K1, show 0 < N by omega]
    have hKt : ∑ t ∈ Icc 1 (N - 1), K1 t * ((N : ℝ) - (t : ℝ)) ^ 2 =
        ∑ t ∈ Icc 1 (N - 1), ((N : ℝ) - (t : ℝ)) ^ 2 := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have htN : t < N := by
        have _ := (mem_Icc.mp ht).2
        omega
      simp [K1, htN]
    rw [h0, hKt, sum_sub_sq_Icc N hN]
    field_simp [hN0]
    ring
  rw [hRHS_val] at h2D
  calc (1 / (2 * (N : ℝ))) *
        ∑ j ∈ range N, (K1 0 + ∑ t ∈ Icc 1 (N - 1), 2 * K1 t * ‖aperiodicACF N (U j) t‖ ^ 2)
      ≤ (1 / (2 * (N : ℝ))) * ((2 * (N : ℝ) ^ 2 + 1) / 3) :=
        mul_le_mul_of_nonneg_left h2D (by positivity)
    _ = (2 * (N : ℝ) ^ 2 + 1) / (6 * (N : ℝ)) := by ring

/-! ## Part II. Unitary matrices, IDFT attainment, EISL and Householder comparison -/

/-- Unitary matrix predicate on `Matrix (Fin N) (Fin N) ℂ`. -/
def IsUnitaryMatrix (N : ℕ) (U : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1

/-- Column-indexed time-domain waveform accessor `u_j[n] = U_{n, j}`. -/
def matEntry (N : ℕ) (U : Matrix (Fin N) (Fin N) ℂ) (j n : ℕ) : ℂ :=
  if hj : j < N then
    if hn : n < N then U ⟨n, hn⟩ ⟨j, hj⟩ else 0
  else 0

/-- The autocorrelation expression for the CP-free fourth-power objective.
The identity with a truncated DFT is a separate step in the manuscript. -/
noncomputable def cpFreeL4Mat (N : ℕ) (U : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (1 / (2 * (N : ℝ))) *
    ∑ j ∈ range N, (‖aperiodicACF N (matEntry N U j) 0‖ ^ 2 +
      ∑ t ∈ Icc 1 (N - 1), 2 * ‖aperiodicACF N (matEntry N U j) t‖ ^ 2)

/-- Expected Integrated Sidelobe Level (EISL, Eq. 1) for unitary modulation `U` and kurtosis `mu4`. -/
noncomputable def eislMat (N : ℕ) (mu4 : ℝ) (U : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (N : ℝ) * ((N : ℝ) - 1) / 2 + (mu4 - 2) * (N : ℝ) * (cpFreeL4Mat N U - 1 / 2)

/-- Exact $N \times N$ unitary IDFT matrix $[\mathbf{F}_N^H]_{n, j} = \frac{1}{\sqrt{N}} e^{2\pi i j n / N}$. -/
noncomputable def idftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun n j =>
    ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j.1 : ℂ) * (n.1 : ℂ) / (N : ℂ))

/-- General-$N$ $G = 1$ ($M = N + 1$) Householder waveform $\ell_4$-value $f_H^\star(N)$. -/
noncomputable def householderG1Val (N : ℕ) : ℝ :=
  (N : ℝ) / ((N : ℝ) + 1) ^ 2 +
    (((N : ℝ) - 1 + 1 / Real.sqrt ((N : ℝ) + 1)) ^ 4 +
      ((N : ℝ) - 1) * (1 - 1 / Real.sqrt ((N : ℝ) + 1)) ^ 4) / (N : ℝ) ^ 3

/-- General-$N$ $G = 1$ ($M = N + 1$) OFDM $\ell_4$-value $\frac{2N^2 + 1}{3(N + 1)}$. -/
noncomputable def ofdmG1Val (N : ℕ) : ℝ :=
  (2 * (N : ℝ) ^ 2 + 1) / (3 * ((N : ℝ) + 1))

/-- Every complex unitary matrix `U : Matrix (Fin N) (Fin N) ℂ`
has doubly-stochastic squared-norm columns and rows, hence obeys the universal CP-free $\ell_4$ bound. -/
theorem L1_1_unitary_matrix_cp_free_bound (N : ℕ) (hN : 2 ≤ N)
    (U : Matrix (Fin N) (Fin N) ℂ) (hU : IsUnitaryMatrix N U) :
    (∀ j < N, ∑ n ∈ range N, ‖matEntry N U j n‖ ^ 2 = 1) ∧
    (∀ m < N, ∑ j ∈ range N, ‖matEntry N U j m‖ ^ 2 = 1) ∧
    cpFreeL4Mat N U ≤ (2 * (N : ℝ) ^ 2 + 1) / (6 * (N : ℝ)) := by
  have hcol : ∀ j < N, ∑ n ∈ range N, ‖matEntry N U j n‖ ^ 2 = 1 := by
    intro j hj
    have hdiag := congrArg Complex.re (congr_fun (congr_fun hU.1 ⟨j, hj⟩) ⟨j, hj⟩)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.re_sum] at hdiag
    have hfin : (∑ k : Fin N, (star (U k ⟨j, hj⟩) * U k ⟨j, hj⟩).re) =
        ∑ n ∈ range N, ‖matEntry N U j n‖ ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range (fun n => ‖matEntry N U j n‖ ^ 2) N]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : k.1 < N := k.2
      simp only [matEntry, hj, hk, ↓reduceDIte]
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [← hfin, hdiag]
  have hrow : ∀ m < N, ∑ j ∈ range N, ‖matEntry N U j m‖ ^ 2 = 1 := by
    intro m hm
    have hdiag := congrArg Complex.re (congr_fun (congr_fun hU.2 ⟨m, hm⟩) ⟨m, hm⟩)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.re_sum] at hdiag
    have hfin : (∑ k : Fin N, (U ⟨m, hm⟩ k * star (U ⟨m, hm⟩ k)).re) =
        ∑ j ∈ range N, ‖matEntry N U j m‖ ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => ‖matEntry N U j m‖ ^ 2) N]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : k.1 < N := k.2
      simp only [matEntry, hm, hk, ↓reduceDIte]
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [← hfin, hdiag]
  refine ⟨hcol, hrow, ?_⟩
  exact unconditional_cp_free_ofdm_l4_bound N hN (matEntry N U) hcol hrow

/-- Exact roots-of-unity geometric orthogonality proves `idftMatrix N`
is a genuine unitary matrix `(idftMatrix N)ᴴ * idftMatrix N = 1 ∧ idftMatrix N * (idftMatrix N)ᴴ = 1`
for EVERY integer `N ≥ 1`. -/
theorem L1_2_idft_is_unitary (N : ℕ) (hN : 1 ≤ N) :
    IsUnitaryMatrix N (idftMatrix N) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNC0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hscaleR : (1 / Real.sqrt (N : ℝ)) * (1 / Real.sqrt (N : ℝ)) = 1 / (N : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt hNpos.le]
  have hscale : ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) = 1 / (N : ℂ) := by
    rw [← Complex.ofReal_mul, hscaleR]
    push_cast
    rfl
  have hgeom : ∀ (d : ℤ), -(N : ℤ) < d → d < (N : ℤ) →
      ∑ k ∈ range N, (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (N : ℂ))) ^ k =
        if d = 0 then (N : ℂ) else 0 := by
    intro d hlow hhigh
    set r : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (N : ℂ)) with hr_def
    by_cases hd0 : d = 0
    · subst hd0
      have hr1 : r = 1 := by
        rw [hr_def]
        simp
      simp [hr1]
    · simp only [hd0, ↓reduceIte]
      have htel : ∀ M : ℕ, (r - 1) * ∑ k ∈ range M, r ^ k = r ^ M - 1 := by
        intro M
        induction M with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, mul_add, ihm, pow_succ]
          ring
      have hrN : r ^ N = 1 := by
        rw [hr_def, ← Complex.exp_nat_mul]
        have hexp_eq : (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (N : ℂ)) =
            (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          rw [mul_div_cancel₀ _ hNC0]
          ring
        rw [hexp_eq]
        exact Complex.exp_eq_one_iff.mpr ⟨d, rfl⟩
      have hr_ne : r ≠ 1 := by
        intro hr1
        rw [hr_def, Complex.exp_eq_one_iff] at hr1
        rcases hr1 with ⟨m, hm⟩
        have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
          exact_mod_cast ne_of_gt Real.pi_pos
        have hmul : (2 * (Real.pi : ℂ) * Complex.I) * (d : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I) * ((m : ℂ) * (N : ℂ)) := by
          have hm' : 2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) =
              (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (N : ℂ) :=
            (div_eq_iff hNC0).mp hm
          linear_combination hm'
        have hdmC : (d : ℂ) = (m : ℂ) * (N : ℂ) := mul_left_cancel₀ h2piI hmul
        have hdmZ : d = m * (N : ℤ) := by exact_mod_cast hdmC
        have hNZ : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
        have hm_lt1 : m < 1 := by
          by_contra hge
          push Not at hge
          have h1 : 1 * (N : ℤ) ≤ m * (N : ℤ) := mul_le_mul_of_nonneg_right hge (by omega)
          omega
        have hm_gt_neg1 : -1 < m := by
          by_contra hle
          push Not at hle
          have h2 : m * (N : ℤ) ≤ (-1) * (N : ℤ) := mul_le_mul_of_nonneg_right hle (by omega)
          omega
        have hm0 : m = 0 := by omega
        apply hd0
        rw [hdmZ, hm0, zero_mul]
      have hprod := htel N
      rw [hrN, sub_self] at hprod
      rcases mul_eq_zero.mp hprod with hsub | hsum
      · exact False.elim ((sub_ne_zero.mpr hr_ne) hsub)
      · exact hsum
  have hinner : ∀ (a b : Fin N),
      ∑ k : Fin N, idftMatrix N k a * star (idftMatrix N k b) = if a = b then 1 else 0 := by
    intro a b
    let d : ℤ := (a.1 : ℤ) - (b.1 : ℤ)
    let r : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (N : ℂ))
    have hterm : ∀ k : Fin N,
        idftMatrix N k a * star (idftMatrix N k b) = (1 / (N : ℂ)) * r ^ k.1 := by
      intro k
      unfold idftMatrix
      rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      have hconj_arg :
          starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I * (b.1 : ℂ) * (k.1 : ℂ) / (N : ℂ)) =
          -(2 * (Real.pi : ℂ) * Complex.I * (b.1 : ℂ) * (k.1 : ℂ) / (N : ℂ)) := by
        simp [Complex.conj_I, map_ofNat]
        ring
      rw [hconj_arg]
      have hmul_rearrange :
          (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a.1 : ℂ) * (k.1 : ℂ) / (N : ℂ))) *
          (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (b.1 : ℂ) * (k.1 : ℂ) / (N : ℂ)))) =
          (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)) *
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a.1 : ℂ) * (k.1 : ℂ) / (N : ℂ)) *
           Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (b.1 : ℂ) * (k.1 : ℂ) / (N : ℂ)))) := by
        ring
      rw [hmul_rearrange, hscale, ← Complex.exp_add]
      congr 1
      rw [← Complex.exp_nat_mul]
      congr 1
      dsimp only [d]
      push_cast
      field_simp [hNC0]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun m => r ^ m) N]
    have hlow : -(N : ℤ) < d := by
      have _ := a.2
      have _ := b.2
      dsimp only [d]
      omega
    have hhigh : d < (N : ℤ) := by
      have _ := a.2
      have _ := b.2
      dsimp only [d]
      omega
    rw [hgeom d hlow hhigh]
    by_cases hab : a = b
    · subst hab
      have hd0 : d = 0 := sub_self _
      simp only [hd0, ↓reduceIte]
      exact one_div_mul_cancel hNC0
    · have hd0 : d ≠ 0 := by
        intro h0
        apply hab
        ext
        dsimp only [d] at h0
        omega
      simp [hd0, hab]
  have hsymm : ∀ i j : Fin N, idftMatrix N i j = idftMatrix N j i := by
    intro i j
    unfold idftMatrix
    congr 2
    ring
  constructor
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hswap : (∑ k : Fin N, (idftMatrix N)ᴴ i k * idftMatrix N k j) =
        ∑ k : Fin N, idftMatrix N k j * star (idftMatrix N k i) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.conjTranspose_apply, mul_comm]
    rw [hswap, hinner j i]
    by_cases hij : i = j
    · subst hij
      simp
    · have hji : j ≠ i := fun h => hij h.symm
      simp [hij, hji]
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hswap : (∑ k : Fin N, idftMatrix N i k * (idftMatrix N)ᴴ k j) =
        ∑ k : Fin N, idftMatrix N k i * star (idftMatrix N k j) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.conjTranspose_apply, hsymm i k, hsymm j k]
    rw [hswap, hinner i j]

/-- Exact aperiodic autocorrelation norm-squared of every column of `idftMatrix N`
at every lag `t ≤ N`: `‖r_{u_j}[t]‖^2 = ((N - t) / N)^2`. -/
theorem L1_3_idft_aperiodic_acf_norm_sq (N : ℕ) (hN : 1 ≤ N) (j t : ℕ) (hj : j < N) (ht : t ≤ N) :
    ‖aperiodicACF N (matEntry N (idftMatrix N) j) t‖ ^ 2 =
      (((N : ℝ) - (t : ℝ)) / (N : ℝ)) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNC0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hscaleR : (1 / Real.sqrt (N : ℝ)) * (1 / Real.sqrt (N : ℝ)) = 1 / (N : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt hNpos.le]
  have hscale : ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) = 1 / (N : ℂ) := by
    rw [← Complex.ofReal_mul, hscaleR]
    push_cast
    rfl
  let θ : ℝ := 2 * Real.pi * (j : ℝ) * (t : ℝ) / (N : ℝ)
  have hconst : aperiodicACF N (matEntry N (idftMatrix N) j) t =
      ((((N : ℝ) - (t : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    unfold aperiodicACF
    have hterm : ∀ s ∈ range (N - t),
        matEntry N (idftMatrix N) j (s + t) * starRingEnd ℂ (matEntry N (idftMatrix N) j s) =
        (1 / (N : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I) := by
      intro s hs
      have hst : s + t < N := by
        have _ := mem_range.mp hs
        omega
      have hsN : s < N := by omega
      simp only [matEntry, hj, hst, hsN, ↓reduceDIte, idftMatrix]
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      have hconj :
          starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (s : ℂ) / (N : ℂ)) =
          -(2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (s : ℂ) / (N : ℂ)) := by
        simp [Complex.conj_I, map_ofNat]
        ring
      rw [hconj]
      have hrearr :
          (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * ((s + t : ℕ) : ℂ) / (N : ℂ))) *
          (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (s : ℂ) / (N : ℂ)))) =
          (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)) *
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * ((s + t : ℕ) : ℂ) / (N : ℂ)) *
           Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (s : ℂ) / (N : ℂ)))) := by
        ring
      rw [hrearr, hscale, ← Complex.exp_add]
      congr 1
      dsimp only [θ]
      push_cast
      field_simp [hNC0]
      ring_nf
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rw [← mul_assoc]
    congr 1
    have hcastC : ((N - t : ℕ) : ℂ) = (N : ℂ) - (t : ℂ) := Nat.cast_sub ht
    rw [hcastC]
    field_simp [hNC0]
  rw [hconst, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Exact All-$N \ge 2$ Achievability: `idftMatrix N` achieves the exact
global maximum `(2 * N^2 + 1) / (6 * N)` of `cpFreeL4Mat N`. -/
theorem L1_4_idft_achieves_cp_free_l4_exact (N : ℕ) (hN : 2 ≤ N) :
    cpFreeL4Mat N (idftMatrix N) = (2 * (N : ℝ) ^ 2 + 1) / (6 * (N : ℝ)) := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  unfold cpFreeL4Mat
  have hcol_val : ∀ j ∈ range N,
      ‖aperiodicACF N (matEntry N (idftMatrix N) j) 0‖ ^ 2 +
        ∑ t ∈ Icc 1 (N - 1), 2 * ‖aperiodicACF N (matEntry N (idftMatrix N) j) t‖ ^ 2 =
      1 + (2 / (N : ℝ) ^ 2) * ∑ t ∈ Icc 1 (N - 1), ((N : ℝ) - (t : ℝ)) ^ 2 := by
    intro j hj
    have hjN : j < N := mem_range.mp hj
    rw [L1_3_idft_aperiodic_acf_norm_sq N hN1 j 0 hjN (by omega)]
    have h0 : (((N : ℝ) - (0 : ℕ)) / (N : ℝ)) ^ 2 = 1 := by
      simp [hN0]
    rw [h0]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htN : t ≤ N := by
      have _ := (mem_Icc.mp ht).2
      omega
    rw [L1_3_idft_aperiodic_acf_norm_sq N hN1 j t hjN htN]
    field_simp [hN0]
  rw [Finset.sum_congr rfl hcol_val, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    sum_sub_sq_Icc N hN]
  field_simp [hN0]
  ring

/-- Single-Carrier (`1 : Matrix (Fin N) (Fin N) ℂ`) is unitary and achieves
exact `cpFreeL4Mat N 1 = 1 / 2` for every `N ≥ 1`. -/
theorem L1_5_identity_achieves_cp_free_l4_half (N : ℕ) (hN : 1 ≤ N) :
    IsUnitaryMatrix N (1 : Matrix (Fin N) (Fin N) ℂ) ∧
    cpFreeL4Mat N (1 : Matrix (Fin N) (Fin N) ℂ) = 1 / 2 := by
  have hU1 : IsUnitaryMatrix N (1 : Matrix (Fin N) (Fin N) ℂ) := by
    unfold IsUnitaryMatrix
    simp
  refine ⟨hU1, ?_⟩
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  unfold cpFreeL4Mat
  have hcol1 : ∀ j ∈ range N,
      ‖aperiodicACF N (matEntry N (1 : Matrix (Fin N) (Fin N) ℂ) j) 0‖ ^ 2 +
        ∑ t ∈ Icc 1 (N - 1), 2 * ‖aperiodicACF N (matEntry N (1 : Matrix (Fin N) (Fin N) ℂ) j) t‖ ^ 2 = 1 := by
    intro j hj
    have hjN : j < N := mem_range.mp hj
    have hlag0 : aperiodicACF N (matEntry N (1 : Matrix (Fin N) (Fin N) ℂ) j) 0 = 1 := by
      unfold aperiodicACF
      simp only [Nat.sub_zero, add_zero]
      rw [Finset.sum_eq_single j]
      · simp [matEntry, hjN, Matrix.one_apply_eq]
      · intro s hs hne
        have hsN : s < N := mem_range.mp hs
        have hneq : (⟨s, hsN⟩ : Fin N) ≠ ⟨j, hjN⟩ := fun h => hne (congrArg Fin.val h)
        simp [matEntry, hsN, hjN, Matrix.one_apply_ne hneq]
      · intro hnot
        exact False.elim (hnot hj)
    have hlag_pos : ∀ t ∈ Icc 1 (N - 1),
        aperiodicACF N (matEntry N (1 : Matrix (Fin N) (Fin N) ℂ) j) t = 0 := by
      intro t ht
      have ht1 : 1 ≤ t := (mem_Icc.mp ht).1
      unfold aperiodicACF
      refine Finset.sum_eq_zero fun s hs => ?_
      have hstN : s + t < N := by
        have _ := mem_range.mp hs
        omega
      have hsN : s < N := by omega
      by_cases hsj : s = j
      · subst hsj
        have hneq : (⟨s + t, hstN⟩ : Fin N) ≠ ⟨s, hsN⟩ := by
          intro h
          have hv := congrArg Fin.val h
          dsimp at hv
          omega
        simp [matEntry, hstN, hsN, Matrix.one_apply_ne hneq]
      · have hneq : (⟨s, hsN⟩ : Fin N) ≠ ⟨j, hjN⟩ := fun h => hsj (congrArg Fin.val h)
        simp [matEntry, hstN, hsN, hjN, Matrix.one_apply_ne hneq]
    rw [hlag0, norm_one, one_pow]
    have hzero : ∑ t ∈ Icc 1 (N - 1),
        2 * ‖aperiodicACF N (matEntry N (1 : Matrix (Fin N) (Fin N) ℂ) j) t‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [hlag_pos t ht, norm_zero]
      ring
    rw [hzero, add_zero]
  rw [Finset.sum_congr rfl hcol1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hN0]

/-- Comparison of the two closed forms for G = 1. The inequality is strict
for N ≥ 3, with equality at N = 2. The construction of the waveforms is separate. -/
theorem L1_6_householder_G1_beats_ofdm_all_N (N : ℕ) (hN : 3 ≤ N) :
    ofdmG1Val N < householderG1Val N ∧ householderG1Val 2 = ofdmG1Val 2 := by
  constructor
  · unfold ofdmG1Val householderG1Val
    set s : ℝ := Real.sqrt ((N : ℝ) + 1) with hs_def
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hs2_ge : (2 : ℝ) ≤ s := by
      rw [hs_def]
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hs_sq : s ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt (by linarith)
    have hN_eq : (N : ℝ) = s ^ 2 - 1 := by linarith
    have hs_ne : s ≠ 0 := by linarith
    have hsp1_ne : s + 1 ≠ 0 := by linarith
    have hsm1_ne : s - 1 ≠ 0 := by linarith
    have hN_ne : (N : ℝ) ≠ 0 := by linarith
    have hNp1_ne : (N : ℝ) + 1 ≠ 0 := by linarith
    have hdiff :
        ((N : ℝ) / ((N : ℝ) + 1) ^ 2 +
          (((N : ℝ) - 1 + 1 / s) ^ 4 + ((N : ℝ) - 1) * (1 - 1 / s) ^ 4) / (N : ℝ) ^ 3) -
        (2 * (N : ℝ) ^ 2 + 1) / (3 * ((N : ℝ) + 1)) =
        (s ^ 2 - 3) * (s ^ 2 - 2) * (s ^ 2 + 2 * s - 5) / (3 * s ^ 2 * (s + 1) ^ 2) := by
      have hN_fac : s ^ 2 - 1 ≠ 0 := by nlinarith
      rw [hN_eq]
      have hrew : s ^ 2 - 1 + 1 = s ^ 2 := by ring
      rw [hrew]
      field_simp [hs_ne, hsp1_ne, hN_fac]
      ring
    have hpos_f1 : 0 < s ^ 2 - 3 := by nlinarith
    have hpos_f2 : 0 < s ^ 2 - 2 := by nlinarith
    have hpos_f3 : 0 < s ^ 2 + 2 * s - 5 := by nlinarith
    have hpos_den : 0 < 3 * s ^ 2 * (s + 1) ^ 2 := by positivity
    have hquot : 0 < (s ^ 2 - 3) * (s ^ 2 - 2) * (s ^ 2 + 2 * s - 5) / (3 * s ^ 2 * (s + 1) ^ 2) :=
      div_pos (mul_pos (mul_pos hpos_f1 hpos_f2) hpos_f3) hpos_den
    linarith
  · unfold householderG1Val ofdmG1Val
    push_cast
    set s3 : ℝ := Real.sqrt (2 + 1) with hs3_def
    have hs3_sq : s3 ^ 2 = 2 + 1 := by
      rw [hs3_def]
      exact Real.sq_sqrt (by norm_num)
    have hs3_ne : s3 ≠ 0 := by
      rw [hs3_def]
      positivity
    have hnum : (2 - 1 + 1 / s3) ^ 4 + (2 - 1) * (1 - 1 / s3) ^ 4 =
        2 + 12 / s3 ^ 2 + 2 / (s3 ^ 2) ^ 2 := by
      field_simp [hs3_ne]
      ring
    rw [hnum, hs3_sq]
    norm_num

/-- For N ≥ 2, the IDFT maximizes the fourth-power objective. For μ₄ ≤ 2 this
minimizes the defined EISL. The strict comparison with the identity reverses for
μ₄ > 2. The final conjunct compares the two G = 1 expressions for N ≥ 3. -/
theorem TS1_cp_free_ofdm_eisl_complete_resolution (N : ℕ) (hN : 2 ≤ N) :
    IsUnitaryMatrix N (idftMatrix N) ∧
    cpFreeL4Mat N (idftMatrix N) = (2 * (N : ℝ) ^ 2 + 1) / (6 * (N : ℝ)) ∧
    (∀ (U : Matrix (Fin N) (Fin N) ℂ), IsUnitaryMatrix N U →
      cpFreeL4Mat N U ≤ cpFreeL4Mat N (idftMatrix N)) ∧
    (∀ (mu4 : ℝ) (U : Matrix (Fin N) (Fin N) ℂ), mu4 ≤ 2 → IsUnitaryMatrix N U →
      eislMat N mu4 (idftMatrix N) ≤ eislMat N mu4 U) ∧
    (∀ (mu4 : ℝ), mu4 < 2 →
      eislMat N mu4 (idftMatrix N) < eislMat N mu4 (1 : Matrix (Fin N) (Fin N) ℂ)) ∧
    (∀ (mu4 : ℝ), 2 < mu4 →
      eislMat N mu4 (1 : Matrix (Fin N) (Fin N) ℂ) < eislMat N mu4 (idftMatrix N)) ∧
    (3 ≤ N → ofdmG1Val N < householderG1Val N) := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hidftU := L1_2_idft_is_unitary N hN1
  have hidftVal := L1_4_idft_achieves_cp_free_l4_exact N hN
  have hsc := L1_5_identity_achieves_cp_free_l4_half N hN1
  have hgap_sc : (1 : ℝ) / 2 < cpFreeL4Mat N (idftMatrix N) := by
    rw [hidftVal]
    have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  refine ⟨hidftU, hidftVal, ?_, ?_, ?_, ?_, ?_⟩
  · intro U hU
    rw [hidftVal]
    exact (L1_1_unitary_matrix_cp_free_bound N hN U hU).2.2
  · intro mu4 U hmu4 hU
    unfold eislMat
    have hl4 : cpFreeL4Mat N U ≤ cpFreeL4Mat N (idftMatrix N) := by
      rw [hidftVal]
      exact (L1_1_unitary_matrix_cp_free_bound N hN U hU).2.2
    have hcoef : (mu4 - 2) * (N : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hNpos.le
    nlinarith
  · intro mu4 hmu4
    unfold eislMat
    rw [hsc.2]
    have hcoef : (mu4 - 2) * (N : ℝ) < 0 := mul_neg_of_neg_of_pos (by linarith) hNpos
    nlinarith
  · intro mu4 hmu4
    unfold eislMat
    rw [hsc.2]
    have hcoef : 0 < (mu4 - 2) * (N : ℝ) := mul_pos (by linarith) hNpos
    nlinarith
  · intro hN3
    exact (L1_6_householder_G1_beats_ofdm_all_N N hN3).1

/-- The weighted lag expression after the ambiguity-to-autocorrelation reduction.
The weight at N is a boundary convention for Abel summation. -/
noncomputable def lagEnergy (N : ℕ) (U : Matrix (Fin N) (Fin N) ℂ) (K : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range N, (K 0 + ∑ t ∈ Icc 1 (N - 1),
    2 * K t * ‖aperiodicACF N (matEntry N U j) t‖ ^ 2)

/-- The IDFT attains the weighted-lag bound for every admissible kernel.
The ambiguity interpretation is developed in the companion modules. -/
theorem idft_maximizes_lagEnergy (N : ℕ) (hN : 2 ≤ N)
    (K : ℕ → ℝ) (hKN : K N = 0)
    (hmono : ∀ L, 1 ≤ L → L < N → K (L + 1) ≤ K L) :
    IsUnitaryMatrix N (idftMatrix N) ∧
    lagEnergy N (idftMatrix N) K =
      (N : ℝ) * K 0 + (2 / (N : ℝ)) * ∑ t ∈ Icc 1 (N - 1), K t * ((N : ℝ) - (t : ℝ)) ^ 2 ∧
    ∀ U, IsUnitaryMatrix N U → lagEnergy N U K ≤ lagEnergy N (idftMatrix N) K := by
  have hpos : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have heq : lagEnergy N (idftMatrix N) K =
      (N : ℝ) * K 0 + (2 / (N : ℝ)) * ∑ t ∈ Icc 1 (N - 1), K t * ((N : ℝ) - (t : ℝ)) ^ 2 := by
    have hsum : ∀ j ∈ range N, (∑ t ∈ Icc 1 (N - 1),
        2 * K t * ‖aperiodicACF N (matEntry N (idftMatrix N) j) t‖ ^ 2) =
        ∑ t ∈ Icc 1 (N - 1), 2 * K t * (((N : ℝ) - (t : ℝ)) / (N : ℝ)) ^ 2 := by
      intro j hj
      refine sum_congr rfl fun t ht => ?_
      have h := (mem_Icc.mp ht).2
      rw [L1_3_idft_aperiodic_acf_norm_sq N (by omega) j t (mem_range.mp hj) (by omega)]
    unfold lagEnergy
    rw [sum_add_distrib, sum_congr rfl hsum, sum_const, sum_const, card_range,
      nsmul_eq_mul, nsmul_eq_mul, mul_sum, mul_sum]
    congr 1
    refine sum_congr rfl fun _ _ => ?_
    field_simp
  refine ⟨L1_2_idft_is_unitary N (by omega), heq, ?_⟩
  intro U hU
  rw [heq]
  have hu := L1_1_unitary_matrix_cp_free_bound N hN U hU
  exact unconditional_2D_monotone_kernel_bound N hN (matEntry N U) hu.1 hu.2.1 K hKN hmono

end OFDMISAC.Paper1

#print axioms OFDMISAC.Paper1.P_NL_nonneg
#print axioms OFDMISAC.Paper1.L1_1_unitary_matrix_cp_free_bound
#print axioms OFDMISAC.Paper1.L1_2_idft_is_unitary
#print axioms OFDMISAC.Paper1.L1_3_idft_aperiodic_acf_norm_sq
#print axioms OFDMISAC.Paper1.L1_4_idft_achieves_cp_free_l4_exact
#print axioms OFDMISAC.Paper1.L1_5_identity_achieves_cp_free_l4_half
#print axioms OFDMISAC.Paper1.L1_6_householder_G1_beats_ofdm_all_N
#print axioms OFDMISAC.Paper1.TS1_cp_free_ofdm_eisl_complete_resolution
#print axioms OFDMISAC.Paper1.idft_maximizes_lagEnergy

#print axioms OFDMISAC.Paper1.prefix_sos
#print axioms OFDMISAC.Paper1.prefix_all_zero
