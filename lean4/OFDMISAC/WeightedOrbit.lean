import FourierOrbit

/-! # All equality cases for nonconstant monotone lag windows

A strict downward step exists somewhere between lag one and the zero
boundary. Equality in Abel summation forces equality for that prefix,
which is enough to recover all the geometric columns.
-/

namespace OFDMISAC.Paper1.Fourier
open Finset Matrix
noncomputable section
variable {N : ℕ}

private lemma step_exists (hN : 2 ≤ N) (K : ℕ → ℝ)
    (hb : K N = 0) (hp : 0 < K 1) :
    ∃ L ∈ Icc 1 (N-1), K (L+1) < K L := by
  by_contra! hmono
  have c (t : ℕ) (ht : 1 ≤ t) (h : t ≤ N) : K 1 ≤ K t := by
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      apply le_trans (ih (by omega))
      exact hmono n (mem_Icc.mpr (by omega))
  have := c N (by omega) le_rfl
  linarith

private lemma abel_tight (hN : 2 ≤ N) (K E F : ℕ → ℝ)
    (hb : K N = 0) (hp : 0 < K 1)
    (hm : ∀ L, 1 ≤ L → L < N → K (L+1) ≤ K L)
    (hle : ∀ L ∈ Icc 1 (N-1), ∑ t ∈ Icc 1 L, E t ≤ ∑ t ∈ Icc 1 L, F t)
    (he : ∑ t ∈ Icc 1 (N-1), K t * E t = ∑ t ∈ Icc 1 (N-1), K t * F t) :
    ∃ L ∈ Icc 1 (N-1), ∑ t ∈ Icc 1 L, E t = ∑ t ∈ Icc 1 L, F t := by
  have hz : K (N-1+1) = 0 := by rw [Nat.sub_add_cancel (by omega),hb]
  rw [abel_summation_Icc _ K E hz,abel_summation_Icc _ K F hz] at he
  have nn (L : ℕ) (h : L ∈ Icc 1 (N-1)) :
      0 ≤ (K L - K (L+1)) * (∑ t ∈ Icc 1 L, F t) -
          (K L - K (L+1)) * (∑ t ∈ Icc 1 L, E t) := by
    obtain ⟨a,b⟩ := mem_Icc.mp h
    rw [← mul_sub]
    exact mul_nonneg (sub_nonneg.mpr (hm L a (by omega))) (sub_nonneg.mpr (hle L h))
  obtain ⟨L,hL,hlt⟩ := step_exists hN K hb hp
  have e := (sum_eq_zero_iff_of_nonneg nn).mp (by rw [sum_sub_distrib,he,sub_self]) L hL
  exact ⟨L,hL,mul_left_cancel₀ (sub_pos.mpr hlt).ne' (sub_eq_zero.mp e).symm⟩

theorem prefix_orbit (hN : 2 ≤ N) {L : ℕ} (hl : 1 ≤ L) (hlN : L < N)
    (U : Matrix (Fin N) (Fin N) ℂ) (hu : IsUnitaryMatrix N U)
    (he : ∑ j ∈ range N, ∑ t ∈ Icc 1 L, 2 * ‖aperiodicACF N (matEntry N U j) t‖^2 =
      (2 / (N : ℝ)) * ∑ t ∈ Icc 1 L, ((N : ℝ) - (t : ℝ))^2) :
    Orbit U := by
  apply orbit_of_columns hN U hu
  exact fun j => geometric_of_rigidity hN U j
    (prefix_column_rigidity hN hl hlN U hu he j.val j.isLt)

private lemma lag_abel (U : Matrix (Fin N) (Fin N) ℂ) (K : ℕ → ℝ) :
    lagEnergy N U K = (N : ℝ) * K 0 + ∑ t ∈ Icc 1 (N-1),
      K t * ∑ j ∈ range N, 2 * ‖aperiodicACF N (matEntry N U j) t‖^2 := by
  rw [lagEnergy,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_comm]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def lagBound (N : ℕ) (K : ℕ → ℝ) :=
  (N : ℝ) * K 0 + (2 / (N : ℝ)) * ∑ t ∈ Icc 1 (N-1), K t * ((N : ℝ) - (t : ℝ))^2

theorem lag_maximum (hN : 2 ≤ N) (K : ℕ → ℝ) (hb : K N = 0)
    (hm : ∀ L, 1 ≤ L → L < N → K (L+1) ≤ K L)
    (U : Matrix (Fin N) (Fin N) ℂ) (hu : IsUnitaryMatrix N U) :
    lagEnergy N U K ≤ lagBound N K ∧
    (0 < K 1 → (lagEnergy N U K = lagBound N K ↔ Orbit U)) := by
  obtain ⟨_,hid,hmax⟩ := idft_maximizes_lagEnergy N hN K hb hm
  refine ⟨(hmax U hu).trans_eq hid, fun hp => ⟨fun he => ?_,fun ho => ?_⟩⟩
  · let E := fun t => ∑ j ∈ range N, 2 * ‖aperiodicACF N (matEntry N U j) t‖^2
    let F := fun t : ℕ => (2 / (N : ℝ)) * ((N : ℝ) - (t : ℝ))^2
    obtain ⟨hc,hr,_⟩ := L1_1_unitary_matrix_cp_free_bound N hN U hu
    have hle (L : ℕ) (hl : L ∈ Icc 1 (N-1)) : ∑ t ∈ Icc 1 L, E t ≤ ∑ t ∈ Icc 1 L, F t := by
      obtain ⟨a,b⟩ := mem_Icc.mp hl
      unfold E F
      rw [sum_comm, ← mul_sum]
      exact unconditional_unitary_prefix_bound N L hN a (by omega) _ hc hr
    rw [lag_abel,lagBound,add_right_inj] at he
    have hmatch : ∑ t ∈ Icc 1 (N-1), K t * E t = ∑ t ∈ Icc 1 (N-1), K t * F t := by
      rw [he,mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    obtain ⟨L,hL,e⟩ := abel_tight hN K E F hb hp hm hle hmatch
    obtain ⟨a,b⟩ := mem_Icc.mp hL
    unfold E F at e
    rw [sum_comm,← mul_sum] at e
    exact prefix_orbit hN a (by omega) U hu e
  · obtain ⟨p,hp⟩ := orbit_lags U ho
    refine Eq.trans ?_ hid
    unfold lagEnergy
    refine sum_congr rfl fun j hj => ?_
    congr 1
    refine sum_congr rfl fun t ht => ?_
    have hj' := mem_range.mp hj
    have ht' := (mem_Icc.mp ht).2
    rw [hp ⟨j,hj'⟩ t,L1_3_idft_aperiodic_acf_norm_sq N (by omega) _ t (p _).isLt (by omega),
      L1_3_idft_aperiodic_acf_norm_sq N (by omega) j t hj' (by omega)]

end
end OFDMISAC.Paper1.Fourier

#print axioms OFDMISAC.Paper1.Fourier.prefix_orbit
#print axioms OFDMISAC.Paper1.Fourier.lag_maximum
