import AmbiguityVolume
import WeightedOrbit

/-! # Sharp windowed ambiguity bounds

A real even kernel is needed only on the signed differences that
actually occur. K N is the Abel boundary, outside that support.
-/
namespace OFDMISAC.Paper1.Ambiguity
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Fourier
noncomputable section
variable {N P : ℕ}

theorem sum_delays {R : Type} [AddCommMonoid R] (hN : 0 < N) (f : ℤ → R) :
    ∑ k ∈ delays N, f k = f 0 + ∑ t ∈ Icc 1 (N-1), (f t + f (-↑t)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hz : delays 1 = {0} := by
      ext k
      simp only [delays,mem_Ioo,mem_singleton]
      omega
    simp [hz]
  | succ n hn ih =>
    have h1 : delays (n+1) = insert (n : ℤ) (insert (-(n : ℤ)) (delays n)) := by
      ext k
      simp only [delays, mem_insert,mem_Ioo]
      omega
    have h2 : Icc 1 (n+1-1) = insert n (Icc 1 (n-1)) := by
      ext t
      simp only [mem_Icc,mem_insert]
      omega
    have ha : (n : ℤ) ∉ insert (-(n : ℤ)) (delays n) := by
      simp only [delays,mem_insert,mem_Ioo]
      omega
    have hb : -(n : ℤ) ∉ delays n := by simp [delays]
    have hc : n ∉ Icc 1 (n-1) := by rw [mem_Icc]; omega
    rw [h1,sum_insert ha,sum_insert hb,ih,h2,sum_insert hc]
    ac_rfl

lemma neg_correlation (u : Fin N → ℂ) (k : ℤ) :
    correlation u (-k) = conj (correlation u k) := by
  simp only [correlation,map_sum,apply_ite (conj : ℂ → ℂ),map_zero,map_mul,starRingEnd_self_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have e : diff j i = -k ↔ diff i j = k := by unfold diff; omega
  simp only [e,mul_comm]

lemma pos_correlation (u : Fin N → ℂ) (v : ℕ → ℂ) (hu : ∀ i : Fin N, v i.val = u i)
    (t : ℕ) : correlation u t = aperiodicACF N v t := by
  unfold correlation
  rw [sum_comm]
  let g := fun j => if j < N-t then v (j+t) * conj (v j) else 0
  have hg (j : Fin N) :
      (∑ i, if diff i j = (t : ℤ) then u i * conj (u j) else 0) = g j.val := by
    by_cases h : j.val < N-t
    · let i : Fin N := ⟨j.val+t, by omega⟩
      have e (r : Fin N) : diff r j = (t : ℤ) ↔ r = i := by
        rw [diff,Fin.ext_iff]
        dsimp [i]
        omega
      simp only [e,sum_ite_eq',mem_univ,↓reduceIte,g,h]
      rw [← hu i,← hu j]
    · have e (r : Fin N) : diff r j ≠ (t : ℤ) := by unfold diff; omega
      simp [e,g,h]
  simp_rw [hg]
  rw [Fin.sum_univ_eq_sum_range g]
  calc
    _ = ∑ j ∈ range (N-t), g j := by
      symm
      refine sum_subset (range_mono (Nat.sub_le _ _)) fun j _ hj => ?_
      simp [g,show ¬j < N-t from mt mem_range.mpr hj]
    _ = _ := sum_congr rfl fun j hj => by simp [g,mem_range.mp hj]

def signedEnergy (K : ℕ → ℝ) (u : Fin N → ℂ) :=
  ∑ k ∈ delays N, K k.natAbs * ‖correlation u k‖^2

theorem signed_eq_lags (hN : 2 ≤ N) (K : ℕ → ℝ) (U : Matrix (Fin N) (Fin N) ℂ)
    (hu : IsUnitaryMatrix N U) :
    ∑ j, signedEnergy K (fun i => U i j) = lagEnergy N U K := by
  rw [lagEnergy, ← Fin.sum_univ_eq_sum_range (fun j => K 0 + ∑ t ∈ Icc 1 (N-1),
    2 * K t * ‖aperiodicACF N (matEntry N U j) t‖^2)]
  refine sum_congr rfl fun j _ => ?_
  let u := fun i => U i j
  have he : ∑ i, ‖u i‖^2 = 1 := by
    have h := congrArg (fun B : Matrix (Fin N) (Fin N) ℂ => (B j j).re) hu.1
    simp only [Matrix.mul_apply,Complex.re_sum,Matrix.conjTranspose_apply,Complex.star_def,
      mul_comm (conj _),Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,
      Matrix.one_apply_eq, Complex.one_re] at h
    exact h
  have hv (i : Fin N) : matEntry N U j.val i.val = u i := by simp [matEntry,u]
  unfold signedEnergy
  rw [sum_delays (by omega : 0 < N),zero_correlation u,he]
  simp only [Int.natAbs_zero,Complex.ofReal_one,norm_one,one_pow,mul_one]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [neg_correlation,Complex.norm_conj,pos_correlation u _ hv t]
  simp only [Int.natAbs_neg,Int.natAbs_natCast]
  ring

theorem weighted_duality (K : ℕ → ℝ) (b : Fin P → ℝ)
    (hk : ∀ k ∈ delays N, kernel (fun d => (b d : ℂ)) k = (K k.natAbs : ℂ))
    (u : Fin N → ℂ) :
    plane (fun _ d => b d) u = signedEnergy K u := by
  apply Complex.ofReal_injective
  unfold plane signedEnergy
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  rw [doppler_dual]
  exact sum_congr rfl fun k h => by rw [hk k h]

theorem doppler_maximum (hN : 2 ≤ N) (K : ℕ → ℝ) (b : Fin P → ℝ)
    (hk : ∀ k ∈ delays N, kernel (fun d => (b d : ℂ)) k = (K k.natAbs : ℂ))
    (hb : K N = 0) (hm : ∀ L, 1 ≤ L → L < N → K (L+1) ≤ K L)
    (U : Matrix (Fin N) (Fin N) ℂ) (hu : IsUnitaryMatrix N U) :
    let J := ∑ j, plane (fun _ d => b d) (fun i => U i j)
    J ≤ lagBound N K ∧ (0 < K 1 → (J = lagBound N K ↔ Orbit U)) := by
  dsimp only
  simp_rw [weighted_duality K b hk, signed_eq_lags hN K U hu]
  exact lag_maximum hN K hb hm U hu

theorem at_zero (u : Fin N → ℂ) (k : ℤ) :
    ambiguity u k (0 : Fin 1) = correlation u k := by
  simp [expand,correlation,character]

theorem delay_maximum (hN : 2 ≤ N) (K : ℕ → ℝ)
    (hb : K N = 0) (hm : ∀ L, 1 ≤ L → L < N → K (L+1) ≤ K L)
    (U : Matrix (Fin N) (Fin N) ℂ) (hu : IsUnitaryMatrix N U) :
    let J := ∑ j, ∑ k ∈ delays N, K k.natAbs * ‖ambiguity (fun i => U i j) k (0 : Fin 1)‖^2
    J ≤ lagBound N K ∧ (0 < K 1 → (J = lagBound N K ↔ Orbit U)) := by
  dsimp only
  simp_rw [at_zero]
  have e := lag_maximum hN K hb hm U hu
  rw [← signed_eq_lags hN K U hu] at e
  exact e

theorem band_maximum (hN : 2 ≤ N) (L : ℕ) (hL : 1 ≤ L) (hl : L < N)
    (U : Matrix (Fin N) (Fin N) ℂ) (hu : IsUnitaryMatrix N U) :
    let J := ∑ j, ∑ k ∈ delays N with k.natAbs ≤ L, ‖correlation (fun i => U i j) k‖^2
    let B := (N : ℝ) + (2 / (N : ℝ)) * ∑ t ∈ Icc 1 L, ((N : ℝ) - (t : ℝ))^2
    J ≤ B ∧ (J = B ↔ Orbit U) := by
  let K := fun t : ℕ => if t ≤ L then (1 : ℝ) else 0
  have hb : K N = 0 := by simp [K,hl]
  have hm (i : ℕ) (_ : 1 ≤ i) (_ : i < N) : K (i+1) ≤ K i := by
    by_cases h : i+1 ≤ L
    · simp [K,h,show i ≤ L by omega]
    · simp only [K,h,↓reduceIte]
      split <;> norm_num
  have e : (Icc 1 (N-1)).filter (fun t => t ≤ L) = Icc 1 L := by
    ext t
    simp only [mem_filter,mem_Icc]
    omega
  have he := lag_maximum hN K hb hm U hu
  have h := And.intro he.1 (he.2 (by simp [K,hL]))
  rw [← signed_eq_lags hN K U hu] at h
  simp only [signedEnergy,lagBound,K,Nat.zero_le,↓reduceIte,mul_one,ite_mul,one_mul,
    zero_mul,← sum_filter,e] at h
  exact h

end
end OFDMISAC.Paper1.Ambiguity

#print axioms OFDMISAC.Paper1.Ambiguity.signed_eq_lags
#print axioms OFDMISAC.Paper1.Ambiguity.doppler_maximum
#print axioms OFDMISAC.Paper1.Ambiguity.delay_maximum
#print axioms OFDMISAC.Paper1.Ambiguity.band_maximum
