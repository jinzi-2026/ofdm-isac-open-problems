import QuadraticForms

/-! # The full signed delay-Doppler plane

Both time indices range over actual samples. Their signed difference
selects the delay, so no wraparound is introduced. The separable
window identity is a four-index change of variables.
-/

namespace OFDMISAC.Paper1.Ambiguity
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper2.Ranging (Law wordMass)
open OFDMISAC.Paper1.Moments
noncomputable section

variable {N P : ℕ} {A : Type} [Fintype A]

def delays (N : ℕ) := Ioo (-(N : ℤ)) (N : ℤ)
def diff (i j : Fin N) := (i.val : ℤ) - (j.val : ℤ)

lemma in_delays (i j : Fin N) : diff i j ∈ delays N := by
  rw [delays,mem_Ioo,diff]
  omega

def character (d : Fin P) (k : ℤ) :=
  Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * d.val * (k : ℂ) / P)

lemma character_sub (d : Fin P) (i j : Fin N) :
    character d i.val * conj (character d j.val) = character d (diff i j) := by
  unfold character diff
  rw [← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp only [map_div₀,map_mul,map_neg,map_ofNat,Complex.conj_ofReal,
    Complex.conj_I,map_natCast,Int.cast_natCast,Int.cast_sub]
  ring

def shift (N : ℕ) (k : ℤ) (d : Fin P) : Matrix (Fin N) (Fin N) ℂ :=
  fun j i => if diff i j = k then character d i.val else 0

def ambiguity (u : Fin N → ℂ) (k : ℤ) (d : Fin P) :=
  quad (shift N k d) u

lemma expand (u : Fin N → ℂ) (k : ℤ) (d : Fin P) :
    ambiguity u k d =
    ∑ i, ∑ j, if diff i j = k then u i * conj (u j) * character d i.val else 0 := by
  simp only [ambiguity,quad,shift,ite_mul,zero_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split <;> simp [mul_comm]

def plane (w : ℤ → Fin P → ℝ) (u : Fin N → ℂ) :=
  ∑ k ∈ delays N, ∑ d, w k d * ‖ambiguity u k d‖^2

def invariant (N : ℕ) (w : ℤ → Fin P → ℝ) :=
  ∑ k ∈ delays N, ∑ d, w k d * (‖Matrix.trace (shift N k d)‖^2 + frob (shift N k d))

/-- Part 1. Weighted expectation from independent symbols. -/
theorem plane_reduction (law : Law A) (hd : Standard law) (w : ℤ → Fin P → ℝ)
    (U : Matrix (Fin N) (Fin N) ℂ) (hu : IsUnitaryMatrix N U) :
    Moments.expect law (fun x : Fin N → A => plane w (U *ᵥ fun i => law.sym (x i))) =
      invariant N w + (kurtosis law - 2) * ∑ j, plane w (fun i => U i j) := by
  unfold Moments.expect plane invariant
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := univ) (t := delays N), ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun j d =>
    (kurtosis law - 2) * (w k d * ‖ambiguity (fun i => U i j) k d‖^2)), ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  have ht := expected_quadratic law hd U (shift N k d) hu
  calc
    _ = w k d * Moments.expect law (fun x : Fin N → A =>
          ‖quad (shift N k d) (U *ᵥ fun i => law.sym (x i))‖^2) := by
      rw [Moments.expect,mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = _ := by
      rw [ht, mul_add, mul_left_comm (w k d) (kurtosis law - 2), mul_sum, mul_sum]
      rfl

def kernel (b : Fin P → ℂ) (t : ℤ) := ∑ d, b d * character d t

def correlation (u : Fin N → ℂ) (k : ℤ) :=
  ∑ i, ∑ j, if diff i j = k then u i * conj (u j) else 0

def joint (a K : ℤ → ℂ) (u : Fin N → ℂ) :=
  ∑ i, ∑ j, ∑ r, ∑ s, if diff i j = diff r s then
    a (diff i j) * K (diff i r) * (u i * conj (u j) * (conj (u r) * u s)) else 0

/-- Interchanging the middle two indices exchanges the windows. -/
theorem duality (a K : ℤ → ℂ) (u : Fin N → ℂ) : joint a K u = joint K a u := by
  unfold joint
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => sum_congr rfl fun j _ => sum_congr rfl fun s _ => ?_
  have he : diff i j = diff r s ↔ diff i r = diff j s := by unfold diff; omega
  simp only [he]
  split
  · ring
  · rfl

lemma norm_cast (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma delay_sum (a : ℤ → ℂ) (g : Fin N → Fin N → ℂ) :
    ∑ k ∈ delays N, a k * ((‖∑ i, ∑ j, if diff i j = k then g i j else 0‖^2 : ℝ) : ℂ) =
    ∑ i, ∑ j, ∑ r, ∑ s, if diff i j = diff r s then
      a (diff i j) * (g i j * conj (g r s)) else 0 := by
  simp only [norm_cast, map_sum, apply_ite (conj : ℂ → ℂ), map_zero, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single_of_mem (diff i j) (in_delays i j)]
  · by_cases h : diff i j = diff r s
    · simp [h]
    simp [h, Ne.symm h]
  · intro k _ hk
    simp [Ne.symm hk]

theorem all_delay (a : ℤ → ℂ) (u : Fin N → ℂ) :
    joint a (fun _ => 1) u = ∑ k ∈ delays N, a k * ((‖correlation u k‖^2 : ℝ) : ℂ) := by
  rw [show (∑ k ∈ delays N, a k * ((‖correlation u k‖^2 : ℝ) : ℂ)) =
    _ from delay_sum a (fun i j => u i * conj (u j))]
  simp [joint]

lemma separable (a : ℤ → ℂ) (b : Fin P → ℂ) (u : Fin N → ℂ) :
    ∑ k ∈ delays N, ∑ d, a k * b d * ((‖ambiguity u k d‖^2 : ℝ) : ℂ) = joint a (kernel b) u := by
  rw [sum_comm]
  have e (d : Fin P) :
      ∑ k ∈ delays N, a k * b d * ((‖ambiguity u k d‖^2 : ℝ) : ℂ) =
        ∑ i, ∑ j, ∑ r, ∑ s, if diff i j = diff r s then
          a (diff i j) * (b d * character d (diff i r)) *
            (u i * conj (u j) * (conj (u r) * u s)) else 0 := by
    simp_rw [expand]
    rw [delay_sum (fun k => a k * b d) (fun i j => u i * conj (u j) * character d i.val)]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    split
    · rw [← character_sub, map_mul, map_mul, starRingEnd_self_apply]
      ring
    · rfl
  simp_rw [e]
  unfold joint
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : diff i j = diff r s <;> simp [h,kernel,mul_sum,sum_mul]

theorem doppler_dual (b : Fin P → ℂ) (u : Fin N → ℂ) :
    ∑ k ∈ delays N, ∑ d, b d * ((‖ambiguity u k d‖^2 : ℝ) : ℂ) =
      ∑ k ∈ delays N, kernel b k * ((‖correlation u k‖^2 : ℝ) : ℂ) := by
  simpa only [one_mul, duality (fun _ => 1) (kernel b), all_delay (kernel b) u] using
    separable (fun _ => 1) b u

end
end OFDMISAC.Paper1.Ambiguity

#print axioms OFDMISAC.Paper1.Ambiguity.plane_reduction
#print axioms OFDMISAC.Paper1.Ambiguity.duality
#print axioms OFDMISAC.Paper1.Ambiguity.separable
#print axioms OFDMISAC.Paper1.Ambiguity.doppler_dual
