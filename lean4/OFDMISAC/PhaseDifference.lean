import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # Discrete second differences of the two phase kernels

After subtracting functions with identical second differences, periodicity
removes the slope and zero mean removes the additive constant.
-/
namespace OFDMISAC.Paper3.Phase
open Real Finset
noncomputable section

def ang (N d : ℕ) : ℝ := π * d / N

def wave (N d r : ℕ) : ℝ := cos (2*r*ang N d)

def spec (p N r : ℕ) : ℝ :=
  (∑ d ∈ range N, wave N d r / sin (ang N d)^p) / N

def lap (f : ℕ → ℝ) (k : ℕ) : ℝ := 2*f (k+1) - f k - f (k+2)

variable {N : ℕ}

lemma sine_pos (d : ℕ) (h : 0 < d) (hd : d < N) : 0 < sin (ang N d) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  apply sin_pos_of_pos_of_lt_pi
  · unfold ang
    positivity
  · unfold ang
    rw [div_lt_iff₀ hn]
    exact (mul_lt_mul_of_pos_left (by exact_mod_cast hd) pi_pos)

lemma sum_wave (d : ℕ) (h : 0 < d) (hd : d < N) :
    ∑ r ∈ range N, wave N d r = 0 := by
  let a := ang N d
  have ha : 0 < sin a := sine_pos d h hd
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  let F : ℕ → ℝ := fun r => sin (2*r*a-a)
  have step (r : ℕ) : 2*sin a * wave N d r = F (r+1) - F r := by
    change 2*sin a * cos (2*r*a) = sin (2*((r+1:ℕ):ℝ)*a-a) - sin (2*r*a-a)
    rw [Nat.cast_add,Nat.cast_one,show 2*((r:ℝ)+1)*a-a = 2*r*a+a by ring,sin_add,sin_sub]
    ring
  have e : F N = F 0 := by
    have u : 2*N*a = (d:ℝ)*(2*π) := by
      unfold a ang
      field_simp
    simp [F,u,Real.sin_nat_mul_two_pi_sub]
  suffices 2*sin a * (∑ r ∈ range N, wave N d r) = 0 from
    (mul_eq_zero.mp this).resolve_left (by positivity)
  rw [mul_sum]
  simp_rw [step]
  rw [sum_range_sub,e,sub_self]

lemma wave_symm (N d r : ℕ) : wave N d r = wave N r d := by
  unfold wave ang
  congr 1
  ring

private lemma sum_div (s : Finset ℕ) (f : ℕ → ℝ) (z : ℝ) :
    (∑ i ∈ s, f i) / z = ∑ i ∈ s, f i / z := by
  simp only [div_eq_mul_inv,sum_mul]

lemma zero_mean (N p : ℕ) (hp : 0 < p) :
    ∑ r ∈ range N, spec p N r = 0 := by
  unfold spec
  rw [← sum_div,sum_comm]
  suffices (∑ d ∈ range N, ∑ r ∈ range N, wave N d r / sin (ang N d)^p) = 0 by
    rw [this,zero_div]
  refine sum_eq_zero fun d hd => ?_
  by_cases h : d = 0
  · simp [h,ang,zero_pow hp.ne']
  rw [← sum_div,sum_wave d (by omega) (mem_range.mp hd),zero_div]

lemma spec_period (p : ℕ) (hN : 0 < N) : spec p N N = spec p N 0 := by
  have hn : (N:ℝ) ≠ 0 := by positivity
  have hw (d : ℕ) : wave N d N = wave N d 0 := by
    unfold wave ang
    rw [show 2*N*(π*d/N) = (d:ℝ)*(2*π) by field_simp]
    simp [Real.cos_nat_mul_two_pi]
  simp [spec,hw]

lemma wave_lap (N d k : ℕ) : lap (wave N d) k =
    4 * sin (ang N d)^2 * wave N d (k+1) := by
  let a := ang N d
  let b := 2*((k:ℝ)+1)*a
  unfold lap wave
  push_cast
  change 2*cos b - cos (2*k*a) - cos (2*((k:ℝ)+2)*a) = 4*sin a^2*cos b
  rw [show 2*k*a = b-2*a by unfold b; ring,
    show 2*((k:ℝ)+2)*a = b+2*a by unfold b; ring,cos_sub,cos_add,Real.cos_two_mul]
  linear_combination -4 * cos b * (sin_sq_add_cos_sq a)

lemma spec_lap (k p : ℕ) (hp : 0 < p) :
    lap (spec (p+2) N) k = 4 * spec p N (k+1) := by
  unfold lap spec
  simp only [← mul_div_assoc,← sub_div, mul_sum,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  rw [show 2*wave N d (k+1) - wave N d k - wave N d (k+2) =
        4 * sin (ang N d)^2 * wave N d (k+1) from wave_lap N d k]
  by_cases h : d = 0
  · simp [h,ang,zero_pow hp.ne']
  have hs := sine_pos d (by omega) (mem_range.mp hd)
  rw [pow_add]
  field_simp

lemma spec_two_lap (k : ℕ) (hk : k+1 < N) :
    lap (spec 2 N) k = -4 / N := by
  unfold lap spec
  simp only [← mul_div_assoc,← sub_div,mul_sum,← sum_sub_distrib]
  congr 1
  have h0 : 0 ∈ range N := mem_range.mpr (by omega)
  have hz : wave N 0 (k+1) = 1 := by simp [wave,ang]
  calc
    _ = ∑ d ∈ (range N).erase 0, 4*wave N d (k+1) := by
      rw [← add_sum_erase _ _ h0]
      simp only [show ang N 0 = 0 by simp [ang],Real.sin_zero,zero_pow,
        ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,div_zero,zero_add]
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨h,hd'⟩ := mem_erase.mp hd
      have hs := sine_pos d (by omega) (mem_range.mp hd')
      have hl := wave_lap N d k
      unfold lap at hl
      rw [hl]
      field_simp
    _ = -4 := by
      rw [← mul_sum,sum_erase_eq_sub h0,hz]
      have hw : ∑ d ∈ range N, wave N d (k+1) = 0 := by
        simp_rw [wave_symm N _ (k+1)]
        exact sum_wave _ (by omega) hk
      rw [hw]
      norm_num

theorem unique_cycle (hN : 0 < N) (f g : ℕ → ℝ)
    (h0 : ∑ r ∈ range N, f r = 0) (h1 : ∑ r ∈ range N, g r = 0)
    (hp : f N = f 0) (hq : g N = g 0)
    (hl : ∀ k, k+1 < N → lap f k = lap g k) (r : ℕ) (hr : r ≤ N) :
    f r = g r := by
  let c := f 0 - g 0
  let m := f 1 - g 1 - c
  have diff (k : ℕ) (hk : k < N) : f (k+1) - g (k+1) - (f k - g k) = m := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have h := hl k hk
      unfold lap at h
      linear_combination ih (by omega) - h
  have aff (k : ℕ) (hk : k ≤ N) : f k - g k = c + k*m := by
    induction k with
    | zero => simp [c]
    | succ k ih =>
      rw [Nat.cast_succ]
      linear_combination ih (by omega) + diff k (by omega)
  have hm : m = 0 := by
    have e := aff N le_rfl
    rw [hp,hq] at e
    apply (mul_eq_zero.mp (show (N:ℝ)*m = 0 by unfold c at e; linarith)).resolve_left
    positivity
  have hc : c = 0 := by
    have he : ∑ i ∈ range N, (f i - g i) = ∑ _i ∈ range N, c := by
      refine sum_congr rfl fun i hi => ?_
      rw [aff i (mem_range.mp hi).le,hm,mul_zero,add_zero]
    rw [sum_sub_distrib,h0,h1,sub_zero,sum_const,card_range,nsmul_eq_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (by positivity)
  exact sub_eq_zero.mp (by rw [aff r hr,hm,hc]; ring)

end
end OFDMISAC.Paper3.Phase

#print axioms OFDMISAC.Paper3.Phase.spec_lap
#print axioms OFDMISAC.Paper3.Phase.spec_two_lap
#print axioms OFDMISAC.Paper3.Phase.unique_cycle
