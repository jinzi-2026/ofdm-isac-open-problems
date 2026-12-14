import CyclicGuard

/-! # Aliasing and the value at the IDFT

The objective times M is the sum of all pairs of signed lags that
coincide modulo M. At the IDFT their column sum also requires a
coincidence modulo N. For M > N no nontrivial pair can satisfy both.
-/
namespace OFDMISAC.Paper1.Guard
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Ambiguity
noncomputable section
variable {N M : ℕ}

lemma small_multiple {k : ℤ} (h : (M : ℤ) ∣ k)
    (lo : -(M : ℤ) < k) (hi : k < (M : ℤ)) : k = 0 := by
  by_cases h0 : k = 0
  · exact h0
  by_cases hp : 0 < k
  · exact (not_lt.mpr (Int.le_of_dvd hp h) hi).elim
  have hm := Int.le_of_dvd (show 0 < -k by omega) (dvd_neg.mpr h)
  omega

def cross (U : Matrix (Fin N) (Fin N) ℂ) (k t : ℤ) :=
  ∑ j, correlation (fun i => U i j) k * conj (correlation (fun i => U i j) t)

theorem alias_pairs (hm : 0 < M) (U : Matrix (Fin N) (Fin N) ℂ) :
    (total hm U : ℂ) =
      ∑ k ∈ delays N, ∑ t ∈ delays N, if bin hm k = bin hm t then cross U k t else 0 := by
  have e (u : Fin N → ℂ) :
      ((∑ l, ‖cyclic hm u l‖^2 : ℝ) : ℂ) =
        ∑ k ∈ delays N, ∑ t ∈ delays N,
          if bin hm k = bin hm t then correlation u k * conj (correlation u t) else 0 := by
    simp only [Complex.ofReal_sum,norm_cast,cyclic,map_sum,apply_ite (conj : ℂ → ℂ),
      map_zero,sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    simp [ite_mul,eq_comm (a := bin hm t)]
  rw [total,Complex.ofReal_sum]
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  by_cases e : bin hm k = bin hm t <;> simp [cross,e]

lemma no_alias (hm : 0 < M) (h : 2*N-1 ≤ M) (U : Matrix (Fin N) (Fin N) ℂ) :
    (total hm U : ℂ) = ∑ k ∈ delays N, cross U k k := by
  rw [alias_pairs]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_eq_single_of_mem k hk]
  · simp
  · intro t ht hne
    rw [delays,mem_Ioo] at hk ht
    have h' : bin hm k ≠ bin hm t := by
      intro he
      have := small_multiple ((bin_eq hm k t).mp he) (by omega) (by omega)
      omega
    simp [h']

lemma short_diff (hn : 0 < N) (h : N < M) {k t : ℤ}
    (hk : k ∈ delays N) (ht : t ∈ delays N) (hm : (M : ℤ) ∣ t-k)
    (hd : (N : ℤ) ∣ t-k) : t = k := by
  rw [delays,mem_Ioo] at hk ht
  by_cases h0 : t = k
  · exact h0
  have hx : t-k = (N : ℤ) ∨ t-k = - (N : ℤ) := by
    by_cases hp : k < t
    · left
      have ha := Int.le_of_dvd (show 0 < t-k by omega) hd
      have := small_multiple (dvd_sub hd (dvd_refl (N : ℤ))) (by omega) (by omega)
      omega
    · right
      have ha := Int.le_of_dvd (show 0 < -(t-k) by omega) (dvd_neg.mpr hd)
      have := small_multiple (dvd_add hd (dvd_refl (N : ℤ))) (by omega) (by omega)
      omega
  have := small_multiple hm (by omega) (by omega)
  omega

lemma character_diff (d : Fin N) (a b : ℤ) :
    character d a * conj (character d b) = character d (a-b) := by
  unfold character
  rw [← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp only [map_div₀,map_mul,map_neg,map_ofNat,Complex.conj_ofReal,
    Complex.conj_I,map_natCast,map_intCast,Int.cast_sub]
  ring

private lemma idft_corr (j : Fin N) (k : ℤ) :
    correlation (fun i => idftMatrix N i j) k =
      conj (character j k) * correlation (fun _ : Fin N => scale N) k := by
  have e (i : Fin N) : idftMatrix N i j = scale N * conj (character j i.val) := by
    have he := congrArg (conj : ℂ → ℂ) (entry j i)
    simpa [Matrix.conjTranspose_apply,Complex.star_def,scale] using he
  rw [correlation,correlation,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  split
  · next h =>
    rw [← h,← character_sub,e,e,map_mul,map_mul,starRingEnd_self_apply]
    ring
  · rw [mul_zero]

lemma cross_zero (hn : 0 < N) (k t : ℤ) (h : ¬ (N : ℤ) ∣ t-k) :
    cross (idftMatrix N) k t = 0 := by
  let a := correlation (fun _ : Fin N => scale N)
  have he (j : Fin N) :
      correlation (fun i => idftMatrix N i j) k * conj (correlation (fun i => idftMatrix N i j) t) =
      character j (bin hn (t-k)).val * (a k * conj (a t)) := by
    rw [idft_corr,idft_corr,map_mul,starRingEnd_self_apply,character_bin,← character_diff]
    unfold a
    ring
  let r := bin hn (t-k)
  have hr : (r.val : ℤ) ∈ delays N := by rw [delays,mem_Ioo]; omega
  have hz : (r.val : ℤ) ≠ 0 := by
    rw [show (r.val : ℤ) = _ from bin_val hn (t-k)]
    exact fun he => h (Int.dvd_of_emod_eq_zero he)
  have hh := grid_kernel le_rfl _ hr
  simp only [kernel,one_mul,hz,↓reduceIte] at hh
  unfold cross
  simp_rw [he]
  rw [← sum_mul,hh,zero_mul]

theorem idft_total (hn : 0 < N) (h : N < M) :
    (total (lt_trans hn h) (idftMatrix N) : ℂ) =
      ∑ k ∈ delays N, cross (idftMatrix N) k k := by
  rw [alias_pairs]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_eq_single_of_mem k hk]
  · simp
  · intro t ht hne
    split
    · next hbin => exact cross_zero hn k t (fun hd => hne
        (short_diff hn h hk ht ((bin_eq _ k t).mp hbin) hd))
    · rfl

end
end OFDMISAC.Paper1.Guard

#print axioms OFDMISAC.Paper1.Guard.alias_pairs
#print axioms OFDMISAC.Paper1.Guard.idft_total
