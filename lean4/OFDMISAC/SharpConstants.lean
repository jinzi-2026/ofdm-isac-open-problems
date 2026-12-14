import SingleResolvent

/-! # Sharpness of both second-order constants

Use (3 I + 4 i P) / 5 in frequency coordinates, where P swaps
two bins. This leaves every other power unchanged. The extreme bins
give the lower limit and two neighboring edge bins give the upper one.
-/
namespace OFDMISAC.Paper2.Ranging.Sharp
open Finset Matrix Filter
open scoped Matrix ComplexConjugate Topology
open OFDMISAC.Paper1 (idftMatrix IsUnitaryMatrix L1_2_idft_is_unitary matEntry)
open OFDMISAC.Paper1.Moments (Standard kurtosis)
noncomputable section

variable {N : ℕ} {A : Type} [Fintype A]

def H (p : Equiv.Perm (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  fun n k => (if n = k then 3/5 else 0) + (if n = p k then Complex.I * (4/5) else 0)

def mix (i j : Fin N) := idftMatrix N * H (Equiv.swap i j)

lemma transform_mix (hN : 2 ≤ N) (i j : Fin N) :
    transform (mix i j) = H (Equiv.swap i j) := by
  rw [transform,mix,← Matrix.mul_assoc,(L1_2_idft_is_unitary N (by omega)).1,one_mul]

lemma pair (p : Equiv.Perm (Fin N)) (i : Fin N) (f : Fin N → ℂ) :
    ∑ n, conj (H p n i) * f n = 3/5 * f i - Complex.I * (4/5) * f (p i) := by
  simp [H,apply_ite (conj : ℂ → ℂ),add_mul,ite_mul,sum_add_distrib]
  simp only [map_ofNat]
  ring

theorem unitary (hN : 2 ≤ N) (i j : Fin N) : IsUnitaryMatrix N (mix i j) := by
  let p := Equiv.swap i j
  have invol (k : Fin N) : p (p k) = k := Equiv.swap_apply_self _ _ _
  have he : (H p)ᴴ * H p = 1 := by
    ext k l
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def]
    rw [pair p k (fun n => H p n l)]
    have e : p k = l ↔ k = p l := by
      constructor
      · intro h
        rw [← h,invol]
      · intro h
        rw [h,invol]
    simp only [H,Matrix.one_apply,p.injective.eq_iff,e]
    split_ifs <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  have hu : (mix i j)ᴴ * mix i j = 1 := by
    rw [mix,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (idftMatrix N)ᴴ,
      (L1_2_idft_is_unitary N (by omega)).1,one_mul]
    exact he
  exact ⟨hu,mul_eq_one_comm.mp hu⟩

private lemma power (p : Equiv.Perm (Fin N)) (n k : Fin N) :
    ‖H p n k‖^2 = (if n = k then 9/25 else 0) + (if n = p k then 16/25 else 0) := by
  rw [H,← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  split_ifs <;> norm_num

private lemma row (hN : 2 ≤ N) (i j k : Fin N) (c : ℕ → ℝ) :
    meanFreq N (weights (mix i j)) c k.val =
      9/25 * c k.val + 16/25 * c (Equiv.swap i j k).val := by
  rw [meanFreq,← Fin.sum_univ_eq_sum_range]
  simp [weights,matEntry,transform_mix hN,power,add_mul,ite_mul,sum_add_distrib]

theorem spread_mix (hN : 2 ≤ N) (i j : Fin N) (hne : i ≠ j) (c : ℕ → ℝ) :
    dispersion (mix i j) c = 288/625 * (c i.val - c j.val)^2 := by
  have e := power_balance hN (mix i j) (unitary hN i j) c
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range] at e
  rw [eq_sub_of_add_eq e.symm,← sum_sub_distrib]
  simp_rw [row hN]
  let f := fun k : Fin N => c k.val^2 - (9/25*c k.val + 16/25*c (Equiv.swap i j k).val)^2
  have h : ∑ k ∈ ({i,j} : Finset _), f k = ∑ k, f k := by
    refine sum_subset (subset_univ _) fun k _ hk => ?_
    simp only [mem_insert,mem_singleton,not_or] at hk
    unfold f
    rw [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
    ring
  change ∑ k, f k = _
  rw [← h,sum_pair hne]
  simp only [f,Equiv.swap_apply_left,Equiv.swap_apply_right]
  ring

variable (d : Law A) (τ a b : ℝ)

def ratio (U : Matrix (Fin N) (Fin N) ℂ) :=
  (N : ℝ)^3 * Resolvent.gap d (2*(a^2+b^2)) τ a b U /
    ((2-kurtosis d) * dispersion U (freqN N))

def constantFor (s x : ℝ) := (1 + x^2/s) / (4 * Real.pi^2 * s^2)

theorem mix_ratio (hd : Standard d) (hk : kurtosis d < 2) (hb : a^2+b^2 ≠ 0)
    (hN : 2 ≤ N) (i j : Fin N) (hne : i ≠ j) :
    0 < dispersion (mix i j) (freqN N) ∧
    ratio d τ a b (mix i j) = constantFor (sigma2 N) (xN N i.val + xN N j.val) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hv := sigma_pos hN
  have hc := sub_pos.mpr hk
  have ne : freqN N i.val - freqN N j.val ≠ 0 := by
    apply sub_ne_zero.mpr
    unfold freqN
    intro h
    apply hne
    apply Fin.ext
    exact_mod_cast (div_left_inj' hn.ne').mp h
  have hs : 0 < dispersion (mix i j) (freqN N) := by
    rw [spread_mix hN i j hne]
    positivity
  have he : dispersion (mix i j) (xSq N) =
      (xN N i.val + xN N j.val)^2 * dispersion (mix i j) (freqN N) := by
    rw [spread_mix hN i j hne,spread_mix hN i j hne]
    unfold xSq xN
    ring
  refine ⟨hs,?_⟩
  rw [ratio,(Resolvent.second_order (τ := τ) d hd hk hN hb _ (unitary hN i j)).1,he,constantFor]
  field_simp

def ends (n : ℕ) := mix (N := n+2) ⟨0,by omega⟩ ⟨n+1,by omega⟩
def edge (n : ℕ) := mix (N := n+2) ⟨0,by omega⟩ ⟨1,by omega⟩

theorem realizable (n : ℕ) : IsUnitaryMatrix (n+2) (ends n) ∧ IsUnitaryMatrix (n+2) (edge n) :=
  ⟨unitary (by omega) _ _,unitary (by omega) _ _⟩

private lemma tend_small :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ)+2)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)+2) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    linarith
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp h

private lemma tend_sigma : Tendsto (fun n : ℕ => sigma2 (n+2)) atTop (𝓝 (1/12)) := by
  have h : (fun n : ℕ => sigma2 (n+2)) = fun n : ℕ => (1 - (1 / ((n : ℝ)+2))^2)/12 := by
    funext n
    unfold sigma2
    push_cast
    field_simp
  rw [h]
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (tend_small.pow 2)).div_const 12

private lemma tend_constant {g : ℕ → ℝ} {z : ℝ} (hg : Tendsto g atTop (𝓝 z)) :
    Tendsto (fun n => constantFor (sigma2 (n+2)) (g n)) atTop (𝓝 (constantFor (1/12) z)) := by
  exact (tendsto_const_nhds.add ((hg.pow 2).div tend_sigma (by norm_num))).div
    (tendsto_const_nhds.mul (tend_sigma.pow 2)) (by positivity)

/-- With one fixed alphabet, these actual Fisher gap ratios tend to
the two constants. All denominators are strictly positive. -/
theorem sharp_constants (hd : Standard d) (hk : kurtosis d < 2) (hb : a^2+b^2 ≠ 0) :
    (∀ n, 0 < dispersion (ends n) (freqN (n+2)) ∧ 0 < dispersion (edge n) (freqN (n+2))) ∧
    Tendsto (fun n => ratio d τ a b (ends n)) atTop (𝓝 (36/Real.pi^2)) ∧
    Tendsto (fun n => ratio d τ a b (edge n)) atTop (𝓝 (468/Real.pi^2)) := by
  have bot (n : ℕ) := mix_ratio d τ a b hd hk hb (N := n+2) (by omega)
    ⟨0,by omega⟩ ⟨n+1,by omega⟩ (by simp)
  have top (n : ℕ) := mix_ratio d τ a b hd hk hb (N := n+2) (by omega)
    ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp)
  refine ⟨fun n => ⟨(bot n).1,(top n).1⟩,?_,?_⟩
  · have he : (fun n => ratio d τ a b (ends n)) =
        fun n : ℕ => constantFor (sigma2 (n+2)) 0 := by
      funext n
      rw [ends,(bot n).2]
      congr 1
      unfold xN freqN
      push_cast
      field_simp
      ring
    rw [he,show 36/Real.pi^2 = constantFor (1/12) 0 by unfold constantFor; ring]
    exact tend_constant tendsto_const_nhds
  · have he : (fun n => ratio d τ a b (edge n)) =
        fun n : ℕ => constantFor (sigma2 (n+2)) (2 * (1/((n : ℝ)+2)) - 1) := by
      funext n
      rw [edge,(top n).2]
      congr 1
      unfold xN freqN
      push_cast
      field_simp
      ring
    rw [he,show 468/Real.pi^2 = constantFor (1/12) (-1) by unfold constantFor; ring]
    apply tend_constant
    simpa using (tend_small.const_mul 2).sub_const 1

end
end OFDMISAC.Paper2.Ranging.Sharp

#print axioms OFDMISAC.Paper2.Ranging.Sharp.unitary
#print axioms OFDMISAC.Paper2.Ranging.Sharp.spread_mix
#print axioms OFDMISAC.Paper2.Ranging.Sharp.realizable
#print axioms OFDMISAC.Paper2.Ranging.Sharp.sharp_constants
