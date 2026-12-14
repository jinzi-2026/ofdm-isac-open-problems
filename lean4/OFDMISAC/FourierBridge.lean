import Paper1_CPFreeComplete

/-! # Truncated Fourier fourth powers and aperiodic correlation

The transform below is the adjoint of the normalized IDFT, restricted to
its first N columns. The autocorrelation identity holds for arbitrary
complex input, before any unitary or constellation assumptions.
-/

namespace OFDMISAC.Paper1.Fourier
open Finset Matrix
open scoped Matrix ComplexConjugate
noncomputable section

/-- Reindex the strict lower triangle by the positive difference of the indices. -/
private lemma triangle (g : ℕ → ℕ → ℂ) (N : ℕ) :
    (∑ i ∈ range N, ∑ j ∈ range i, g i j) =
      ∑ k ∈ range N, ∑ j ∈ range (N - (k+1)), g (j + (k+1)) j := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (f := fun k => ∑ j ∈ range (n+1-(k+1)), g (j+(k+1)) j)]
    simp only [tsub_self, range_zero, sum_empty, add_zero]
    rw [← sum_range_reflect (fun j => g n j) n, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have h := mem_range.mp hk
    rw [show n + 1 - (k+1) = n - (k+1) + 1 by omega, sum_range_succ,
      show n - (k+1) + (k+1) = n by omega]
    congr 2
    omega

private lemma split_square (g : ℕ → ℕ → ℂ) (N : ℕ) :
    (∑ i ∈ range N, ∑ j ∈ range N, g i j) =
      (∑ i ∈ range N, g i i) + (∑ i ∈ range N, ∑ j ∈ range i, g i j) +
      ∑ i ∈ range N, ∑ j ∈ range i, g j i := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    simp_rw [sum_range_succ (f := g _) (n := n)]
    rw [sum_add_distrib, ih, sum_range_succ (fun i => g i i),
      sum_range_succ (fun i => ∑ j ∈ range i, g i j),
      sum_range_succ (fun i => ∑ j ∈ range i, g j i)]
    ring

private def wave (M k n : ℕ) : ℂ :=
  Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (k : ℂ) / (M : ℂ)))

private lemma wave_zero (M k : ℕ) : wave M k 0 = 1 := by simp [wave]

private lemma wave_diff (M k j t : ℕ) :
    wave M k (j+t) * conj (wave M k j) = wave M k t := by
  unfold wave
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [Nat.cast_add, map_neg, map_div₀, map_mul, map_natCast, Complex.conj_ofReal,
    Complex.conj_I, map_ofNat]
  ring

private lemma wave_reflect {M : ℕ} (hM : 0 < M) (k t : ℕ) (ht : t ≤ M) :
    wave M k (M-t) = conj (wave M k t) := by
  have h0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hper : wave M k M = 1 := by
    unfold wave
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨-(k : ℤ), ?_⟩
    push_cast
    field_simp
  have h := wave_diff M k t (M-t)
  rw [Nat.add_sub_of_le ht, hper, one_mul] at h
  exact h.symm

private lemma star_dot {M : ℕ} (x : Fin M → ℂ) :
    (star x ⬝ᵥ x).re = ∑ k, ‖x k‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma parseval {M : ℕ} (hM : 0 < M) (x : Fin M → ℂ) :
    (∑ k, ‖((idftMatrix M)ᴴ *ᵥ x) k‖ ^ 2) = ∑ k, ‖x k‖ ^ 2 := by
  rw [← star_dot, ← star_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    conjTranspose_conjTranspose, (L1_2_idft_is_unitary M hM).2, one_mulVec]

private def lags (N : ℕ) (u : ℕ → ℂ) (t : ℕ) : ℂ :=
  if t < N then aperiodicACF N u t else conj (aperiodicACF N u (2*N-t))

private lemma split_lags {G : Type} [AddCommMonoid G] {N : ℕ} (hN : 0 < N)
    (g : ℕ → ℂ → G) (hg : g N 0 = 0) (u : ℕ → ℂ) :
    (∑ i ∈ range (2*N), g i (lags N u i)) =
      g 0 (aperiodicACF N u 0) +
      (∑ k ∈ range N, g (k+1) (aperiodicACF N u (k+1))) +
      ∑ k ∈ range N, g (2*N-(k+1)) (conj (aperiodicACF N u (k+1))) := by
  rw [show 2*N = N+N by omega, sum_range_add]
  congr 1
  · have es : (∑ i ∈ range N, g i (lags N u i)) =
        ∑ i ∈ range N, g i (aperiodicACF N u i) :=
      sum_congr rfl (fun i hi => by simp [lags, mem_range.mp hi])
    have en : aperiodicACF N u N = 0 := by simp [aperiodicACF]
    have ee := sum_range_succ' (fun i => g i (aperiodicACF N u i)) N
    rw [sum_range_succ, en, hg, add_zero, add_comm _ (g 0 _)] at ee
    exact es.trans ee
  · rw [← sum_range_reflect (fun i => g (N+i) (lags N u (N+i))) N]
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    simp only [lags, show ¬ N + N - (i+1) < N by omega, ↓reduceIte,
      show 2*N - (N+N-(i+1)) = i+1 by omega, show N + (N-1-i) = N+N-(i+1) by omega]

private def raw (N M k : ℕ) (u : ℕ → ℂ) := ∑ n ∈ range N, wave M k n * u n

private lemma power_spectrum {N : ℕ} (hN : 0 < N) (k : ℕ) (u : ℕ → ℂ) :
    raw N (2*N) k u * conj (raw N (2*N) k u) = raw (2*N) (2*N) k (lags N u) := by
  let g := fun i j => (wave (2*N) k i * u i) * conj (wave (2*N) k j * u j)
  have diff : ∀ j t, g (j+t) j = wave (2*N) k t * (u (j+t) * conj (u j)) := by
    intro j t
    dsimp only [g]
    rw [map_mul, ← wave_diff (2*N) k j t]
    ring
  have diag : (∑ i ∈ range N, g i i) = wave (2*N) k 0 * aperiodicACF N u 0 := by
    unfold aperiodicACF
    rw [Nat.sub_zero, mul_sum]
    exact sum_congr rfl fun i _ => diff i 0
  unfold raw
  rw [map_sum, sum_mul]
  simp_rw [mul_sum]
  change (∑ i ∈ range N, ∑ j ∈ range N, g i j) = _
  rw [split_square, diag, triangle g, triangle (fun i j => g j i),
    split_lags hN (fun i z => wave (2*N) k i * z) (mul_zero _) u]
  congr 1
  · congr 1
    refine sum_congr rfl fun t _ => ?_
    simp only [aperiodicACF, mul_sum, diff]
  · refine sum_congr rfl fun t ht => ?_
    have h := mem_range.mp ht
    rw [wave_reflect (by omega) k (t+1) (by omega), ← map_mul]
    unfold aperiodicACF
    rw [mul_sum, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← diff]
    dsimp only [g]
    conv_rhs => rw [map_mul, starRingEnd_self_apply, mul_comm]

private def scale (M : ℕ) : ℂ := ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ)

private lemma entry {M : ℕ} (k n : Fin M) :
    (idftMatrix M)ᴴ k n = scale M * wave M k n := by
  rw [conjTranspose_apply]
  unfold idftMatrix scale wave
  rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_div₀, map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

private lemma lag_energy {N : ℕ} (hN : 0 < N) (u : ℕ → ℂ) :
    (∑ i ∈ range (2*N), ‖lags N u i‖ ^ 2) =
      ‖aperiodicACF N u 0‖ ^ 2 +
      ∑ t ∈ Icc 1 (N-1), 2 * ‖aperiodicACF N u t‖ ^ 2 := by
  rw [split_lags hN (fun _ z => ‖z‖ ^ 2) (by simp) u]
  simp only [RCLike.norm_conj, add_assoc]
  rw [← sum_add_distrib]
  have er : Icc 1 (N-1) = Ico 1 N := by
    ext a
    simp only [mem_Icc, mem_Ico]
    omega
  rw [er, sum_Ico_eq_sum_range]
  congr 1
  let f : ℕ → ℝ := fun k => 2 * ‖aperiodicACF N u (k+1)‖ ^ 2
  have ee := sum_range_succ f (N-1)
  have hzero : f (N-1) = 0 := by
    simp [f, show N-1+1=N by omega, aperiodicACF]
  rw [show N-1+1=N by omega, hzero, add_zero] at ee
  simp only [← two_mul, Nat.add_comm 1]
  exact ee

private lemma dft_lags {N : ℕ} (k : Fin (2*N)) (u : ℕ → ℂ) :
    ((idftMatrix (2*N))ᴴ *ᵥ fun t => lags N u t.val) k =
      scale (2*N) * raw (2*N) (2*N) k.val (lags N u) := by
  rw [mulVec, dotProduct, raw, ← Fin.sum_univ_eq_sum_range
    (fun n => wave (2*N) k.val n * lags N u n) (2*N), mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [entry, mul_assoc]

private lemma scale_sq {M : ℕ} (hM : 0 < M) : ‖scale M‖ ^ 2 = 1 / (M : ℝ) := by
  have hp : (0 : ℝ) < M := by exact_mod_cast hM
  rw [scale, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt hp.le]

/-- The first N columns of the unitary 2N-point DFT. -/
def truncated (N : ℕ) : Matrix (Fin (2*N)) (Fin N) ℂ :=
  fun k n => (idftMatrix (2*N))ᴴ k (Fin.castLE (by omega : N ≤ 2*N) n)

def transform (N : ℕ) (u : ℕ → ℂ) (k : Fin (2*N)) :=
  ∑ n : Fin N, truncated N k n * u n.val

private lemma transform_raw {N : ℕ} (k : Fin (2*N)) (u : ℕ → ℂ) :
    transform N u k = scale (2*N) * raw N (2*N) k.val u := by
  rw [transform, raw, ← Fin.sum_univ_eq_sum_range (fun n => wave (2*N) k.val n * u n) N,
    mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [truncated, entry, mul_assoc]
  rfl

/-- Parseval identity for the zero-padded complex sequence. -/
theorem column_fourth_eq {N : ℕ} (hN : 0 < N) (u : ℕ → ℂ) :
    (∑ k, ‖transform N u k‖ ^ 4) =
      1 / (2 * (N : ℝ)) * (‖aperiodicACF N u 0‖ ^ 2 +
        ∑ t ∈ Icc 1 (N-1), 2 * ‖aperiodicACF N u t‖ ^ 2) := by
  have hM : 0 < 2*N := by omega
  rw [← lag_energy hN, ← Fin.sum_univ_eq_sum_range (fun i => ‖lags N u i‖ ^ 2) (2*N),
    ← parseval hM (fun t => lags N u t.val), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [dft_lags, ← power_spectrum hN, transform_raw]
  simp only [norm_mul, RCLike.norm_conj]
  rw [show (4 : ℕ) = 2*2 by decide, pow_mul, mul_pow, mul_pow (‖scale (2*N)‖),
    scale_sq hM]
  push_cast
  ring

/-- Entrywise fourth-power sum of the actual rectangular matrix product. -/
def fourth (N : ℕ) (U : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ j, ∑ k, ‖(truncated N * U) k j‖ ^ 4

theorem fourth_eq_cpFreeL4Mat (N : ℕ) (hN : 0 < N) (U : Matrix (Fin N) (Fin N) ℂ) :
    fourth N U = cpFreeL4Mat N U := by
  unfold fourth cpFreeL4Mat
  rw [← Fin.sum_univ_eq_sum_range (fun j => ‖aperiodicACF N (matEntry N U j) 0‖ ^ 2 +
    ∑ t ∈ Icc 1 (N-1), 2 * ‖aperiodicACF N (matEntry N U j) t‖ ^ 2) N, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← column_fourth_eq hN]
  refine sum_congr rfl fun k _ => ?_
  have he : (truncated N * U) k j = transform N (matEntry N U j.val) k := by
    rw [Matrix.mul_apply, transform]
    refine sum_congr rfl fun n _ => ?_
    simp [matEntry, j.isLt, n.isLt]
  rw [he]

/-- A precise comparison for the EISL expression in equation (eisl). -/
theorem eisl_order_iff {N : ℕ} (hN : 0 < N) {μ : ℝ} (hμ : μ < 2)
    (U V : Matrix (Fin N) (Fin N) ℂ) :
    eislMat N μ U ≤ eislMat N μ V ↔ fourth N V ≤ fourth N U := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have hn := mul_neg_of_neg_of_pos (sub_neg.mpr hμ) hp
  rw [fourth_eq_cpFreeL4Mat N hN, fourth_eq_cpFreeL4Mat N hN, eislMat, eislMat,
    add_le_add_iff_left]
  constructor
  · intro h
    by_contra! he
    exact (not_lt_of_ge h) (mul_lt_mul_of_neg_left (sub_lt_sub_right he _) hn)
  · intro h
    exact mul_le_mul_of_nonpos_left (sub_le_sub h le_rfl) hn.le

/-- Sharp bound for the rectangular Fourier product, with IDFT attainment. -/
theorem truncated_dft_maximum {N : ℕ} (hN : 2 ≤ N) :
    IsUnitaryMatrix N (idftMatrix N) ∧
    fourth N (idftMatrix N) = (2 * (N : ℝ)^2 + 1) / (6 * (N : ℝ)) ∧
    ∀ U, IsUnitaryMatrix N U → fourth N U ≤ fourth N (idftMatrix N) := by
  have h := TS1_cp_free_ofdm_eisl_complete_resolution N hN
  simp_rw [fourth_eq_cpFreeL4Mat N (by omega : 0 < N)]
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end
end OFDMISAC.Paper1.Fourier

#print axioms OFDMISAC.Paper1.Fourier.column_fourth_eq
#print axioms OFDMISAC.Paper1.Fourier.fourth_eq_cpFreeL4Mat
#print axioms OFDMISAC.Paper1.Fourier.eisl_order_iff
#print axioms OFDMISAC.Paper1.Fourier.truncated_dft_maximum
