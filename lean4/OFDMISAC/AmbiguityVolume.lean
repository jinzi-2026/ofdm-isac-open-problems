import AmbiguityPlane

/-! # Full-plane ambiguity volume

Orthogonality on the Doppler grid removes every nonzero signed delay
in the dual sum. Only P >= N is required, even when P < 2*N - 1.
-/
namespace OFDMISAC.Paper1.Ambiguity
open Finset Matrix
open scoped Matrix ComplexConjugate
noncomputable section
variable {N P : ℕ}

private lemma grid_pair (hp : 0 < P) (i j d : Fin P) :
    character d (diff i j) =
      (P : ℂ) * ((idftMatrix P)ᴴ i d * idftMatrix P d j) := by
  have hs : ((1 / Real.sqrt (P : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (P : ℝ) : ℝ) : ℂ) =
      1 / (P : ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  have hn : (P : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [Matrix.conjTranspose_apply, Complex.star_def]
  simp only [idftMatrix, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_div₀,
    map_ofNat, Complex.conj_I, map_natCast]
  rw [mul_mul_mul_comm, hs, ← Complex.exp_add, ← mul_assoc, mul_one_div_cancel hn, one_mul]
  unfold character diff
  congr 1
  push_cast
  ring

theorem grid_kernel (hp : N ≤ P) (k : ℤ) (hk : k ∈ delays N) :
    kernel (fun _ : Fin P => 1) k = if k = 0 then (P : ℂ) else 0 := by
  rw [delays, mem_Ioo] at hk
  let i : Fin P := ⟨k.toNat, by omega⟩
  let j : Fin P := ⟨(-k).toNat, by omega⟩
  have he : diff i j = k := by simp only [diff,i,j]; omega
  have hz : i = j ↔ k = 0 := by
    rw [Fin.ext_iff]
    dsimp [i,j]
    omega
  have h0 : 1 ≤ P := by omega
  unfold kernel
  simp only [one_mul, ← he, grid_pair h0 i j, ← mul_sum, ← Matrix.mul_apply,
    (L1_2_idft_is_unitary P h0).1, Matrix.one_apply]
  by_cases h : k = 0 <;> simp [he,hz,h]

lemma zero_correlation (u : Fin N → ℂ) :
    correlation u 0 = ((∑ i, ‖u i‖^2 : ℝ) : ℂ) := by
  have e (i j : Fin N) : diff i j = 0 ↔ i = j := by
    rw [diff, sub_eq_zero, Int.ofNat_inj, Fin.ext_iff]
  simp [correlation, e, ← norm_cast]

theorem volume (hp : N ≤ P) (u : Fin N → ℂ) :
    ∑ k ∈ delays N, ∑ d : Fin P, ‖ambiguity u k d‖^2 =
      (P : ℝ) * (∑ i, ‖u i‖^2)^2 := by
  by_cases hn : N = 0
  · subst N
    simp [delays]
  have hz : (0 : ℤ) ∈ delays N := by rw [delays,mem_Ioo]; omega
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  have e := doppler_dual (fun _ : Fin P => 1) u
  simp only [one_mul] at e
  rw [e, sum_eq_single_of_mem 0 hz]
  · simp only [grid_kernel hp 0 hz, ↓reduceIte, zero_correlation, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  · intro k hk h
    simp [grid_kernel hp k hk, h]

end
end OFDMISAC.Paper1.Ambiguity

#print axioms OFDMISAC.Paper1.Ambiguity.grid_kernel
#print axioms OFDMISAC.Paper1.Ambiguity.volume
