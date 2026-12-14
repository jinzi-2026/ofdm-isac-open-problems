import HouseholderWaveform

/-! # Asymptotic performance ratio of the actual guard-one waveforms -/
namespace OFDMISAC.Paper1.Guard
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Ambiguity
noncomputable section
variable {N M : ℕ}

open Filter
open scoped Topology

private lemma normalized (hn : 2 ≤ N) :
    objective (Nat.le_succ N) (waveform N) / objective (Nat.le_succ N) (idftMatrix N) =
    (a N ^ 4 + (1-(1-a N)*(N:ℝ)⁻¹)^4 +
      (1-(N:ℝ)⁻¹)*((N:ℝ)⁻¹)^3*(1-a N)^4) /
      ((2+((N:ℝ)⁻¹)^2)/(3*(1+(N:ℝ)⁻¹))) := by
  have h : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ha : a N ^ 4 = 1/((N : ℝ)+1)^2 := by
    rw [show (4 : ℕ) = 2*2 by decide,pow_mul,a_sq,div_pow,one_pow]
  rw [waveform_value (by omega : 0 < N),idft_value hn (Nat.lt_succ_self N),Nat.cast_succ,ha]
  change householderG1Val N / ofdmG1Val N = _
  have hv : householderG1Val N / N = 1/((N:ℝ)+1)^2 +
      (1-(1-a N)*(N:ℝ)⁻¹)^4 + (1-(N:ℝ)⁻¹)*((N:ℝ)⁻¹)^3*(1-a N)^4 := by
    unfold householderG1Val a
    field_simp
    ring
  have ho : ofdmG1Val N / N = (2+((N:ℝ)⁻¹)^2)/(3*(1+(N:ℝ)⁻¹)) := by
    unfold ofdmG1Val
    field_simp
  rw [← hv,← ho,div_div_div_cancel_right₀ h.ne']

theorem ratio_limit :
    Tendsto (fun n : ℕ =>
      objective (Nat.le_succ n) (waveform n) / objective (Nat.le_succ n) (idftMatrix n))
      atTop (𝓝 (3/2 : ℝ)) := by
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    linarith
  have ha : Tendsto a atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp h
    unfold a
    simpa [Function.comp_def,Real.sqrt_inv] using (Real.continuous_sqrt.tendsto (0:ℝ)).comp hh
  have h1 := tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))
  have h2 := tendsto_const_nhds (x := (2:ℝ)) (f := (atTop : Filter ℕ))
  have h3 := tendsto_const_nhds (x := (3:ℝ)) (f := (atTop : Filter ℕ))
  have ht := ((ha.pow 4).add ((h1.sub ((h1.sub ha).mul hi)).pow 4)).add
    (((h1.sub hi).mul (hi.pow 3)).mul ((h1.sub ha).pow 4))
  have hb := (h2.add (hi.pow 2)).div (h3.mul (h1.add hi)) (by norm_num)
  have he := ht.div hb (by norm_num)
  norm_num only [zero_pow (by decide : (4:ℕ) ≠ 0),zero_pow (by decide : (3:ℕ) ≠ 0),
    zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,mul_zero,zero_mul,one_pow,add_zero,zero_add,
    mul_one,one_div,inv_div] at he
  exact he.congr' ((eventually_ge_atTop 2).mono fun n hn => (normalized hn).symm)


end
end OFDMISAC.Paper1.Guard

#print axioms OFDMISAC.Paper1.Guard.ratio_limit
