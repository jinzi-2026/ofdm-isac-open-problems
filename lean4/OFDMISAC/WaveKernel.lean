import WaveSeries
import PhaseTorus

/-! # Paper 3, Q and the trigonometric kernel
The angle uses ordinary differences of the original subcarrier indices.
In particular the complex factor has a negative exponent. -/
namespace OFDMISAC.Paper3.Wave
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1 OFDMISAC.Paper1.Guard OFDMISAC.Paper1.Ambiguity
open OFDMISAC.Paper1.Fourier (truncated)
noncomputable section
variable {N M : ℕ}

open OFDMISAC.Paper3.Phase
open Real
def cis (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)
def half (i j : Fin N) : ℝ := π * ((i.val:ℝ)-j.val)/N

lemma cis_norm (x : ℝ) : ‖cis x‖ = 1 := by simp [cis]
lemma cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  rw [cis,cis,cis,Complex.ofReal_add,add_mul,Complex.exp_add]
lemma cis_conj (x : ℝ) : conj (cis x) = cis (-x) := by
  simp only [cis,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    Complex.ofReal_neg,neg_mul,mul_neg]
lemma cis_re (x : ℝ) : (cis x).re = cos x := by
  rw [cis,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
lemma cis_pow (x : ℝ) (n : ℕ) : cis x ^ n = cis (n*x) := by
  rw [cis,cis,← Complex.exp_nat_mul,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]

lemma ratio (i j : Fin N) : root i * conj (root j) = cis (2 * half i j) := by
  rw [root,root,← Complex.exp_conj,← Complex.exp_add,cis,half]
  congr 1
  simp only [map_div₀,map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,
    map_natCast,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_ofNat,
    Complex.ofReal_natCast]
  ring

lemma sin_ne (i j : Fin N) (h : i ≠ j) : (sin (half i j) : ℂ) ≠ 0 := by
  let : NeZero N := NeZero.mk (Fin.pos i).ne'
  have hl : 0 < (i-j).val := Nat.pos_of_ne_zero (fun e =>
    h (sub_eq_zero.mp (Fin.ext e)))
  have h1 := sine_pos _ hl (i-j).isLt
  have h2 : 0 < sin (half i j)^4 := by
    rw [half,wrapped]
    positivity
  apply Complex.ofReal_ne_zero.mpr
  intro he
  simp [he] at h2

lemma cis_square (x : ℝ) :
    (1 - cis (2*x))^2 = -4 * (sin x:ℂ)^2 * cis (2*x) := by
  have h : 1 - cis (2*x) = (-2 * (sin x:ℂ) * Complex.I) * cis x := by
    have e : cis (-x) - cis x = -2 * (sin x:ℂ) * Complex.I := by
      simp only [cis,Complex.exp_mul_I,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg,
        Complex.ofReal_sin]
      ring
    rw [← e,sub_mul,← cis_add,← cis_add,neg_add_cancel,two_mul]
    simp [cis]
  rw [h,mul_pow,mul_pow,Complex.I_sq,cis_pow x]
  push_cast
  ring

theorem idft_Q (i j : Fin N) (h : i ≠ j) :
    Q (ofdm N) i j = cis (-2 * half i j) / (N * (sin (half i j):ℂ)^2) := by
  have hn := Fin.pos i
  have hz : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs := sin_ne i j h
  have hc : cis (2*half i j) ≠ 0 := Complex.exp_ne_zero _
  have ht := cis_square (half i j)
  have hne : root i * conj (root j) ≠ 1 := by
    rw [ratio]
    intro he
    rw [he,sub_self] at ht
    rw [Complex.ofReal_sin] at hs
    simp at ht
    exact hs ht
  rw [q_rational hn i j hne,ratio,ht]
  have e : cis (-2 * half i j) * cis (2 * half i j) = 1 := by
    rw [← cis_add,neg_mul,neg_add_cancel]
    simp [cis]
  field_simp
  rw [neg_mul] at e
  linear_combination -e

end
end OFDMISAC.Paper3.Wave

#print axioms OFDMISAC.Paper3.Wave.ratio
#print axioms OFDMISAC.Paper3.Wave.cis_square
#print axioms OFDMISAC.Paper3.Wave.idft_Q
