import WaveSpectrum

/-! # A finite difference evaluation of the triangle spectrum

Fold the two halves of the length 2N sum. Two summations by parts
leave boundary terms and the zero geometric sum at a nontrivial root. -/
namespace OFDMISAC.Paper3.Wave
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1 OFDMISAC.Paper1.Guard OFDMISAC.Paper1.Ambiguity
open OFDMISAC.Paper1.Fourier (truncated)
noncomputable section
variable {N M : ℕ}

def weight (N k : ℕ) : ℂ := ((k:ℂ)+1)^2 + ((N:ℂ)-1-k)^2
def delta (f : ℕ → ℂ) (k : ℕ) := f (k+1) - f k
def evalSum (N : ℕ) (f : ℕ → ℂ) (z : ℂ) := ∑ k ∈ range N, f k * z^k

theorem folded {z : ℂ} (hz : z^N = 1) : series N z = evalSum N (weight N) z := by
  have a := halves N (fun k => triangle N k * z^k)
  simp only [series,evalSum,weight,pow_two,mul_assoc]
  rw [a,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [triangle,ite_eq_left (mem_range.mp hi),triangle,ite_eq_right (show ¬ N+i < N by omega),
    Nat.cast_add,pow_add,hz]
  ring

lemma difference {z : ℂ} (hz : z^N = 1) (f : ℕ → ℂ) :
    (z-1)*evalSum N f z = f N - f 0 - z * evalSum N (delta f) z := by
  let g (k : ℕ) := f k * z^k
  have e : f N - f 0 = ∑ k ∈ range N, (g (k+1)-g k) := by
    rw [sum_range_sub]
    simp [g,hz]
  rw [e,evalSum,evalSum,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [g,delta,pow_succ]
  ring

theorem series_value {z : ℂ} (hz : z^N = 1) (hne : z ≠ 1) :
    series N z * (1-z)^2 = -4 * N := by
  have h : evalSum N (delta (delta (weight N))) z = 0 := by
    have e (k : ℕ) : delta (delta (weight N)) k = 4 := by
      simp only [delta,weight,Nat.cast_add,Nat.cast_one]
      ring
    rw [evalSum]
    simp_rw [e,← mul_sum,geom_sum_eq hne,hz,sub_self,zero_div,mul_zero]
  have h0 : weight N N - weight N 0 = 4 * N := by simp [weight]; ring
  have h1 : delta (weight N) N - delta (weight N) 0 = 4 * N := by
    simp [delta,weight]
    ring
  have ha := difference hz (weight N)
  have hb := difference hz (delta (weight N))
  rw [h0] at ha
  rw [h1,h,mul_zero,sub_zero] at hb
  rw [folded hz]
  linear_combination (z-1)*ha - z*hb

lemma root_pow (i : Fin N) : root i ^ N = 1 := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
  rw [root,← Complex.exp_nat_mul,show (N:ℂ) * (2 * Real.pi * Complex.I * i.val / N) =
      (i.val:ℂ) * (2 * Real.pi * Complex.I) by field_simp,
    Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow]

theorem q_rational (hN : 0 < N) (i j : Fin N) (h : root i * conj (root j) ≠ 1) :
    Q (ofdm N) i j = -4 / (N * (1-root i * conj (root j))^2) := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hp : (root i * conj (root j))^N = 1 := by
    rw [mul_pow,← map_pow,root_pow,root_pow,map_one,one_mul]
  have he := sub_ne_zero.mpr (Ne.symm h)
  rw [q_series hN]
  field_simp
  linear_combination series_value hp h

end
end OFDMISAC.Paper3.Wave

#print axioms OFDMISAC.Paper3.Wave.folded
#print axioms OFDMISAC.Paper3.Wave.series_value
#print axioms OFDMISAC.Paper3.Wave.q_rational
