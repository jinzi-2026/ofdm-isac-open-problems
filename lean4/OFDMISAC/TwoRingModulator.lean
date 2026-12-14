import TwoRingAlphabet
import RangingSpread

/-! # An explicit unitary perturbation of OFDM

For Theorem R1a we rotate the constant direction and fix its orthogonal
complement. In frequency coordinates this has the form I + alpha * 11^T.
Unlike a pairing of bins it uses the same expression for both parities.
-/

namespace OFDMISAC.Paper2.Ranging.Rings
open Finset Matrix Filter
open scoped Matrix ComplexConjugate Topology
noncomputable section

variable {N : ℕ}

def turn (t : ℝ) := (1 + (t : ℂ) * Complex.I) / (1 - (t : ℂ) * Complex.I)

def alpha (N : ℕ) (t : ℝ) := (turn t - 1) / (N : ℂ)

def mix (N : ℕ) (t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => (if i = j then 1 else 0) + alpha N t

def waveform (N : ℕ) (t : ℝ) := Paper1.idftMatrix N * mix N t

private lemma den_ne (t : ℝ) : 1 - (t : ℂ) * Complex.I ≠ 0 := by
  intro h
  have e := congrArg Complex.re h
  simp at e

lemma turn_norm (t : ℝ) : ‖turn t‖ = 1 := by
  have e : conj (1 - (t : ℂ) * Complex.I) = 1 + (t : ℂ) * Complex.I := by simp
  rw [turn, norm_div, ← e, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr (den_ne t))]

lemma alpha_ne (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t) : alpha N t ≠ 0 := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  refine div_ne_zero (sub_ne_zero.mpr ?_) hn
  intro he
  rw [turn, div_eq_iff (den_ne t), one_mul] at he
  have eq := congrArg Complex.im he
  simp at eq
  linarith

@[simp] lemma alpha_zero (N : ℕ) : alpha N 0 = 0 := by simp [alpha, turn]

lemma continuous_alpha (N : ℕ) : Continuous (alpha N) := by
  unfold alpha turn
  exact ((Continuous.div (by fun_prop) (by fun_prop) den_ne).sub continuous_const).div_const _

theorem mix_unitary (hN : 2 ≤ N) (t : ℝ) : Paper1.IsUnitaryMatrix N (mix N t) := by
  let z := alpha N t
  have hp : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have e : 1 + N * z = turn t := by
    unfold z alpha
    rw [mul_div_cancel₀ _ hp]
    ring
  have he : z + conj z + N * (conj z * z) = 0 := by
    have h : turn t * conj (turn t) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, turn_norm]
      norm_num
    rw [← e, map_add, map_mul, map_natCast, map_one] at h
    apply mul_left_cancel₀ hp
    rw [mul_zero]
    exact (show _ = (1 + (N : ℂ) * z) * (1 + N * conj z) - 1 by ring).trans (sub_eq_zero.mpr h)
  have hm : (mix N t)ᴴ * mix N t = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have heq (k : Fin N) :
        (mix N t)ᴴ i k * mix N t k j =
        (if k = i then (if k = j then 1 else 0) else 0) +
        (if k = i then z else 0) + (if k = j then conj z else 0) + conj z * z := by
      simp only [Matrix.conjTranspose_apply, Complex.star_def, mix, map_add, z]
      split_ifs <;> simp <;> ring
    simp_rw [heq]
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Matrix.one_apply]
    rw [add_assoc, add_assoc, ← add_assoc z, he, add_zero]
  exact ⟨hm,mul_eq_one_comm.mp hm⟩

theorem waveform_unitary (hN : 2 ≤ N) (t : ℝ) :
    Paper1.IsUnitaryMatrix N (waveform N t) := by
  have hm := mix_unitary hN t
  have hd := Paper1.L1_2_idft_is_unitary N (by omega)
  unfold waveform Paper1.IsUnitaryMatrix
  rw [Matrix.conjTranspose_mul]
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Paper1.idftMatrix N)ᴴ, hd.1, Matrix.one_mul, hm.1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (mix N t), hm.2, Matrix.one_mul, hd.2]

@[simp] theorem waveform_zero (N : ℕ) : waveform N 0 = Paper1.idftMatrix N := by
  have h : mix N 0 = 1 := by ext i j; simp [mix, Matrix.one_apply]
  rw [waveform, h, Matrix.mul_one]

def amp (t e : ℝ) (x : Word N) (i : Fin N) :=
  raw e (x i) + alpha N t * ∑ j, raw e (x j)

def profile (t e : ℝ) (x : Word N) (i : Fin N) := ‖amp t e x i‖ ^ 2

lemma profile_nn (t e : ℝ) (x : Word N) (i : Fin N) : 0 ≤ profile t e x i := sq_nonneg _

@[simp] lemma profile_zero (e : ℝ) (x : Word N) (i : Fin N) :
    profile 0 e x i = ‖raw e (x i)‖ ^ 2 := by simp [profile,amp]

theorem waveform_powers (hN : 2 ≤ N) (t e : ℝ) (x : Word N) :
    powers (law e).sym (waveform N t) x = fun i => scale e ^ 2 * profile t e x i := by
  have hd := Paper1.L1_2_idft_is_unitary N (by omega)
  have htr : transform (waveform N t) = mix N t := by
    rw [transform, waveform, ← Matrix.mul_assoc, hd.1, Matrix.one_mul]
  funext i
  rw [powers, htr, profile]
  have eq : ∑ j, mix N t i j * (law e).sym (x j) = (scale e : ℂ) * amp t e x i := by
    simp only [mix, law, add_mul, sum_add_distrib, ite_mul, zero_mul, one_mul, sum_ite_eq,
      mem_univ, ↓reduceIte, amp, ← mul_sum]
    ring
  rw [eq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end
end OFDMISAC.Paper2.Ranging.Rings

#print axioms OFDMISAC.Paper2.Ranging.Rings.mix_unitary
#print axioms OFDMISAC.Paper2.Ranging.Rings.waveform_unitary
#print axioms OFDMISAC.Paper2.Ranging.Rings.waveform_powers
