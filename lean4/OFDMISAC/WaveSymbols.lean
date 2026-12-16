import AperiodicSymmetry
import Mathlib.Tactic.IntervalCases

/-! # The exceptional mixed moments of a four-fold symmetric finite law

Invariance is imposed on the law, allowing repeated symbols and unequal
weights. No independence between the two real coordinates is assumed. -/
namespace OFDMISAC.Paper3.Wave
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1
open OFDMISAC.Paper1.Fourier (truncated)
open OFDMISAC.Paper2.Ranging (Law wordMass independent)
open OFDMISAC.Paper3.Hoeffding
noncomputable section
variable {A : Type} [Fintype A] {N M : ℕ} (d : Law A)

def Fourfold : Prop :=
  ∀ f : ℂ → ℂ, (∑ x, (d.p x : ℂ) * f (Complex.I * d.sym x)) =
    ∑ x, (d.p x : ℂ) * f (d.sym x)

def gamma := ∑ x, (d.p x : ℂ) * d.sym x ^ 4
def radial (k : ℕ) : ℝ := ∑ x, d.p x * (‖d.sym x‖^2)^k
def balanced (a b : ℕ) : ℂ := if a = b then (radial d a : ℂ) else 0

theorem fourfold_of_perm (e : Equiv.Perm A) (hs : ∀ a, d.sym (e a) = Complex.I * d.sym a)
    (hp : ∀ a, d.p (e a) = d.p a) : Fourfold d := by
  intro f
  simpa only [hs,hp] using Equiv.sum_comp e (fun a => (d.p a : ℂ) * f (d.sym a))

lemma twist (w : ℂ) (a b : ℕ) :
    mixed d w a b = w^a * conj w^b * mixed d 1 a b := by
  rw [mixed,mixed,mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  simp only [map_mul,mul_pow,one_mul]
  ring

lemma diagonal_moment (w : ℂ) (hw : ‖w‖ = 1) (a : ℕ) :
    mixed d w a a = (radial d a : ℂ) := by
  rw [twist,← mul_pow,Complex.mul_conj,Complex.normSq_eq_norm_sq,hw]
  simp only [one_pow,Complex.ofReal_one,one_mul,radial,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_pow,mixed,← mul_pow,Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

lemma vanished (hd : Fourfold d) (w : ℂ) {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4)
    (hne : a ≠ b) (h1 : ¬ (a = 4 ∧ b = 0)) (h2 : ¬ (a = 0 ∧ b = 4)) :
    mixed d w a b = 0 := by
  have he : mixed d Complex.I a b = mixed d 1 a b := by
    simpa only [mixed,one_mul] using hd (fun z => z^a * conj z^b)
  have hn : Complex.I^a * conj Complex.I^b ≠ 1 := by
    interval_cases a <;> interval_cases b <;>
      first | omega | norm_num [Complex.ext_iff,Complex.mul_re,Complex.mul_im,pow_succ]
  rw [twist] at he
  have hz := (mul_eq_zero.mp (show (Complex.I^a * conj Complex.I^b - 1) *
      mixed d 1 a b = 0 by rw [sub_mul,he,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr hn)
  rw [twist,hz,mul_zero]

theorem balanced_moment (hd : Fourfold d) {w : ℂ} (hw : ‖w‖ = 1)
    {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4)
    (h1 : ¬ (a = 4 ∧ b = 0)) (h2 : ¬ (a = 0 ∧ b = 4)) :
    mixed d w a b = balanced d a b := by
  by_cases e : a = b
  · subst b
    simp [balanced,diagonal_moment d w hw]
  simp [balanced,e,vanished d hd w ha hb e h1 h2]

theorem exceptional (w : ℂ) :
    mixed d w 4 0 = w^4 * gamma d ∧ mixed d w 0 4 = conj w^4 * conj (gamma d) ∧
    mixed d w 0 0 = 1 := by
  rw [twist,twist d w 0 4]
  simp [mixed,gamma,← Complex.ofReal_sum,d.sum_one]

end
end OFDMISAC.Paper3.Wave

#print axioms OFDMISAC.Paper3.Wave.fourfold_of_perm
#print axioms OFDMISAC.Paper3.Wave.balanced_moment
#print axioms OFDMISAC.Paper3.Wave.exceptional
