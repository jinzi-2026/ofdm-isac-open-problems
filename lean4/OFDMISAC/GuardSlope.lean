import GuardFold

/-! # The two Fourier selection rules for a row variation of the IDFT

A term survives the sums over the transmit and observation grids precisely
when its two integer frequencies vanish modulo N and M respectively.
-/
namespace OFDMISAC.Paper1.Guard
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Ambiguity
noncomputable section
variable {N M : ℕ}

lemma roots (hn : 0 < N) (k : ℤ) :
    ∑ j : Fin N, character j k = if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  let r := bin hn k
  have hr : (r.val : ℤ) ∈ delays N := by rw [delays,mem_Ioo]; omega
  have he : (r.val : ℤ) = 0 ↔ (N : ℤ) ∣ k := by
    rw [show (r.val : ℤ) = _ from bin_val hn k,Int.dvd_iff_emod_eq_zero]
  have hh := grid_kernel le_rfl _ hr
  simp only [kernel,one_mul,he] at hh
  simpa only [r,character_bin] using hh

def atom (d : Fin M) (j i k : Fin N) := character d i.val * conj (character j k.val)
def plane (d : Fin M) (j : Fin N) := ∑ i, atom d j i i

def slope (M : ℕ) (p q : Fin N) : ℝ :=
  ∑ j, ∑ d : Fin M, (plane d j * conj (plane d j) * plane d j * conj (atom d j p q)).re

def freq (i r k p : Fin N) : ℤ := (i.val : ℤ) - r.val - ((p.val : ℤ) - k.val)
def term (M : ℕ) (p q i r k : Fin N) : ℝ :=
  if (M : ℤ) ∣ freq i r k p ∧ (N : ℤ) ∣ freq i r k q then (M : ℝ)*N else 0

private lemma expand_atom (d : Fin M) (j i r k p q : Fin N) :
    atom d j i i * conj (atom d j r r) * atom d j k k * conj (atom d j p q) =
      character d (freq i r k p) * conj (character j (freq i r k q)) := by
  unfold atom freq
  rw [← character_diff,← character_diff j,← character_diff d,← character_diff d,
      ← character_diff j,← character_diff j]
  simp only [map_mul,starRingEnd_self_apply]
  ring

private lemma selection (hm : 0 < M) (hn : 0 < N) (p q i r k : Fin N) :
    ∑ j, ∑ d : Fin M, (atom d j i i * conj (atom d j r r) * atom d j k k *
      conj (atom d j p q)).re = term M p q i r k := by
  simp only [expand_atom,← Complex.re_sum,← sum_mul,← mul_sum,← map_sum,roots hn,roots hm]
  unfold term
  split_ifs <;> simp_all

theorem slope_eq (hm : 0 < M) (hn : 0 < N) (p q : Fin N) :
    slope M p q = ∑ i, ∑ r, ∑ k, term M p q i r k := by
  have expand (d : Fin M) (j : Fin N) :
      (plane d j * conj (plane d j) * plane d j * conj (atom d j p q)).re =
        ∑ i, ∑ r, ∑ k, (atom d j i i * conj (atom d j r r) * atom d j k k *
          conj (atom d j p q)).re := by
    unfold plane
    rw [map_sum,sum_mul_sum]
    simp only [sum_mul,Complex.re_sum]
    simp only [mul_sum,sum_mul,Complex.re_sum]
  unfold slope
  simp_rw [expand,← selection hm hn]
  conv_lhs =>
    enter [2,j]
    rw [sum_comm]
    enter [2,i]
    rw [sum_comm]
    enter [2,r]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]

theorem row_asymmetry (h : N < M) (hl : M < 2*N-1)
    (z g : Fin N) (hz : z.val = 0) (hg : g.val = M-N) :
    slope M g z = 0 ∧ 0 < slope M z g := by
  have hn : 0 < N := by omega
  have hm : 0 < M := by omega
  rw [slope_eq hm hn,slope_eq hm hn]
  constructor
  · refine sum_eq_zero fun i _ => sum_eq_zero fun r _ => sum_eq_zero fun k _ => ?_
    unfold term freq
    split
    · next e =>
      obtain ⟨h1,h2⟩ := e
      let v : ℤ := (i.val : ℤ)-r.val+k.val
      have hd : (M : ℤ) ∣ v-g.val := by
        convert h1 using 1
        unfold v
        ring
      have hn' : (N : ℤ) ∣ v := by
        convert h2 using 1
        unfold v
        omega
      have hv : v = 0 ∨ v = N := by
        by_cases ht : v < N
        · left
          exact small_multiple hn' (by unfold v; omega) ht
        · have := small_multiple (dvd_sub hn' (dvd_refl (N : ℤ))) (by omega)
            (by unfold v; omega)
          right; omega
      have := small_multiple hd (by omega) (by omega)
      omega
    · rfl
  · let i : Fin N := ⟨N-1,by omega⟩
    let k : Fin N := ⟨M-(N-1),by omega⟩
    have he : freq i z k z = (M : ℤ) ∧ freq i z k g = (N : ℤ) := by
      simp only [freq,i,k]; omega
    have hp : 0 < term M z g i z k := by
      simp only [term,he.1,he.2,dvd_refl,and_self,↓reduceIte]
      positivity
    have ha (x y w : Fin N) : 0 ≤ term M z g x y w := by unfold term; split <;> positivity
    exact sum_pos' (fun x _ => sum_nonneg fun y _ => sum_nonneg fun w _ => ha x y w)
      ⟨i,mem_univ _,sum_pos' (fun y _ => sum_nonneg fun w _ => ha i y w)
        ⟨z,mem_univ _,sum_pos' (fun w _ => ha i z w) ⟨k,mem_univ _,hp⟩⟩⟩


end
end OFDMISAC.Paper1.Guard

#print axioms OFDMISAC.Paper1.Guard.slope_eq
#print axioms OFDMISAC.Paper1.Guard.row_asymmetry
