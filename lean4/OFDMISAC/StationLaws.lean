import StationFull

/-! # Conjugation on square grids and regular PSK
The grid permutation reflects the imaginary coordinate. For the negative
exponential convention of the PSK alphabet it suffices to negate the index. -/
namespace OFDMISAC.Paper3.Station
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1
open OFDMISAC.Paper2.Ranging (Law wordMass)
open OFDMISAC.Paper3.Hoeffding
open OFDMISAC.Paper3.Wave
open Real
noncomputable section
variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

open FinitePACF (axis squareQAM)
open OFDMISAC.Paper1.Ambiguity (character)

theorem grid_mirror (L : ℕ) [NeZero L] : Mirrors (Two.grid L) := by
  let e : Equiv.Perm (Fin L × Fin L) :=
    ⟨fun x => (x.1,x.2.rev), fun x => (x.1,x.2.rev), by intro x; simp,
      by intro x; simp⟩
  have h (j : Fin L) : axis j.rev = -axis j := by
    have he : (j.rev.val : ℝ) + (j.val : ℝ) + 1 = (L : ℝ) := by
      exact_mod_cast (show j.rev.val + j.val + 1 = L by rw [Fin.val_rev]; omega)
    unfold axis
    linarith
  refine mirrors_of_perm _ e ?_ (fun _ => rfl)
  intro x
  change squareQAM L (x.1,x.2.rev) = conj (squareQAM L x)
  simp only [squareQAM,h,Complex.ofReal_neg,map_div₀,map_add,map_mul,
    Complex.conj_ofReal,Complex.conj_I,neg_mul,mul_neg]

theorem psk_mirror (M : ℕ) (hm : 0 < M) : Mirrors (psk M hm) := by
  let : NeZero M := ⟨hm.ne'⟩
  refine mirrors_of_perm _ (Equiv.neg (Fin M)) ?_ (fun _ => rfl)
  intro j
  change character (-j) 1 = conj (character j 1)
  rw [character,character,← Complex.exp_conj]
  have hz : (M : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  by_cases h : j = 0
  · simp [h]
  simp only [Fin.val_neg,ite_eq_right h,Nat.cast_sub j.isLt.le,Int.cast_one,
    map_neg,map_mul,map_div₀,Complex.conj_ofReal,Complex.conj_I,map_ofNat,map_natCast,map_one]
  have e : -2 * (π:ℂ) * Complex.I * (M-j.val) * 1 / M =
      -2 * (π:ℂ) * -Complex.I * j.val * 1 / M - 2 * π * Complex.I := by
    field_simp
    ring
  rw [e,Complex.exp_sub,Complex.exp_two_pi_mul_I,div_one]

variable [NeZero N]

theorem plain_psk (M : ℕ) (hm : 0 < M) : Stationary (psk M hm) (idftMatrix N) :=
  plain _ (psk_mirror M hm)

theorem ramp_grid (L : ℕ) [NeZero L] (m : ℤ) :
    Stationary (Two.grid L) (carrier N m) := by
  have h4 : Fourfold (Two.grid L) :=
    fourfold_of_perm _ (FinitePACF.quarter L) (FinitePACF.grid_rot L) (fun _ => rfl)
  exact all_integer_ramps _ (grid_mirror L) h4 m

end
end OFDMISAC.Paper3.Station

#print axioms OFDMISAC.Paper3.Station.grid_mirror
#print axioms OFDMISAC.Paper3.Station.psk_mirror
#print axioms OFDMISAC.Paper3.Station.plain_psk
#print axioms OFDMISAC.Paper3.Station.ramp_grid
