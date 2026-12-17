import StationMirror
import WaveModes

/-! # Wrapped reflections of the frequency indices
For index b the reflection j ↦ b-j swaps any two chosen columns whose
sum is b. A wrap multiplies both swapped columns by the same fourth root.
The construction works for arbitrary integer ramps, including negative m. -/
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

def quarter (m : ℤ) := cis ((m:ℝ) * π/2)
def rowRate (m : ℤ) (k : Fin N) := (2*π*k.val + (m:ℝ)*π/2)/N
def phases (m : ℤ) (j : Fin N) := π * (m:ℝ) * j.val / (2*N)
def carrier (N : ℕ) (m : ℤ) := modulator (phases m : Fin N → ℝ)
def wrap (m : ℤ) (b j : Fin N) := if b.val < j.val then quarter m else 1
def gain (m : ℤ) (b : Fin N) := cis (phases m b)
def step (b : Fin N) := cis (2*π*b.val/N)

lemma quarter_one : quarter 1 = Complex.I := by
  unfold quarter cis
  push_cast
  rw [one_mul,Complex.exp_pi_div_two_mul_I]

lemma quarter_add (m n : ℤ) : quarter (m+n) = quarter m * quarter n := by
  rw [quarter,quarter,quarter,← cis_add]
  congr 1
  push_cast
  ring

lemma quarter_zero : quarter 0 = 1 := by simp [quarter,cis]

lemma preserves_mul {z w : ℂ} (hz : Preserves d z) (hw : Preserves d w) :
    Preserves d (z*w) := by
  intro f
  simp only [mul_assoc]
  exact (hw (fun a => f (z*a))).trans (hz f)

theorem preserves_quarter (hd : Fourfold d) (m : ℤ) : Preserves d (quarter m) := by
  have h : Preserves d (quarter 1) := quarter_one.symm ▸ (show Preserves d Complex.I from hd)
  have hi : Preserves d (quarter (-1)) := by
    intro f
    have e := h (fun a => f (quarter (-1) * a))
    simpa only [← mul_assoc,← quarter_add,neg_add_cancel,quarter_zero,one_mul] using e.symm
  induction m using Int.induction_on with
  | zero => rw [quarter_zero]; exact preserves_one d
  | succ k ih => rw [quarter_add]; exact preserves_mul d ih h
  | pred k ih => rw [sub_eq_add_neg,quarter_add]; exact preserves_mul d ih hi

lemma carrier_entry (m : ℤ) (k j : Fin N) :
    carrier N m k j = ((1/√(N:ℝ):ℝ):ℂ) * cis (rowRate m k * j.val) := by
  rw [carrier,modulator,Matrix.mul_diagonal,idft_cis,mul_assoc,← cis_add]
  unfold Phase.angle Phase.ang phases rowRate
  congr 2
  ring_nf

lemma gain_step (m : ℤ) (b k : Fin N) :
    gain m b * step b ^ k.val = cis (rowRate m k * b.val) := by
  rw [gain,step,cis_pow,← cis_add]
  unfold phases rowRate
  congr 1
  ring

lemma turn (m : ℤ) (k : Fin N) :
    cis (rowRate m k * N) = quarter m := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (Fin.pos k).ne'
  rw [rowRate,div_mul_cancel₀ _ hn,cis_add,quarter]
  have h : cis (2*π*k.val) = 1 := by
    rw [mul_comm,cis,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_mul,
      Complex.ofReal_ofNat,mul_assoc]
    exact Complex.exp_nat_mul_two_pi_mul_I _
  rw [h,one_mul]

end
end OFDMISAC.Paper3.Station

#print axioms OFDMISAC.Paper3.Station.preserves_quarter
#print axioms OFDMISAC.Paper3.Station.carrier_entry
#print axioms OFDMISAC.Paper3.Station.gain_step
#print axioms OFDMISAC.Paper3.Station.turn
