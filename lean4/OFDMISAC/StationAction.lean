import StationTwist
import StationSpan

/-! # A family of reflections fixing the ramped carrier

The b-th reflection conjugates the entries, reverses the column order
around b, and applies a deterministic row ramp. Wrapped frequency indices
need one additional quarter-turn power. -/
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

variable [NeZero N]

def mirror (m : ℤ) (b : Fin N) (U : Entries N) : Entries N :=
  fun k j => gain m b * step b ^ k.val * conj (U k (b-j)) * wrap m b j

theorem symmetry (hd : Mirrors d) (m : ℤ) (hm : Preserves d (quarter m))
    (b : Fin N) (U : Entries N) : cost d (mirror m b U) = cost d U := by
  let P : Equiv.Perm (Fin N) := ⟨fun j => b-j,fun j => b-j,
    fun j => sub_sub_cancel _ _,fun j => sub_sub_cancel _ _⟩
  let V : Mat N := Matrix.of (fun k j => U k (P j))
  let R : Mat N := Matrix.of (fun k j => conj (V k j))
  have ew (i : Fin N) : Preserves d (wrap m b i) := by
    unfold wrap
    split
    · exact hm
    · exact preserves_one d
  have em : Matrix.of (mirror m b U) =
      ramp (gain m b) (step b) R * diagonal (wrap m b) := by
    ext k j
    rw [Matrix.mul_diagonal]
    rfl
  rw [cost,cost,em,right_cost d (NeZero.pos N) _ _ ew,
    left_symmetry d _ (show ‖gain m b‖ = 1 from cis_norm _) (show ‖step b‖ = 1 from cis_norm _)]
  exact (reflect_cost d (NeZero.pos N) hd V).trans (column_permutation d (Matrix.of U) P)

lemma reflected_index (b j : Fin N) :
    (b-j).val + j.val = if b.val < j.val then b.val + N else b.val := by
  have h := Fin.val_add_eq_ite (b-j) j
  rw [sub_add_cancel] at h
  split at h <;> split <;> omega

omit [NeZero N] in
lemma same_wrap (m : ℤ) (i j : Fin N) :
    wrap m (i+j) i = wrap m (i+j) j := by
  unfold wrap
  rw [Fin.val_add_eq_ite]
  split <;> split <;> split <;> first | rfl | omega

theorem fixed (m : ℤ) (b : Fin N) :
    mirror m b (entries (carrier N m)) = entries (carrier N m) := by
  funext k j
  have h : gain m b * step b ^ k.val * wrap m b j =
      cis (rowRate m k * (b-j).val) * cis (rowRate m k * j.val) := by
    rw [gain_step,← cis_add,← mul_add,← Nat.cast_add,reflected_index,wrap]
    split
    · rw [Nat.cast_add,mul_add,cis_add,turn]
    · rw [mul_one]
  simp only [mirror,entries,carrier_entry,map_mul,Complex.conj_ofReal,cis_conj]
  rw [mul_right_comm, h]
  have e : cis (rowRate m k * (b-j).val) * cis (-(rowRate m k * (b-j).val)) = 1 := by
    rw [← cis_add,add_neg_cancel]
    simp [cis]
  linear_combination ((1/√(N:ℝ):ℝ):ℂ) * cis (rowRate m k * j.val) * e

end
end OFDMISAC.Paper3.Station

#print axioms OFDMISAC.Paper3.Station.symmetry
#print axioms OFDMISAC.Paper3.Station.same_wrap
#print axioms OFDMISAC.Paper3.Station.fixed
