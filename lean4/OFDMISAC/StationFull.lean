import StationAction

/-! # Full unitary stationarity, Paper 3

Reflect around the sum of the two column indices. This fixes the
carrier and negates that particular skew-Hermitian generator. Thus the
real differential vanishes on every generator of the full tangent space.
The plain case needs conjugation symmetry alone. -/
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

lemma mirror_put (m : ℤ) (i j : Fin N) (z : ℂ) :
    mirror m (i+j) (put (entries (carrier N m)) i j z) =
      put (entries (carrier N m)) j i (conj z) := by
  funext k l
  by_cases h : l = i
  · subst l
    have e := congrFun (congrFun (fixed m (i+j)) k) j
    simp only [mirror,add_sub_cancel_right] at e
    simp only [mirror,put,add_sub_cancel_left,↓reduceIte,map_mul,← e,same_wrap m i j]
    ring
  · have hn : i + j - l ≠ j := by
      intro he
      exact h (add_right_cancel (show l+j = i+j from
        (add_comm _ _).trans (sub_eq_iff_eq_add.mp he).symm))
    simp [mirror,put,hn,h]

lemma mirror_pair (m : ℤ) (i j : Fin N) (z : ℂ) :
    mirror m (i+j) (pair (entries (carrier N m)) i j z) =
      -pair (entries (carrier N m)) i j z := by
  have sub (U V : Entries N) :
      mirror m (i+j) (U-V) = mirror m (i+j) U - mirror m (i+j) V := by
    funext k l
    simp only [mirror,Pi.sub_apply,map_sub,mul_sub,sub_mul]
  rw [pair,sub,mirror_put,add_comm i j,mirror_put,starRingEnd_self_apply,neg_sub]

lemma reflected_line (m : ℤ) (i j : Fin N) (z : ℂ) (t : ℝ) :
    mirror m (i+j) (entries (carrier N m) + t • pair (entries (carrier N m)) i j z) =
      entries (carrier N m) + (-t) • pair (entries (carrier N m)) i j z := by
  have add (U V : Entries N) : mirror m (i+j) (U + t • V) =
      mirror m (i+j) U + t • mirror m (i+j) V := by
    funext k l
    simp only [mirror,Pi.add_apply,Pi.smul_apply,Complex.real_smul,map_add,map_mul,
      Complex.conj_ofReal]
    ring
  rw [add,fixed,mirror_pair,neg_smul,smul_neg]

theorem all_tangents (hd : Mirrors d) (m : ℤ) (hm : Preserves d (quarter m)) :
    Stationary d (carrier N m) := by
  refine of_pairs d (NeZero.pos N) _ (modulator_unitary (NeZero.pos N) _) ?_
  intro i j z t
  exact (symmetry d hd m hm (i+j) _).symm.trans (congrArg (cost d) (reflected_line m i j z t))

theorem plain (hd : Mirrors d) : Stationary d (idftMatrix N) := by
  have e : carrier N 0 = idftMatrix N := by simp [carrier,modulator,phases,cis]
  rw [← e]
  exact all_tangents d hd 0 (by rw [quarter_zero]; exact preserves_one d)

theorem all_integer_ramps (hd : Mirrors d) (h4 : Fourfold d) (m : ℤ) :
    Stationary d (modulator (fun k : Fin N => π * (m:ℝ) * k.val / (2*N))) :=
  all_tangents d hd m (preserves_quarter d h4 m)

end
end OFDMISAC.Paper3.Station

#print axioms OFDMISAC.Paper3.Station.mirror_pair
#print axioms OFDMISAC.Paper3.Station.all_tangents
#print axioms OFDMISAC.Paper3.Station.plain
#print axioms OFDMISAC.Paper3.Station.all_integer_ramps
