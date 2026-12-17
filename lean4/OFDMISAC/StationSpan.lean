import StationObjective

/-! # Testing the differential on all skew-Hermitian generators
Each generator mixes two columns. The diagonal case includes imaginary
phase velocities. Summing all the generators gives twice the full tangent. -/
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

def entries (U : Mat N) : Entries N := fun k l => U k l

def put (U : Entries N) (i j : Fin N) (z : ℂ) : Entries N :=
  fun k l => if l = j then U k i * z else 0

def pair (U : Entries N) (i j : Fin N) (z : ℂ) :=
  put U i j z - put U j i (conj z)

lemma skew_at (X : Mat N) (hx : Xᴴ = -X) (i j : Fin N) :
    conj (X i j) = -X j i := by
  change Xᴴ j i = (-X) j i
  rw [hx]

theorem span (U X : Mat N) (hx : Xᴴ = -X) :
    (∑ i, ∑ j, pair (entries U) i j (X i j)) =
      entries (U * X) + entries (U * X) := by
  funext k l
  simp only [Finset.sum_apply,pair,Pi.sub_apply,Pi.add_apply,put,skew_at X hx,mul_neg,
    entries,sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte,Matrix.mul_apply]
  rw [sum_comm (f := fun i j => if l = i then -(U k j * X j i) else 0)]
  simp only [sum_ite_eq,mem_univ,↓reduceIte,sum_neg_distrib,sub_neg_eq_add]

def Stationary (U : Mat N) : Prop :=
  IsUnitaryMatrix N U ∧ DifferentiableAt ℝ (cost d) (entries U) ∧
    ∀ X : Mat N, Xᴴ = -X → differential d (entries U) (entries (U * X)) = 0

theorem of_pairs (hn : 0 < N) (U : Mat N) (hu : IsUnitaryMatrix N U)
    (h : ∀ (i j : Fin N) (z : ℂ) (t : ℝ),
      cost d (entries U + t • pair (entries U) i j z) = cost d (entries U + (-t) • pair (entries U) i j z)) :
    Stationary d U := by
  refine ⟨hu,((smooth d hn).differentiable (by simp)).differentiableAt,?_⟩
  intro X hx
  have e := congrArg (differential d (entries U)) (span U X hx)
  have he (i j : Fin N) := even_zero d hn (entries U) _ (h i j (X i j))
  simp only [map_sum,he,sum_const_zero,map_add] at e
  linarith

end
end OFDMISAC.Paper3.Station

#print axioms OFDMISAC.Paper3.Station.span
#print axioms OFDMISAC.Paper3.Station.of_pairs
