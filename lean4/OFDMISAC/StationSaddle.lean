import StationPath

/-! # Strict saddle in the negative-curvature sense for minimization

We require a vanishing differential on the entire unitary tangent space
and exhibit a smooth path in the group, with nonzero velocity, along
which the second derivative of the original variance is strictly negative.
No assertion about a positive eigenvalue is included in this definition. -/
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

def StrictSaddle (U : Mat N) : Prop :=
  Stationary d U ∧
    ∃ g : ℝ → Entries N, ContDiff ℝ ⊤ g ∧ g 0 = entries U ∧
      (∀ t, IsUnitaryMatrix N (Matrix.of (g t))) ∧ deriv g 0 ≠ 0 ∧
      HasDerivAt (fun t => cost d (g t)) 0 0 ∧
      ∃ a : ℝ, a < 0 ∧ HasDerivAt (deriv (fun t => cost d (g t))) a 0

lemma negative_nonzero {v : Fin N → ℝ} {a : ℝ} (ha : a < 0)
    (h : HasDerivAt (deriv (along d v)) a 0) : v ≠ 0 := by
  intro he
  have e : along d v = fun _ => vis d (fun _ : Fin N => 0) := by
    funext t
    simp only [along,he,Pi.zero_apply,mul_zero]
  have eq : deriv (along d v) = fun _ => 0 := by
    rw [e]
    funext t
    exact (hasDerivAt_const t _).deriv
  rw [eq] at h
  exact ha.ne (h.unique (hasDerivAt_const _ _))

theorem strict_saddle [NeZero N] (hd : Mirrors d) (h4 : Fourfold d) (hg : gamma d ≠ 0)
    (hn : 9 ≤ N) : StrictSaddle d (idftMatrix N) := by
  obtain ⟨v,_,a,ha,h2⟩ := negative_direction d h4 hg hn
  have hu := orbit_unitary (NeZero.pos N) v
  have hs := plain (N := N) d hd
  refine ⟨hs,orbit v,orbit_smooth v,orbit_start v,hu,
    regular (NeZero.pos N) v (negative_nonzero d ha h2),?_,a,ha,?_⟩
  · exact on_unitary_curve d hs _ _ (orbit_start v) hu (orbit_speed v)
  · rw [cost_path]
    exact h2

end
end OFDMISAC.Paper3.Station

#print axioms OFDMISAC.Paper3.Station.negative_nonzero
#print axioms OFDMISAC.Paper3.Station.strict_saddle
