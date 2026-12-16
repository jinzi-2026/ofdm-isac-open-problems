import WaveSmall
import WaveUniform
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Strict local minimality at plain IDFT for six and seven carriers
The neighborhood is uniform over the mean-zero slice. Adding any common
real phase has no effect. Strict global suboptimality holds nevertheless. -/
namespace OFDMISAC.Paper3.Wave
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1
open OFDMISAC.Paper1.Fourier (truncated)
open OFDMISAC.Paper2.Ranging (Law wordMass independent)
open OFDMISAC.Paper3.Hoeffding
noncomputable section
variable {A : Type} [Fintype A] {N M : ℕ} (d : Law A)

open OFDMISAC.Paper3.Phase
open Real

variable [NeZero N]

omit [NeZero N] in
lemma slope_deriv (r : Fin N) (v : Fin N → ℝ) (t : ℝ) :
    HasDerivAt (Phase.slope r v) (form r (t • v) v) t := by
  unfold Phase.slope form
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro j _
  have e : velocity (t • v) i j = t * velocity v i j := by
    simp only [velocity,Pi.smul_apply,smul_eq_mul]
    ring
  have h := ((((hasDerivAt_id t).mul_const (velocity v i j)).sub_const
    (angle r i)).sin.neg).mul_const (velocity v i j)
  simpa only [e,id_eq,one_mul,Pi.neg_apply,neg_mul,mul_assoc,pow_two] using h

lemma step_up (f g : ℝ → ℝ) (h : ∀ t, HasDerivAt f (g t) t)
    (hpos : ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < g t)
    (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) : f 0 < f t := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f g ht
    (fun x _ => (h x).continuousAt.continuousWithinAt) (fun x _ => h x)
  have hp := hpos c ⟨hc.1,hc.2.trans_le ht'⟩
  rw [he, sub_zero,lt_div_iff₀ ht,zero_mul] at hp
  exact sub_pos.mp hp

theorem phase_local (hn : N = 6 ∨ N = 7) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : Fin N → ℝ, ‖v‖ < ε → (∑ i, v i) = 0 → v ≠ 0 →
      phaseSum (fun _ : Fin N => 0) < phaseSum v := by
  let r : Fin N := ⟨2,by omega⟩
  obtain ⟨ε,he,hu⟩ := uniform r (plain_positive hn r rfl)
  refine ⟨ε,he,?_⟩
  intro v hv hz hv0
  have hs : ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < form r (t • v) v := by
    intro t ht
    apply hu _ _ _ hz hv0
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2.le) hv
  have h0 : Phase.slope r v 0 = 0 :=
    (path_derivative r rfl v 0).unique (stationary (by omega) v)
  have hp : ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < Phase.slope r v t := by
    intro t ht
    simpa only [h0] using step_up _ _ (slope_deriv r v) hs t ht.1 ht.2.le
  simpa only [path,zero_mul,one_mul] using
    step_up _ _ (path_derivative r rfl v) hp 1 zero_lt_one le_rfl

theorem shift_invariant (hd : Fourfold d) (v : Fin N → ℝ) (a : ℝ) :
    vis d (fun i => v i + a) = vis d v := by
  have h (i j : Fin N) : shift (fun k => v k + a) i - shift (fun k => v k + a) j =
      shift v i - shift v j := by unfold shift; ring
  simp only [variance_phase d hd (NeZero.pos N),phaseSum,h]

theorem spurious (hd : Fourfold d) (hg : gamma d ≠ 0) (hn : N = 6 ∨ N = 7) :
    vis d (linearPhase (N/2) : Fin N → ℝ) < variance d (WA d (idftMatrix N)) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : Fin N → ℝ, ‖v‖ < ε → (∑ i, v i) = 0 → v ≠ 0 →
      ∀ a : ℝ, variance d (WA d (idftMatrix N)) < vis d (fun i => v i + a) := by
  obtain ⟨ε,he,hu⟩ := phase_local hn
  refine ⟨strict_improvement d hd hg (by omega) _ (.inl rfl),ε,he,?_⟩
  intro v hv hz hv0 a
  rw [shift_invariant d hd,← vis_zero,variance_phase d hd (NeZero.pos N),
    variance_phase d hd (NeZero.pos N)]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (hu v hv hz hv0)
    (pow_pos (norm_pos_iff.mpr hg) _)) _

end
end OFDMISAC.Paper3.Wave

#print axioms OFDMISAC.Paper3.Wave.phase_local
#print axioms OFDMISAC.Paper3.Wave.shift_invariant
#print axioms OFDMISAC.Paper3.Wave.spurious
