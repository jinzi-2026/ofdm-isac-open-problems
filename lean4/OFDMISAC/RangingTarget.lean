import QPSKFisher

/-! # Reduction of the multi-target model to one target

We identify the complex Jacobian with the two real gradients.
The identification preserves the inverse trace and the induced operator
norm in the conditioning event, including their coordinate ordering.
-/
namespace OFDMISAC.Paper2.Ranging
open Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
noncomputable section

section
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

omit [DecidableEq I] [DecidableEq K] in
private lemma perm_energy (e : K ≃ I) (x : I → ℝ) :
    ‖WithLp.toLp 2 (x ∘ e)‖ = ‖WithLp.toLp 2 x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact e.sum_comp (fun i => ‖x i‖^2)

private lemma norm_le (e : K ≃ I) (M : Matrix I I ℝ) :
    ‖M.submatrix e e‖ ≤ ‖M‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  let v := x.ofLp
  change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := K) (M.submatrix e e) (WithLp.toLp 2 v)‖ ≤
    ‖M‖ * ‖WithLp.toLp 2 v‖
  rw [Matrix.toEuclideanCLM_toLp, Matrix.submatrix_mulVec_equiv, perm_energy]
  have h := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := I) M).le_opNorm
    (WithLp.toLp 2 (v ∘ e.symm))
  rwa [Matrix.toEuclideanCLM_toLp, Matrix.l2_opNorm_toEuclideanCLM, perm_energy] at h

theorem spectral_reindex (e : K ≃ I) (M : Matrix I I ℝ) :
    ‖M.submatrix e e‖ = ‖M‖ := by
  have h := norm_le e.symm (M.submatrix e e)
  have eq : (M.submatrix e e).submatrix e.symm e.symm = M := by
    ext i j
    simp
  rw [eq] at h
  exact le_antisymm (norm_le e M) h

end

variable {N : ℕ}

def oneTarget (N : ℕ) (s τ a b : ℝ) :=
  targets N (fun _ : Fin 1 => τ) (fun _ => (⟨a,b⟩ : ℂ)) s

def axis : Fin 3 × Fin 1 ≃ Fin 3 where
  toFun i := i.1
  invFun i := (i,0)
  left_inv _ := Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl

private lemma gradient (τ a b x : ℝ) (i : Fin 3 × Fin 1) :
    jacobian (fun _ : Fin 1 => τ) (fun _ => (⟨a,b⟩ : ℂ)) x i =
      (⟨gradReSignal τ a b x i.1, -gradImSignal τ a b x i.1⟩ : ℂ) := by
  have e : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (τ : ℂ) =
      ((2 * Real.pi * x * τ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have ere := Complex.exp_ofReal_mul_I_re (2 * Real.pi * x * τ)
  have eim := Complex.exp_ofReal_mul_I_im (2 * Real.pi * x * τ)
  rw [← e] at ere eim
  rcases i with ⟨i,j⟩
  fin_cases i <;> apply Complex.ext <;>
    simp [jacobian, gradReSignal, gradImSignal, ere, eim]
  all_goals ring

theorem single_target_fisher (s τ a b : ℝ) (w : Fin N → ℝ) :
    fisher (oneTarget N s τ a b) w =
      (fisher (single N s τ a b) w).submatrix axis axis := by
  ext i j
  change (∑ n, w n * (oneTarget N s τ a b).C n i j) =
    ∑ n, w n * (single N s τ a b).C n i.1 j.1
  refine sum_congr rfl fun n _ => ?_
  simp only [oneTarget, targets, single, gradient, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem single_target_event (s τ a b ρ : ℝ) :
    accepted (oneTarget N s τ a b) ρ = accepted (single N s τ a b) ρ := by
  funext w
  apply Bool.eq_iff_iff.mpr
  rw [accepted_iff, accepted_iff, reference, reference, single_target_fisher, single_target_fisher,
    Matrix.inv_submatrix_equiv]
  have hsub (M B : Matrix (Fin 3) (Fin 3) ℝ) :
      M.submatrix axis axis - B.submatrix axis axis = (M - B).submatrix axis axis := rfl
  rw [hsub, Matrix.submatrix_mul_equiv, spectral_reindex]

theorem single_target_cost (s τ a b : ℝ) :
    cost (oneTarget N s τ a b) = cost (single N s τ a b) := by
  funext w
  have hsel : selector (oneTarget N s τ a b) = (selector (single N s τ a b)).submatrix axis axis := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [selector, oneTarget, targets, single, axis]
    · have hn : axis i ≠ axis j := fun he => h (axis.injective he)
      simp [selector, h, hn]
  rw [cost, hsel, single_target_fisher, Matrix.inv_submatrix_equiv, Matrix.submatrix_mul_equiv]
  exact axis.sum_comp (fun i => (selector (single N s τ a b) * (fisher (single N s τ a b) w)⁻¹) i i)

variable {A : Type} [Fintype A] (d : Law A)

theorem single_target_probability (s τ a b ρ : ℝ) (U : Matrix (Fin N) (Fin N) ℂ) :
    probability (oneTarget N s τ a b) d ρ U = probability (single N s τ a b) d ρ U := by
  simp only [probability, single_target_event]

theorem single_target_objective (s τ a b ρ : ℝ) (U : Matrix (Fin N) (Fin N) ℂ) :
    objective (oneTarget N s τ a b) d ρ U = objective (single N s τ a b) d ρ U := by
  simp only [objective, numerator, single_target_event, single_target_probability, single_target_cost]

/-- The unrestricted finite-alphabet claim on the physical models, with a
nonsingular mean matrix and both conditioning events of positive mass.
The signal and target assumptions are made explicit here. -/
def LiuComparison : Prop :=
  ∀ (A : Type) [Fintype A] (d : Law A), Admissible d →
    ∀ (N L : ℕ), 0 < L → 3*L < N →
    ∀ (τ : Fin L → ℝ) (β : Fin L → ℂ) (s ρ : ℝ),
      Function.Injective τ → (∀ l, β l ≠ 0) → 0 < s → 0 < ρ → ρ < 1 →
      IsUnit (reference (targets N τ β s)) →
    ∀ (U : Matrix (Fin N) (Fin N) ℂ), Paper1.IsUnitaryMatrix N U →
      comparison (targets N τ β s) d ρ U

namespace Example

theorem uniform_qpsk :
    Function.Injective law.sym ∧ (∀ i, law.p i = 1/4) ∧
    (∑ i, law.p i * ‖law.sym i‖^4) = 1 := by
  refine ⟨?_, fun _ => rfl, ?_⟩
  · intro i j h
    have eq : ∀ a b, qpskRe a = qpskRe b → qpskIm a = qpskIm b → a = b := by decide
    apply eq i j
    · simpa [law, symbol] using congrArg Complex.re h
    · simpa [law, symbol] using congrArg Complex.im h
  · simp only [law, show (4 : ℕ) = 2*2 by decide, pow_mul, norm_symbol]
    norm_num

theorem physical_counterexample {ρ : ℝ} (hr : z1 < ρ) (hu : ρ < 1) :
    let D := oneTarget 5 2 0 1 0
    IsUnit (reference D) ∧
    probability D law ρ U = 3/8 ∧
    probability D law ρ (Paper1.idftMatrix 5) = 1 ∧
    objective D law ρ U = (214/221) * objective D law ρ (Paper1.idftMatrix 5) ∧
    ¬ comparison D law ρ U := by
  obtain ⟨_, _, h0, h1, _, he, _⟩ := truncation_paradox hr hu
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [reference, single_target_fisher, Matrix.isUnit_submatrix_equiv]
    exact reference_unit
  · rw [single_target_probability]
    exact h1
  · rw [single_target_probability]
    exact h0
  · rw [single_target_objective, single_target_objective]
    exact he
  · simp only [comparison, single_target_probability, single_target_objective]
    exact refutes_comparison hr hu

theorem not_liu_comparison : ¬ LiuComparison := by
  intro h
  obtain ⟨ρ, hρ, hu⟩ := exists_between z1_range.2
  have t := physical_counterexample hρ hu
  have hb : ∀ _ : Fin 1, (⟨1,0⟩ : ℂ) ≠ 0 := by
    intro i he
    have := congrArg Complex.re he
    norm_num at this
  exact t.2.2.2.2 (h (Fin 4) law qpsk_admissible 5 1 (by decide) (by decide)
    (fun _ => 0) (fun _ => ⟨1,0⟩) 2 ρ (fun _ _ _ => Subsingleton.elim _ _) hb
    (by norm_num) (z1_range.1.trans hρ) hu t.1 U U_unitary)

end Example

end
end OFDMISAC.Paper2.Ranging

#print axioms OFDMISAC.Paper2.Ranging.spectral_reindex
#print axioms OFDMISAC.Paper2.Ranging.single_target_fisher
#print axioms OFDMISAC.Paper2.Ranging.single_target_event
#print axioms OFDMISAC.Paper2.Ranging.single_target_cost
#print axioms OFDMISAC.Paper2.Ranging.single_target_probability
#print axioms OFDMISAC.Paper2.Ranging.single_target_objective
#print axioms OFDMISAC.Paper2.Ranging.Example.uniform_qpsk
#print axioms OFDMISAC.Paper2.Ranging.Example.physical_counterexample
#print axioms OFDMISAC.Paper2.Ranging.Example.not_liu_comparison
