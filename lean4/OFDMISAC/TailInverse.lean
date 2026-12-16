import TailPositivity

/-! # Physical delay trace and the spectral conditioning event
Multiplication of the accepted inverse by I + Z gives the inverse
reference matrix. The operator norm bound therefore needs no symmetry
of Z and no assumed bound on the score itself. -/
namespace OFDMISAC.Paper2.Ranging.Tail
open Finset Matrix Real
open scoped ComplexConjugate Matrix.Norms.L2Operator
open OFDMISAC.Paper1 (IsUnitaryMatrix)
noncomputable section
variable {A : Type} [Fintype A] {N L : ℕ} (d : Law A)

variable {ρ : ℝ}
theorem inverse_control (D : Design N (Coord L)) (href : IsUnit (reference D))
    (hρ : ρ < 1) (w : Fin N → ℝ) (hw : accepted D ρ w = true) :
    ‖(fisher D w)⁻¹‖ ≤ ‖(reference D)⁻¹‖ / (1-ρ) := by
  have hf := accepted_invertible D href hρ hw
  have he : (1 + perturbation D w) * (fisher D w)⁻¹ = (reference D)⁻¹ := by
    rw [perturbation,Matrix.mul_sub,Matrix.nonsing_inv_mul _ (isUnit_iff_isUnit_det _ |>.mp href),
      add_sub_cancel,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hf),
      Matrix.mul_one]
  rw [Matrix.add_mul,Matrix.one_mul] at he
  have hz := (accepted_iff D ρ w).mp hw
  have hle : ‖(fisher D w)⁻¹‖ ≤ ‖(reference D)⁻¹‖ + ρ * ‖(fisher D w)⁻¹‖ := by
    calc
      _ = ‖(reference D)⁻¹ - perturbation D w * (fisher D w)⁻¹‖ := by
        rw [← he,add_sub_cancel_right]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add le_rfl
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hz.le (norm_nonneg _))))
  rw [le_div_iff₀ (sub_pos.mpr hρ)]
  linarith

lemma entry_bound (Y : Matrix (Coord L) (Coord L) ℝ) (i : Coord L) : Y i i ≤ ‖Y‖ := by
  let x : EuclideanSpace ℝ (Coord L) := EuclideanSpace.single i 1
  let y := (EuclideanSpace.equiv (Coord L) ℝ).symm (Y *ᵥ x)
  have hy : ‖y‖ ≤ ‖Y‖ * ‖x‖ := Matrix.l2_opNorm_mulVec Y x
  have hi : ‖y i‖ ≤ ‖y‖ := PiLp.norm_apply_le y i
  have hx : ‖x‖ = 1 := by simp [x]
  have he : y i = Y i i := by
    simp [y,x]
  rw [hx,mul_one] at hy
  rw [he,Real.norm_eq_abs] at hi
  exact (le_abs_self _).trans (hi.trans hy)

variable (τ : Fin L → ℝ) (β : Fin L → ℂ) {σ : ℝ}

theorem delay_trace (w : Fin N → ℝ) :
    cost (targets N τ β σ) w =
      ∑ l : Fin L, (fisher (targets N τ β σ) w)⁻¹ (0,l) (0,l) := by
  simp [cost,selector,trace,diagonal_mul,targets,Fintype.sum_prod_type,Fin.sum_univ_succ]

theorem score_bounds (hσ : 0 < σ) (href : IsUnit (reference (targets N τ β σ)))
    (hρ : ρ < 1) (w : Fin N → ℝ) (hw : ∀ n, 0 ≤ w n)
    (ha : accepted (targets N τ β σ) ρ w = true) :
    cost (targets N τ β σ) w ∈ Set.Icc 0
      (L * (‖(reference (targets N τ β σ))⁻¹‖ / (1-ρ))) := by
  rw [delay_trace]
  constructor
  · apply sum_nonneg
    intro l _
    exact (physical_psd τ β hσ w hw).inv.diag_nonneg
  · have h := inverse_control _ href hρ w ha
    refine (sum_le_sum (s := univ) (fun (l : Fin L) _ =>
      (entry_bound _ (0,l)).trans h)).trans ?_
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,le_refl]

end
end OFDMISAC.Paper2.Ranging.Tail

#print axioms OFDMISAC.Paper2.Ranging.Tail.inverse_control
#print axioms OFDMISAC.Paper2.Ranging.Tail.entry_bound
#print axioms OFDMISAC.Paper2.Ranging.Tail.delay_trace
#print axioms OFDMISAC.Paper2.Ranging.Tail.score_bounds
