import GuardVariation

/-! # Paper 1, a nonzero first variation throughout the insufficient guard regime

This is a real rotation of time-domain rows 0 and M-N. Its derivative
certifies nonstationarity without identifying a specific entry of a
right-trivialized gradient matrix. -/
namespace OFDMISAC.Paper1.Guard
open Finset Matrix Real
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Ambiguity
noncomputable section
variable {N M : ℕ}

def guardArc (z g : Fin N) (t : ℝ) := turn z g (cos t) (sin t) (idftMatrix N)

lemma guardArc_start (z g : Fin N) : guardArc z g 0 = idftMatrix N := by
  ext i j
  simp [guardArc,turn]

lemma guardArc_unitary (z g : Fin N) (hne : z ≠ g) (t : ℝ) :
    IsUnitaryMatrix N (guardArc z g t) :=
  turn_unitary z g hne _ _ (cos_sq_add_sin_sq t) _ (L1_2_idft_is_unitary N (Fin.pos z))

lemma guardArc_smooth (z g i j : Fin N) :
    ContDiff ℝ ⊤ (fun t => guardArc z g t i j) := by
  have hc : ContDiff ℝ ⊤ (fun t : ℝ => (cos t:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_cos
  have hs : ContDiff ℝ ⊤ (fun t : ℝ => (sin t:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_sin
  unfold guardArc turn
  split_ifs <;> fun_prop

theorem rotation_deriv (h : N ≤ M) (z g : Fin N) :
    HasDerivAt (fun t => objective h (guardArc z g t))
      (‖scale M * scale N‖^4 * (4 * (slope M z g - slope M g z))) 0 := by
  simp only [objective,guardArc,turn_factor,norm_mul,mul_pow,slope,
    ← sum_sub_distrib,mul_sum]
  apply HasDerivAt.fun_sum
  intro j _
  apply HasDerivAt.fun_sum
  intro d _
  apply HasDerivAt.const_mul
  have h0 : shifted d j z g 0 = plane d j := by simp [shifted]
  have hd := fourth_deriv _ _ (shifted_deriv d j z g)
  rw [h0,map_sub,mul_sub,Complex.sub_re] at hd
  exact hd

theorem nonstationary (h : N < M) (hl : M < 2*N-1) :
    ∃ γ : ℝ → Matrix (Fin N) (Fin N) ℂ, γ 0 = idftMatrix N ∧
      (∀ t, IsUnitaryMatrix N (γ t)) ∧
      (∀ i j, ContDiff ℝ ⊤ (fun t => γ t i j)) ∧
      ∃ a : ℝ, 0 < a ∧ HasDerivAt (fun t => objective h.le (γ t)) a 0 := by
  have hn : 0 < N := by omega
  have hm : 0 < M := by omega
  let z : Fin N := ⟨0,hn⟩
  let g : Fin N := ⟨M-N,by omega⟩
  have hne : z ≠ g := by simp [z,g]; omega
  obtain ⟨ha,hb⟩ := row_asymmetry h hl z g rfl rfl
  refine ⟨guardArc z g,guardArc_start z g,guardArc_unitary z g hne,
    guardArc_smooth z g,_,?_,rotation_deriv h.le z g⟩
  rw [ha,sub_zero,norm_mul]
  simp only [scale,Complex.norm_real,Real.norm_eq_abs]
  positivity

end
end OFDMISAC.Paper1.Guard

#print axioms OFDMISAC.Paper1.Guard.guardArc_unitary
#print axioms OFDMISAC.Paper1.Guard.guardArc_smooth
#print axioms OFDMISAC.Paper1.Guard.rotation_deriv
#print axioms OFDMISAC.Paper1.Guard.nonstationary
