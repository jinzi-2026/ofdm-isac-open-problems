import PSKOptimality

/-! # A non-monomial zero-variance QPSK modulator in every dimension -/
namespace OFDMISAC.Paper3.ConstantModulus
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1 (IsUnitaryMatrix)
open OFDMISAC.Paper2.Ranging (Law wordMass word_sum_one word_nonneg)
open OFDMISAC.Paper3.Hoeffding (W variance)
open OFDMISAC.Paper3.Two (gamma)
noncomputable section
variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

open OFDMISAC.Paper1 (matEntry)
open OFDMISAC.Paper1.Signal (signal)
open OFDMISAC.Paper3.Hoeffding (psk WA)
open OFDMISAC.Paper3.Two (rotated rotated_data)

abbrev law4 := psk 4 (by decide)

private lemma two_constant (x : Fin 2 → Fin 4) : W law4 rotated x = 3 := by
  let f := WA law4 rotated
  have h : variance law4 f = 0 := Two.qpsk_extrema.2.1
  have he := (sum_eq_zero_iff_of_nonneg (s := univ) (fun y _ =>
    mul_nonneg (word_nonneg law4 y)
      (sq_nonneg (f y - Paper1.Moments.expect law4 f)))).mp h x (mem_univ _)
  have hp : 0 < wordMass law4 x := prod_pos fun i _ => by
    simp only [law4,psk]
    positivity
  have hf : f x = Paper1.Moments.expect law4 f :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hp.ne'))
  have hv := rotated_data.1
  have hm : Two.mix rotated = 1/4 := by
    have hh := rotated_data.2.1
    rw [Two.xval] at hh
    linarith
  unfold f at hf
  rw [Two.mean _ (Two.psk_silent (by decide)) (Two.unit_moments _ _) _ hv,
    Two.unit_moments,hm,Two.two_lags] at hf
  let y := fun i => law4.sym (x i)
  have g (z : Fin 2 → ℂ) : (star z ⬝ᵥ z).re = ‖z 0‖^2 + ‖z 1‖^2 := by
    simp only [dotProduct,Fin.sum_univ_two,Pi.star_apply,Complex.star_def,mul_comm (conj _),
      Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.add_re,Complex.ofReal_re]
  have e : star (rotated *ᵥ y) ⬝ᵥ (rotated *ᵥ y) = star y ⬝ᵥ y := by
    rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,hv.1,Matrix.one_mulVec]
  have h2 := congrArg Complex.re e
  rw [g,g,show ‖y 0‖ = 1 from psk_unit _ _,show ‖y 1‖ = 1 from psk_unit _ _] at h2
  have h0 : signal law4 rotated x 0 = (rotated *ᵥ y) 0 := by
    simp [signal,matEntry,Matrix.mulVec,dotProduct,y]
  have h1 : signal law4 rotated x 1 = (rotated *ᵥ y) 1 := by
    simp [signal,matEntry,Matrix.mulVec,dotProduct,y]
  rw [h0,h1,h2] at hf
  rw [W,Fin.sum_univ_two]
  change ‖(rotated *ᵥ y) 0‖^4 + ‖(rotated *ᵥ y) 1‖^4 = 3
  nlinarith [congrArg (fun t : ℝ => t^2) h2]

def extend (V : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin (N+1)) (Fin (N+1)) ℂ :=
  fun i j => Fin.cases (motive := fun _ => ℂ) (if j=0 then 1 else 0)
    (fun r => Fin.cases (motive := fun _ => ℂ) 0 (fun k => V r k) j) i

lemma extend_unitary (V : Matrix (Fin N) (Fin N) ℂ) (hv : IsUnitaryMatrix N V) :
    IsUnitaryMatrix (N+1) (extend V) := by
  have e : (extend V)ᴴ * extend V = 1 := by
    ext i j
    have h (k l : Fin N) :
        ∑ r, conj (V r k)*V r l = if k=l then 1 else 0 := by
      simpa [Matrix.mul_apply,Matrix.one_apply,Complex.star_def] using
        congr_fun (congr_fun hv.1 k) l
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ,extend,h]
    rename_i j
    exact (Fin.succ_ne_zero j).symm
  exact ⟨e,mul_eq_one_comm.mp e⟩

lemma extend_output (V : Matrix (Fin N) (Fin N) ℂ) (x : Fin (N+1) → Fin 4) :
    W law4 (extend V) x = 1 + W law4 V (fun i => x i.succ) := by
  have hu : ‖law4.sym (x 0)‖=1 := psk_unit _ _
  simp [W,Fin.sum_univ_succ,extend,hu]

private lemma two_entries :
    ∃ i r s : Fin 2, r ≠ s ∧ rotated r i ≠ 0 ∧ rotated s i ≠ 0 := by
  refine ⟨0,0,1,by decide,?_,?_⟩ <;>
    simp [Two.rotated,Two.twist,Matrix.mul_diagonal,Paper1.idftMatrix]

theorem qpsk_witness (hN : 2 ≤ N) :
    ∃ V : Matrix (Fin N) (Fin N) ℂ,
      IsUnitaryMatrix N V ∧ ¬ IsPhasePermutation N V ∧
      (∀ x, W law4 V x = (N:ℝ)+1) ∧ variance law4 (W law4 V) = 0 := by
  have aux : ∃ V : Matrix (Fin N) (Fin N) ℂ,
      IsUnitaryMatrix N V ∧ (∃ i r s, r ≠ s ∧ V r i ≠ 0 ∧ V s i ≠ 0) ∧
        ∀ x, W law4 V x = (N:ℝ)+1 := by
    induction N, hN using Nat.le_induction with
    | base =>
      refine ⟨rotated,rotated_data.1,two_entries,fun x => ?_⟩
      rw [two_constant]
      norm_num
    | succ n _ ih =>
      obtain ⟨V,hv,⟨i,r,s,hrs,hr,hs⟩,hh⟩ := ih
      refine ⟨extend V,extend_unitary _ hv,⟨i.succ,r.succ,s.succ,by simpa using hrs,hr,hs⟩,fun x => ?_⟩
      rw [extend_output,hh,Nat.cast_succ]
      ring
  obtain ⟨V,hv,⟨i,r,s,hrs,hr,hs⟩,hh⟩ := aux
  refine ⟨V,hv,?_,hh,zero_of_constant _ _ _ hh⟩
  rintro ⟨σ,hσ⟩
  have h1 : r = σ i := by by_contra h; exact hr ((hσ i).2 _ h)
  have h2 : s = σ i := by by_contra h; exact hs ((hσ i).2 _ h)
  exact hrs (h1.trans h2.symm)

end
end OFDMISAC.Paper3.ConstantModulus
#print axioms OFDMISAC.Paper3.ConstantModulus.qpsk_witness
