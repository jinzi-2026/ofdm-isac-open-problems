import PSKInterpolation

/-! # Vanishing variance forces a phase permutation

The second harmonic in input i gives a complex quadratic form in
the other inputs. Extend it to the full orthogonal complement of
column i and test it on a vector supported on two output rows.
-/
namespace OFDMISAC.Paper3.ConstantModulus
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1 (IsUnitaryMatrix)
open OFDMISAC.Paper2.Ranging (Law wordMass word_sum_one word_nonneg)
open OFDMISAC.Paper3.Hoeffding (W variance)
open OFDMISAC.Paper3.Two (gamma)
noncomputable section
variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

open OFDMISAC.Paper1.Moments (expect)

private lemma constant (V : Matrix (Fin N) (Fin N) ℂ) (h : variance d (W d V) = 0)
    (x : Fin N → A) (hx : ∀ i, 0 < d.p (x i)) :
    W d V x = expect d (W d V) := by
  have he := (sum_eq_zero_iff_of_nonneg (s := univ)
    (fun y _ => mul_nonneg (word_nonneg d y)
      (sq_nonneg (W d V y - expect d (W d V))))).mp h x (mem_univ _)
  have hp : 0 < wordMass d x := prod_pos fun i _ => hx i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hp.ne'))

private def form (B : Matrix (Fin N) (Fin N) ℂ) (y : Fin N → ℂ) :=
  ∑ r, ((B *ᵥ y) r)^2

private lemma extend_zero (hd : Symmetry d) (B : Matrix (Fin N) (Fin N) ℂ)
    (h : ∀ x : Fin N → A, (∀ i, 0 < d.p (x i)) → form B (fun i => d.sym (x i)) = 0)
    (y : Fin N → ℂ) : form B y = 0 := by
  have aux (s : Finset (Fin N)) (z : Fin N → ℂ)
      (hz : ∀ j, j ∉ s → ∃ a, 0 < d.p a ∧ z j = d.sym a) : form B z = 0 := by
    induction s using Finset.induction_on generalizing z with
    | empty =>
      choose x hx using fun j => hz j (notMem_empty _)
      rw [show z = fun i => d.sym (x i) from funext (fun i => (hx i).2)]
      exact h x (fun i => (hx i).1)
    | @insert i s hi ih =>
      let u := fun r => ∑ j ∈ univ.erase i, B r j*z j
      let v := fun r => B r i
      have e (w : Fin N → ℂ) (he : ∀ j, j ≠ i → w j = z j) :
          form B w = ∑ r, (u r+v r*w i)^2 := by
        refine sum_congr rfl fun r _ => congrArg (fun x : ℂ => x^2) ?_
        rw [mulVec,dotProduct,← sum_erase_add _ _ (mem_univ i)]
        exact congrArg (· + B r i * w i) (sum_congr rfl fun j hj => by
          rw [he j (mem_erase.mp hj).1])
      rw [e z (fun _ _ => rfl)]
      apply interpolate d hd
      intro a ha
      have h0 : form B (Function.update z i (d.sym a)) = 0 := by
        apply ih
        intro j hj
        by_cases hji : j=i
        · subst j; exact ⟨a,ha,by simp⟩
        rw [Function.update_of_ne hji]
        exact hz j (by simp [hji,hj])
      rw [e _ (fun j hj => Function.update_of_ne hj _ _),Function.update_self] at h0
      exact h0
  exact aux univ y fun j hj => (hj (mem_univ j)).elim

lemma orthogonal_quad (hd : Symmetry d) (V : Matrix (Fin N) (Fin N) ℂ)
    (hv : IsUnitaryMatrix N V) (h : variance d (W d V) = 0) (i : Fin N)
    (z : Fin N → ℂ) (hz : ∑ r, conj (V r i) * z r = 0) :
    ∑ r, (z r * conj (V r i))^2 = 0 := by
  let B : Matrix (Fin N) (Fin N) ℂ := fun r j => if j=i then 0 else V r j * conj (V r i)
  have he (w : Fin N → ℂ) :
      form B w = ∑ r, ((∑ j ∈ univ.erase i, V r j * w j)*conj (V r i))^2 := by
    refine sum_congr rfl fun r _ => congrArg (fun t : ℂ => t^2) ?_
    rw [mulVec,dotProduct,← sum_erase_add _ _ (mem_univ i),sum_mul]
    simp only [B,↓reduceIte,zero_mul,add_zero]
    refine sum_congr rfl fun j hj => ?_
    simp [show j ≠ i from (mem_erase.mp hj).1,mul_right_comm]
  have h0 (x : Fin N → A) (hx : ∀ k, 0 < d.p (x k)) :
      form B (fun k => d.sym (x k)) = 0 := by
    rw [he]
    apply extract d hd _ _ (expect d (W d V))
    intro a ha
    have hp (j : Fin N) : 0 < d.p (Function.update x i a j) := by
      by_cases hji : j=i
      · subst j; simpa using ha
      rw [Function.update_of_ne hji]
      exact hx j
    refine Eq.trans ?_ (constant d V h _ hp)
    refine sum_congr rfl fun r _ => ?_
    rw [← sum_erase_add _ _ (mem_univ i),Function.update_self]
    have ee : ∑ j ∈ univ.erase i, V r j*d.sym (Function.update x i a j) =
        ∑ j ∈ univ.erase i, V r j*d.sym (x j) := by
      exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [ee]
  let y := Vᴴ *ᵥ z
  have hy : y i = 0 := hz
  have hV : V *ᵥ y = z := by unfold y; rw [Matrix.mulVec_mulVec,hv.2,Matrix.one_mulVec]
  have hh := extend_zero d hd B h0 y
  rw [he] at hh
  refine Eq.trans ?_ hh
  refine sum_congr rfl fun r _ => ?_
  have e := congrFun hV r
  simp only [mulVec,dotProduct] at e
  rw [← sum_erase_add _ _ (mem_univ i),hy,mul_zero,add_zero] at e
  rw [e]

theorem disjoint (hd : Symmetry d) (V : Matrix (Fin N) (Fin N) ℂ)
    (hv : IsUnitaryMatrix N V) (h : variance d (W d V) = 0) (i r s : Fin N) (hne : r ≠ s) :
    V r i = 0 ∨ V s i = 0 := by
  let z := fun k => (if k=r then conj (V s i) else 0) - (if k=s then conj (V r i) else 0)
  have hz : ∑ k, conj (V k i)*z k = 0 := by
    simp [z,mul_sub,sum_sub_distrib,mul_comm]
  have e := orthogonal_quad d hd V hv h i z hz
  have he (k : Fin N) : (z k*conj (V k i))^2 =
      (if k=r then (conj (V r i)*conj (V s i))^2 else 0) +
      (if k=s then (conj (V r i)*conj (V s i))^2 else 0) := by
    by_cases hr : k=r
    · subst k; simp [z,hne,mul_comm]
    by_cases hs : k=s
    · subst k; simp [z,hne.symm,mul_comm]
    simp [z,hr,hs]
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte] at e
  rw [← two_mul] at e
  simpa using e

theorem necessity (hd : Symmetry d) (V : Matrix (Fin N) (Fin N) ℂ)
    (hv : IsUnitaryMatrix N V) (h : variance d (W d V) = 0) : IsPhasePermutation N V := by
  apply phasePermutation_of_Q hv
  intro k
  have hs : ∑ i, ‖V i k‖^2 = 1 := by
    have he := congrArg Complex.re (congr_fun (congr_fun hv.1 k) k)
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply_eq,Complex.one_re,
      Complex.re_sum,Complex.star_def,mul_comm (conj _),Complex.mul_conj,
      Complex.ofReal_re,Complex.normSq_eq_norm_sq] using he
  have ex : ∃ i, V i k ≠ 0 := by
    by_contra! hn
    simp [hn] at hs
  obtain ⟨i,hi⟩ := ex
  have hz (j : Fin N) (hj : j ≠ i) : V j k = 0 :=
    (disjoint d hd V hv h k j i hj).resolve_right hi
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => by simp [hz j hj])] at hs
  rw [invQ,sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => by simp [hz j hj]),
    show (4:ℕ)=2*2 by decide,pow_mul,hs,one_pow]

end
end OFDMISAC.Paper3.ConstantModulus
#print axioms OFDMISAC.Paper3.ConstantModulus.orthogonal_quad
#print axioms OFDMISAC.Paper3.ConstantModulus.necessity
