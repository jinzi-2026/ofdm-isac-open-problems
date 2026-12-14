import QuarticLayers

/-! # Matching mixed moments through bidegree (4,4)

A rectangular fourth-power statistic is a finite sum of monomials
of bidegree (2,2). Its first two moments therefore depend only on
one-symbol mixed moments with both exponents at most four.
-/

namespace OFDMISAC.Paper3.Hoeffding
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1
open OFDMISAC.Paper2.Ranging (Law wordMass independent)
noncomputable section

variable {A C Q : Type} [Fintype A] [Fintype C] [Fintype Q] {N M : ℕ}

def mixed (d : Law A) (w : ℂ) (a b : ℕ) :=
  ∑ x, (d.p x : ℂ) * ((w * d.sym x)^a * conj (w * d.sym x)^b)

private def monomial (a b : Fin N → ℕ) (z : Fin N → ℂ) :=
  ∏ i, z i ^ a i * conj (z i) ^ b i

private lemma mono_mul (a b c e : Fin N → ℕ) (z : Fin N → ℂ) :
    monomial a b z * monomial c e z = monomial (a+c) (b+e) z := by
  rw [monomial,monomial,monomial,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply,Pi.add_apply,pow_add,pow_add]
  ring

private def monoSum (c : Q → ℂ) (a b : Q → Fin N → ℕ) (z : Fin N → ℂ) :=
  ∑ q, c q * monomial (a q) (b q) z

private def value (d : Law A) (p : Fin N → ℂ) (x : Fin N → A) (i : Fin N) :=
  p i * d.sym (x i)

private def Cavg (d : Law A) (f : (Fin N → A) → ℂ) := ∑ x, (wordMass d x : ℂ) * f x

private lemma moments (d : Law A) (p : Fin N → ℂ) (c : Q → ℂ) (a b : Q → Fin N → ℕ) :
    Cavg d (fun x => monoSum c a b (value d p x)) =
      ∑ q, c q * ∏ i, mixed d (p i) (a q i) (b q i) := by
  simp only [Cavg,monoSum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  simp_rw [mul_left_comm (wordMass d _ : ℂ) (c q), ← mul_sum]
  exact congrArg (c q * ·) (independent d (fun i x =>
    (p i * d.sym x) ^ a q i * conj (p i * d.sym x) ^ b q i))

private lemma matching (d : Law A) (e : Law C) (p : Fin N → ℂ)
    (h : ∀ i a b, a ≤ 4 → b ≤ 4 → mixed d (p i) a b = mixed e 1 a b)
    (c : Q → ℂ) (a b : Q → Fin N → ℕ) (hab : ∀ q i, a q i ≤ 4 ∧ b q i ≤ 4) :
    Cavg d (fun x => monoSum c a b (value d p x)) =
      Cavg e (fun x => monoSum c a b (value e 1 x)) := by
  rw [moments,moments]
  refine sum_congr rfl fun q _ => congrArg (c q * ·) ?_
  exact prod_congr rfl fun i _ => h i _ _ (hab q i).1 (hab q i).2

private lemma mono_square (c : Q → ℂ) (a b : Q → Fin N → ℕ) (z : Fin N → ℂ) :
    monoSum c a b z ^ 2 =
      monoSum (fun q : Q × Q => c q.1 * c q.2)
        (fun q => a q.1 + a q.2) (fun q => b q.1 + b q.2) z := by
  simp only [sq,monoSum,sum_mul_sum,Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [← mono_mul,mul_mul_mul_comm]

private abbrev Index (N M : ℕ) := Fin M × (Fin N × Fin N) × (Fin N × Fin N)
private def count (r : Fin N × Fin N) (i : Fin N) :=
  (if i = r.1 then 1 else 0) + (if i = r.2 then 1 else 0 : ℕ)

private lemma count_le (r : Fin N × Fin N) (i : Fin N) : count r i ≤ 2 := by
  unfold count
  split_ifs <;> decide

private lemma two (z : Fin N → ℂ) (r : Fin N × Fin N) :
    ∏ i, z i ^ count r i = z r.1 * z r.2 := by
  simp only [count,pow_add,prod_mul_distrib]
  have hz (j : Fin N) : ∏ i, z i ^ (if i = j then 1 else 0 : ℕ) = z j := by
    rw [prod_eq_single_of_mem j (mem_univ _)]
    · simp
    · intro i _ hi
      simp [hi]
  rw [hz,hz]

private def coeff (V : Matrix (Fin M) (Fin N) ℂ) (q : Index N M) :=
  (V q.1 q.2.1.1 * V q.1 q.2.1.2) * conj (V q.1 q.2.2.1 * V q.1 q.2.2.2)

private lemma fourth_expansion (V : Matrix (Fin M) (Fin N) ℂ) (z : Fin N → ℂ) :
    ((∑ n, ‖∑ i, V n i * z i‖^4 : ℝ) : ℂ) =
      monoSum (coeff V) (fun q => count q.2.1) (fun q => count q.2.2) z := by
  rw [Complex.ofReal_sum,monoSum,Fintype.sum_prod_type]
  refine sum_congr rfl fun n _ => ?_
  have h (x : ℂ) : ((‖x‖^4 : ℝ) : ℂ) = x^2 * conj (x^2) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,← pow_mul]
  have e : (∑ i, V n i * z i)^2 = ∑ r : Fin N × Fin N, V n r.1 * z r.1 * (V n r.2 * z r.2) := by
    rw [sq,sum_mul_sum,Fintype.sum_prod_type]
  rw [h,e,map_sum,sum_mul_sum]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  rw [monomial,prod_mul_distrib,two z r,two (fun i => conj (z i)) s]
  simp only [coeff,map_mul]
  ring

def phased (V : Matrix (Fin M) (Fin N) ℂ) (p : Fin N → ℂ) : Matrix (Fin M) (Fin N) ℂ :=
  fun n i => V n i * p i

private lemma W_expand (d : Law A) (V : Matrix (Fin M) (Fin N) ℂ) (p : Fin N → ℂ)
    (x : Fin N → A) :
    (W d (phased V p) x : ℂ) =
      monoSum (coeff V) (fun q => count q.2.1) (fun q => count q.2.2) (value d p x) := by
  simpa only [W,phased,mul_assoc,value] using fourth_expansion V (value d p x)

private lemma Cavg_real (d : Law A) (f : (Fin N → A) → ℝ) :
    (Moments.expect d f : ℂ) = Cavg d (fun x => (f x : ℂ)) := by
  simp only [Moments.expect,Cavg,Complex.ofReal_sum,Complex.ofReal_mul]

lemma variance_two (d : Law A) (f : (Fin N → A) → ℝ) :
    variance d f = Moments.expect d (fun x => f x^2) - Moments.expect d f ^2 := by
  let m := Moments.expect d f
  have h (x : Fin N → A) : (f x - Moments.expect d f)^2 = f x^2 - (2*m)*f x + m^2 := by
    change (f x - m)^2 = _
    ring
  unfold variance
  simp_rw [h]
  simp only [Moments.expect,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    mul_left_comm (wordMass d _) (2*m),← mul_sum (a := 2*m),← sum_mul,
    OFDMISAC.Paper2.Ranging.word_sum_one]
  unfold m Moments.expect
  ring

theorem variance_match (d : Law A) (e : Law C) (V : Matrix (Fin M) (Fin N) ℂ)
    (p : Fin N → ℂ) (h : ∀ i a b, a ≤ 4 → b ≤ 4 → mixed d (p i) a b = mixed e 1 a b) :
    variance d (W d (phased V p)) = variance e (W e V) := by
  have hp : phased V 1 = V := by ext; simp [phased]
  rw [variance_two,variance_two]
  conv_rhs => rw [← hp]
  congr 1
  · apply Complex.ofReal_injective
    rw [Cavg_real,Cavg_real]
    simp only [Complex.ofReal_pow,W_expand,mono_square]
    refine matching d e p h _ _ _ fun q i => ?_
    simp only [Pi.add_apply]
    constructor <;> exact Nat.add_le_add (count_le _ _) (count_le _ _)
  · congr 1
    apply Complex.ofReal_injective
    rw [Cavg_real,Cavg_real]
    simp only [W_expand]
    refine matching d e p h _ _ _ fun q i => ?_
    exact ⟨le_trans (count_le _ _) (by decide),le_trans (count_le _ _) (by decide)⟩

end
end OFDMISAC.Paper3.Hoeffding

#print axioms OFDMISAC.Paper3.Hoeffding.variance_match
