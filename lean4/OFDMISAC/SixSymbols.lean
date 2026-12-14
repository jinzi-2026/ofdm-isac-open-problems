import SymbolMoments

/-! # Six-symbol expectations

Only the mixed moments (1,0), (2,0), (2,1) and their conjugates
are needed to eliminate mismatches, apart from two pure cubes.
The moment (3,1) need not vanish.
-/
namespace OFDMISAC.Paper2.Ranging.Third
open Finset
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1 (IsUnitaryMatrix)
open OFDMISAC.Paper1.Moments (Standard kurtosis expect)
noncomputable section
variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

def mix (u v : ℕ) : ℂ := ∑ a, (d.p a : ℂ) * (d.sym a ^ u * conj (d.sym a) ^ v)
def sixth := ∑ a, d.p a * ‖d.sym a‖^6
def skew := ‖mix d 3 0‖^2

structure Balanced : Prop extends Standard d where
  odd : mix d 2 1 = 0

lemma odd_vanish (hd : Admissible d) (u v : ℕ) (h : Odd (u+v)) : mix d u v = 0 := by
  obtain ⟨e,he⟩ := hd.central
  have hh : mix d u v = -mix d u v := by
    unfold mix
    rw [← sum_neg_distrib]
    refine Fintype.sum_equiv e _ _ fun a => ?_
    rw [(he a).1,(he a).2,map_neg,neg_eq_neg_one_mul (d.sym a),
      neg_eq_neg_one_mul (conj _),mul_pow,mul_pow,mul_mul_mul_comm ((-1:ℂ)^u),
      ← pow_add,h.neg_one_pow]
    ring
  exact neg_eq_self.mp hh.symm

theorem balanced (hd : Admissible d) : Balanced d :=
  ⟨⟨hd.centered,hd.second,hd.power⟩,odd_vanish d hd 2 1 (by decide)⟩

lemma skew_zero (hd : Admissible d) : skew d = 0 := by
  simp [skew,odd_vanish d hd 3 0 (by decide)]

lemma m00 : mix d 0 0 = 1 := by simp [mix,← Complex.ofReal_sum,d.sum_one]

lemma diagonal (t : ℕ) :
    mix d t t = ((∑ a, d.p a * ‖d.sym a‖^(2*t) : ℝ) : ℂ) := by
  simp only [mix,← mul_pow,Complex.mul_conj,Complex.normSq_eq_norm_sq,pow_mul,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow]

lemma m11 (hd : Balanced d) : mix d 1 1 = 1 := by
  rw [diagonal,show 2*1 = 2 by decide,hd.power,Complex.ofReal_one]

lemma m22 : mix d 2 2 = (kurtosis d : ℂ) := diagonal d 2
lemma m33 : mix d 3 3 = (sixth d : ℂ) := diagonal d 3

lemma flip_mix (u v : ℕ) : mix d v u = conj (mix d u v) := by
  simp only [mix,map_sum,map_mul,map_pow,Complex.conj_ofReal,starRingEnd_self_apply]
  simp only [mul_comm]

private lemma mismatch (hd : Balanced d) {u v : ℕ}
    (hu : u ≤ 2) (hv : v ≤ 2) (hne : u ≠ v) : mix d u v = 0 := by
  have h1 : mix d 1 0 = 0 := by simpa [mix] using hd.centered
  have h2 : mix d 2 0 = 0 := by simpa [mix] using hd.second
  have eu : u=0 ∨ u=1 ∨ u=2 := by omega
  have ev : v=0 ∨ v=1 ∨ v=2 := by omega
  rcases eu with rfl|rfl|rfl <;> rcases ev with rfl|rfl|rfl <;> first
    | contradiction
    | exact h1
    | exact h2
    | exact hd.odd
    | rw [flip_mix,h1,map_zero]
    | rw [flip_mix,h2,map_zero]
    | rw [flip_mix,hd.odd,map_zero]

def cnt (i j k r : Fin N) : ℕ :=
  (if r=i then 1 else 0) + (if r=j then 1 else 0) + (if r=k then 1 else 0)

def six (i j k a b c : Fin N) : ℂ :=
  ∑ x : Fin N → A, (wordMass d x : ℂ) *
    (d.sym (x i) * d.sym (x j) * d.sym (x k) *
      (conj (d.sym (x a)) * conj (d.sym (x b)) * conj (d.sym (x c))))

lemma factors (i j k a b c : Fin N) :
    six d i j k a b c = ∏ r, mix d (cnt i j k r) (cnt a b c r) := by
  unfold mix
  rw [← independent d (fun r x => d.sym x ^ cnt i j k r * conj (d.sym x) ^ cnt a b c r)]
  unfold six
  refine sum_congr rfl fun x _ => ?_
  have pt (z : ℂ) (r t : Fin N) : z ^ (if r=t then 1 else 0 : ℕ) =
      if r=t then z else 1 := by split <;> simp
  simp only [cnt,pow_add,pt,
    prod_mul_distrib,prod_ite_eq',mem_univ,↓reduceIte]

def Match (i j k a b c : Fin N) :=
  (a=i ∧ b=j ∧ c=k) ∨ (a=i ∧ b=k ∧ c=j) ∨ (a=j ∧ b=i ∧ c=k) ∨
  (a=j ∧ b=k ∧ c=i) ∨ (a=k ∧ b=i ∧ c=j) ∨ (a=k ∧ b=j ∧ c=i)

private lemma match_cnt (i j k a b c : Fin N)
    (h : ∀ r, cnt i j k r = cnt a b c r) : Match i j k a b c := by
  have he := h a
  simp only [cnt,↓reduceIte] at he
  have ha : a=i ∨ a=j ∨ a=k := by grind
  have two (x y : Fin N)
      (ht : ∀ r : Fin N, (if r=x then 1 else 0 : ℕ) + (if r=y then 1 else 0) =
          (if r=b then 1 else 0) + (if r=c then 1 else 0)) :
      (b=x ∧ c=y) ∨ (b=y ∧ c=x) := by
    have h1 := ht b
    have h2 := ht x
    have h3 := ht y
    grind
  unfold Match
  unfold cnt at h
  rcases ha with rfl|rfl|rfl
  · have := two j k (fun r => by have := h r; omega)
    grind
  · have := two i k (fun r => by have := h r; omega)
    grind
  · have := two i j (fun r => by have := h r; omega)
    grind

theorem selection (hd : Balanced d) (i j k a b c : Fin N)
    (h : six d i j k a b c ≠ 0) :
    Match i j k a b c ∨ (i=j ∧ i=k ∧ a=b ∧ a=c) := by
  have he (r : Fin N) (hu : cnt i j k r ≤ 2) (hv : cnt a b c r ≤ 2) :
      cnt i j k r = cnt a b c r := by
    by_contra hne
    exact h ((factors d i j k a b c).trans (prod_eq_zero (mem_univ r)
      (mismatch d hd hu hv hne)))
  have bound (x y z r : Fin N) (hx : ¬(x=y ∧ x=z)) : cnt x y z r ≤ 2 := by
    unfold cnt; grind
  by_cases hi : i=j ∧ i=k
  · by_cases ha : a=b ∧ a=c
    · exact Or.inr ⟨hi.1,hi.2,ha⟩
    have he' (r : Fin N) (hr : r=a ∨ r=b ∨ r=c) : r=i := by
      by_contra hn
      have h0 : cnt i j k r = 0 := by unfold cnt; grind
      have := he r (by omega) (bound _ _ _ _ ha)
      unfold cnt at *
      grind
    exact (ha ⟨(he' a (by simp)).trans (he' b (by simp)).symm,
      (he' a (by simp)).trans (he' c (by simp)).symm⟩).elim
  by_cases ha : a=b ∧ a=c
  · have he' (r : Fin N) (hr : r=i ∨ r=j ∨ r=k) : r=a := by
      by_contra hn
      have h0 : cnt a b c r = 0 := by unfold cnt; grind
      have := he r (bound _ _ _ _ hi) (by omega)
      unfold cnt at *
      grind
    exact (hi ⟨(he' i (by simp)).trans (he' j (by simp)).symm,
      (he' i (by simp)).trans (he' k (by simp)).symm⟩).elim
  exact Or.inl (match_cnt i j k a b c fun r =>
    he r (bound _ _ _ _ hi) (bound _ _ _ _ ha))

end
end OFDMISAC.Paper2.Ranging.Third

#print axioms OFDMISAC.Paper2.Ranging.Third.balanced
#print axioms OFDMISAC.Paper2.Ranging.Third.selection
