import SymbolMoments

/-! # Finite Hoeffding decomposition for fourth-order statistics

Expand each tensor as a product of centered factors plus their means.
The support is the set of centered coordinates. Independence makes
different supports orthogonal, even for nonuniform symbol probabilities.
-/

namespace OFDMISAC.Paper3.Hoeffding
open Finset
open OFDMISAC.Paper2.Ranging
open OFDMISAC.Paper1
noncomputable section

variable {A Q : Type} [Fintype A] [Fintype Q] {N : ℕ} (d : Law A)

def mean (f : A → ℝ) := ∑ a, d.p a * f a

def factor (g : Fin N → A → ℝ) (s : Finset (Fin N)) (i : Fin N) (a : A) :=
  if i ∈ s then g i a - mean d (g i) else mean d (g i)

def piece (g : Fin N → A → ℝ) (s : Finset (Fin N)) (x : Fin N → A) :=
  ∏ i, factor d g s i (x i)

lemma expansion (g : Fin N → A → ℝ) (x : Fin N → A) :
    ∑ s, piece d g s x = ∏ i, g i (x i) := by
  have h := prod_add (fun i => g i (x i) - mean d (g i)) (fun i => mean d (g i)) univ
  simp only [sub_add_cancel,powerset_univ] at h
  rw [h]
  refine sum_congr rfl fun s _ => ?_
  have hn : univ.filter (fun i => i ∉ s) = univ \ s := by ext; simp
  simp [piece, factor, prod_ite, hn]

private lemma prod_mean (g : Fin N → A → ℝ) :
    Moments.expect d (fun x => ∏ i, g i (x i)) = ∏ i, mean d (g i) := by
  unfold Moments.expect mean
  rw [Fintype.prod_sum (fun i a => d.p a * g i a)]
  simp [wordMass, prod_mul_distrib]

lemma factor_centered (g : Fin N → A → ℝ) {s : Finset (Fin N)} {i : Fin N} (hi : i ∈ s) :
    mean d (factor d g s i) = 0 := by
  simp only [mean, factor, hi, ↓reduceIte, mul_sub, sum_sub_distrib, ← sum_mul, d.sum_one,
    one_mul, sub_self]

lemma piece_centered (g : Fin N → A → ℝ) {s : Finset (Fin N)} (hs : s.Nonempty) :
    Moments.expect d (piece d g s) = 0 := by
  obtain ⟨i,hi⟩ := hs
  rw [show Moments.expect d (piece d g s) = _ from prod_mean d (factor d g s)]
  exact prod_eq_zero (mem_univ i) (factor_centered d g hi)

/-- A product of one-coordinate moments. No word enumeration is needed. -/
lemma inner (g h : Fin N → A → ℝ) (s t : Finset (Fin N)) :
    Moments.expect d (fun x => piece d g s x * piece d h t x) =
      ∏ i, mean d (fun a => factor d g s i a * factor d h t i a) := by
  simp only [piece, ← prod_mul_distrib]
  exact prod_mean d (fun i a => factor d g s i a * factor d h t i a)

private lemma disjoint_factor (g h : Fin N → A → ℝ) {s t : Finset (Fin N)}
    (hst : ¬ s ⊆ t) : Moments.expect d (fun x => piece d g s x * piece d h t x) = 0 := by
  obtain ⟨i,hi,hj⟩ := not_subset.mp hst
  rw [inner]
  refine prod_eq_zero (mem_univ i) ?_
  calc
    _ = mean d (factor d g s i) * mean d (h i) := by
      simp only [mean,factor,hj, ↓reduceIte,sum_mul,mul_assoc]
    _ = 0 := by rw [factor_centered d g hi,zero_mul]

lemma orthogonal (g h : Fin N → A → ℝ) {s t : Finset (Fin N)} (hne : s ≠ t) :
    Moments.expect d (fun x => piece d g s x * piece d h t x) = 0 := by
  by_cases hst : s ⊆ t
  · simp_rw [mul_comm (piece d g s _)]
    exact disjoint_factor d h g (fun hts => hne (Subset.antisymm hst hts))
  exact disjoint_factor d g h hst

lemma avg_sum {I : Type} (s : Finset I) (f : I → (Fin N → A) → ℝ) :
    Moments.expect d (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, Moments.expect d (f i) := by
  simp only [Moments.expect,mul_sum]
  rw [sum_comm]

variable (G : Q → Fin N → A → ℝ)

def score (x : Fin N → A) := ∑ q, ∏ i, G q i (x i)

def component (s : Finset (Fin N)) (x : Fin N → A) := ∑ q, piece d (G q) s x

def layer (r : ℕ) (x : Fin N → A) :=
  ∑ s : Finset (Fin N) with s.card = r, component d G s x

def fourthOrder : Prop :=
  ∀ q, ∃ t : Finset (Fin N), t.card ≤ 4 ∧ ∀ i ∉ t, ∀ a, G q i a = 1

lemma high_zero (h : fourthOrder G) {s : Finset (Fin N)} (hs : 4 < s.card) (x : Fin N → A) :
    component d G s x = 0 := by
  refine sum_eq_zero fun q _ => ?_
  obtain ⟨t,ht,hg⟩ := h q
  obtain ⟨i,hi,hj⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt ht hs)
  exact prod_eq_zero (mem_univ i) (by simp [factor,hi,hg i hj,mean,d.sum_one])

lemma layer_zero (x : Fin N → A) : layer d G 0 x = Moments.expect d (score G) := by
  unfold layer component score
  rw [avg_sum d univ (fun q x => ∏ i, G q i (x i))]
  simp [sum_filter, piece, factor, prod_mean]

lemma layer_centered (r : ℕ) (hr : 0 < r) : Moments.expect d (layer d G r) = 0 := by
  unfold layer
  rw [avg_sum d _ (component d G)]
  refine sum_eq_zero fun s hs => ?_
  have hp := (mem_filter.mp hs).2
  unfold component
  rw [avg_sum d univ (fun q => piece d (G q) s)]
  exact sum_eq_zero fun _ _ => piece_centered d _ (card_pos.mp (hp.symm ▸ hr))

lemma avg_cross {I J : Type} (s : Finset I) (t : Finset J)
    (f : I → (Fin N → A) → ℝ) (g : J → (Fin N → A) → ℝ) :
    Moments.expect d (fun x => (∑ i ∈ s, f i x) * ∑ j ∈ t, g j x) =
      ∑ i ∈ s, ∑ j ∈ t, Moments.expect d (fun x => f i x * g j x) := by
  simp only [sum_mul_sum]
  rw [avg_sum d s (fun i x => ∑ j ∈ t, f i x * g j x)]
  exact sum_congr rfl fun i _ => avg_sum d t (fun j x => f i x * g j x)

theorem layers_orthogonal {r k : ℕ} (hne : r ≠ k) :
    Moments.expect d (fun x => layer d G r x * layer d G k x) = 0 := by
  unfold layer
  rw [avg_cross d _ _ (component d G) (component d G)]
  refine sum_eq_zero fun s hs => sum_eq_zero fun t ht => ?_
  have he : s ≠ t := fun e => hne ((mem_filter.mp hs).2.symm.trans
    ((congrArg Finset.card e).trans (mem_filter.mp ht).2))
  unfold component
  rw [avg_cross d _ _ (fun q => piece d (G q) s) (fun q => piece d (G q) t)]
  exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => orthogonal d _ _ he

theorem decomposition (h : fourthOrder G) (x : Fin N → A) :
    score G x - Moments.expect d (score G) =
      ∑ r ∈ Icc 1 4, layer d G r x := by
  rw [sub_eq_iff_eq_add, ← layer_zero d G x, add_comm,
    show Icc 1 4 = Ico (0 + 1) (5 : ℕ) by decide,
    ← sum_eq_sum_Ico_succ_bot (f := fun r => layer d G r x) (by decide : (0 : ℕ) < 5)]
  have e : score G x = ∑ s, component d G s x := by
    unfold score component
    rw [sum_comm (s := univ) (t := univ) (f := fun s q => piece d (G q) s x)]
    simp_rw [expansion]
  rw [e]
  simp only [layer,sum_filter]
  rw [sum_comm (s := Ico 0 5)]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : s.card ≤ 4
  · simp [show s.card < 5 by omega]
  · simp [high_zero d G h (by omega : 4 < s.card) x]

def variance (f : (Fin N → A) → ℝ) :=
  Moments.expect d fun x => (f x - Moments.expect d f)^2

theorem variance_layers (h : fourthOrder G) :
    variance d (score G) = ∑ r ∈ Icc 1 4, variance d (layer d G r) := by
  unfold variance
  simp only [decomposition d G h, sq]
  rw [avg_cross d _ _ (layer d G) (layer d G)]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_eq_single_of_mem r hr]
  · simp [layer_centered d G r (mem_Icc.mp hr).1]
  · intro k _ hne
    exact layers_orthogonal d G (Ne.symm hne)

/-- Exact layer variances as products of scalar moments, before any collapse. -/
theorem moment_formula {r : ℕ} (hr : 0 < r) :
    variance d (layer d G r) =
    ∑ s : Finset (Fin N) with s.card = r, ∑ q, ∑ p, ∏ i,
      mean d (fun a => factor d (G q) s i a * factor d (G p) s i a) := by
  simp only [variance, layer_centered d G r hr, sub_zero, sq, layer]
  rw [avg_cross d _ _ (component d G) (component d G)]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_eq_single_of_mem s hs]
  · unfold component
    rw [avg_cross d _ _ (fun q => piece d (G q) s) (fun q => piece d (G q) s)]
    simp_rw [inner]
  · intro t _ hne
    unfold component
    rw [avg_cross d _ _ (fun q => piece d (G q) s) (fun q => piece d (G q) t)]
    exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => orthogonal d _ _ (Ne.symm hne)

end
end OFDMISAC.Paper3.Hoeffding

#print axioms OFDMISAC.Paper3.Hoeffding.decomposition
#print axioms OFDMISAC.Paper3.Hoeffding.layers_orthogonal
#print axioms OFDMISAC.Paper3.Hoeffding.variance_layers
#print axioms OFDMISAC.Paper3.Hoeffding.moment_formula
