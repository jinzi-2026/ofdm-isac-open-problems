import SixSymbols

/-! # Exact sixth-order contractions, including the two pure cubes -/
namespace OFDMISAC.Paper2.Ranging.Third
open Finset
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1 (IsUnitaryMatrix)
open OFDMISAC.Paper1.Moments (Standard kurtosis expect)
noncomputable section
variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

def diagValue (i j k : Fin N) : ℂ :=
  if i=j ∧ i=k then (sixth d : ℂ)
  else if (i=j ∨ i=k ∨ j=k) then (kurtosis d : ℂ) else 1

private lemma repeated (hd : Balanced d) (i k : Fin N) (hne : i ≠ k) :
    ∏ r, mix d (cnt i i k r) (cnt i i k r) = (kurtosis d : ℂ) := by
  rw [prod_eq_single_of_mem i (mem_univ _)]
  · simpa [cnt,hne] using m22 d
  intro b _ hb
  by_cases he : b=k
  · simpa [cnt,hb,he,hne.symm] using m11 d hd
  · simpa [cnt,hb,he] using m00 d

lemma diag_eval (hd : Balanced d) (i j k : Fin N) :
    ∏ r, mix d (cnt i j k r) (cnt i j k r) = diagValue d i j k := by
  by_cases h : i=j
  · subst j
    by_cases hk : i=k
    · subst k
      rw [prod_eq_single_of_mem i (mem_univ _)]
      · simpa [diagValue,cnt] using m33 d
      intro b _ hb
      simpa [cnt,hb] using m00 d
    · simpa [diagValue,hk] using repeated d hd i k hk
  by_cases hk : i=k
  · subst k
    have e : cnt i j i = cnt i i j := by
      funext r
      unfold cnt
      omega
    rw [e]
    simpa [diagValue,h] using repeated d hd i j h
  by_cases hj : j=k
  · subst k
    have e : cnt i j j = cnt j j i := by
      funext r
      unfold cnt
      omega
    rw [e]
    simpa [diagValue,h] using repeated d hd j i (Ne.symm h)
  rw [show diagValue d i j k = 1 from by simp [diagValue,h,hk,hj]]
  apply prod_eq_one
  intro r _
  have hr : cnt i j k r = 0 ∨ cnt i j k r = 1 := by unfold cnt; grind
  rcases hr with he|he
  · rw [he,m00]
  · rw [he,m11 d hd]

lemma two_cubes (i a : Fin N) (hne : i ≠ a) :
    six d i i i a a a = (skew d : ℂ) := by
  have he (r : Fin N) : mix d (cnt i i i r) (cnt a a a r) =
      (if r=i then mix d 3 0 else 1) * (if r=a then mix d 0 3 else 1) := by
    by_cases hi : r=i
    · subst r; simp [cnt,hne]
    by_cases ha : r=a
    · subst r; simp [cnt,hne.symm]
    simp [cnt,hi,ha,m00]
  rw [factors]
  simp only [he,prod_mul_distrib,prod_ite_eq',mem_univ,↓reduceIte]
  rw [flip_mix d 3 0,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rfl

def pin (i j k a b c : Fin N) : ℂ := if a=i ∧ b=j ∧ c=k then 1 else 0

def allPairs (i j k a b c : Fin N) :=
  pin i j k a b c + pin i k j a b c + pin j i k a b c +
  pin j k i a b c + pin k i j a b c + pin k j i a b c

def pair (i k a b c : Fin N) :=
  pin i i k a b c + pin i k i a b c + pin k i i a b c

def rhs (i j k a b c : Fin N) : ℂ :=
  allPairs i j k a b c +
  ((kurtosis d : ℂ)-2) * ((if i=j then pair i k a b c else 0) +
    (if i=k then pair i j a b c else 0) + (if j=k then pair j i a b c else 0)) +
  ((sixth d : ℂ)-9*kurtosis d+12-skew d) *
    (if i=j ∧ i=k then pin i i i a b c else 0) +
  (skew d : ℂ) * (if i=j ∧ i=k ∧ a=b ∧ a=c then 1 else 0)

private lemma not_match (i j k a b c : Fin N) (hm : ¬ Match i j k a b c) :
    rhs d i j k a b c =
      (skew d : ℂ) * (if i=j ∧ i=k ∧ a=b ∧ a=c then 1 else 0) := by
  have h0 : allPairs i j k a b c = 0 := by
    unfold Match at hm
    simp only [not_or] at hm
    simp [allPairs,pin,hm.1,hm.2.1,hm.2.2.1,hm.2.2.2.1,hm.2.2.2.2.1,hm.2.2.2.2.2]
  have h1 : (if i=j then pair i k a b c else 0) = 0 := by unfold pair pin; grind [Match]
  have h2 : (if i=k then pair i j a b c else 0) = 0 := by unfold pair pin; grind [Match]
  have h3 : (if j=k then pair j i a b c else 0) = 0 := by unfold pair pin; grind [Match]
  have h4 : (if i=j ∧ i=k then pin i i i a b c else 0) = 0 := by unfold pin; grind [Match]
  rw [rhs,h0,h1,h2,h3,h4]
  ring

set_option maxHeartbeats 800000 in
private lemma on_match (i j k a b c : Fin N) (hm : Match i j k a b c) :
    rhs d i j k a b c = diagValue d i j k := by
  rcases hm with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals
    by_cases h : a=b
    · subst b
      by_cases e : a=c
      · subst c
        simp [rhs,diagValue,allPairs,pair,pin]
        ring
      · simp [rhs,diagValue,allPairs,pair,pin,e,(Ne.symm e)]
        ring
    by_cases e : a=c
    · subst c
      simp [rhs,diagValue,allPairs,pair,pin,h,(Ne.symm h)]
      ring
    by_cases f : b=c
    · subst c
      simp [rhs,diagValue,allPairs,pair,pin,h,(Ne.symm h)]
      ring
    simp [rhs,diagValue,allPairs,pin,h,(Ne.symm h),e,(Ne.symm e),f,(Ne.symm f)]

theorem wick_six (hd : Balanced d) (i j k a b c : Fin N) :
    six d i j k a b c = rhs d i j k a b c := by
  by_cases hm : Match i j k a b c
  · have e : cnt a b c = cnt i j k := by
      funext r
      rcases hm with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> unfold cnt <;> omega
    rw [on_match d i j k a b c hm,factors,e,diag_eval d hd]
  rw [not_match d i j k a b c hm]
  split
  · next h =>
    rcases h with ⟨rfl,rfl,rfl,rfl⟩
    rw [mul_one,two_cubes]
    grind [Match]
  · next h =>
    rw [mul_zero]
    by_contra hne
    exact h ((selection d hd i j k a b c hne).resolve_left hm)

end
end OFDMISAC.Paper2.Ranging.Third
#print axioms OFDMISAC.Paper2.Ranging.Third.wick_six
