import WavePairs
import WaveSymbols

/-! # Selection rule at bidegree (4,4)

If the two exponent vectors differ and the product of moments survives,
each side must put all four occurrences at a single index. Those two
indices must be distinct. The factors of the other coordinates are one. -/
namespace OFDMISAC.Paper3.Wave
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1
open OFDMISAC.Paper1.Fourier (truncated)
open OFDMISAC.Paper2.Ranging (Law wordMass independent)
open OFDMISAC.Paper3.Hoeffding
noncomputable section
variable {A : Type} [Fintype A] {N M : ℕ} (d : Law A)

def concentrated (r t : Duo N) : Prop := r.2 = r.1 ∧ t = (r.1,r.1)

lemma count_four (r t : Duo N) (i : Fin N) :
    (occ r + occ t) i = 4 ↔ r = (i,i) ∧ t = (i,i) := by
  simp only [Pi.add_apply,occ,Prod.ext_iff]
  split_ifs <;> simp_all [eq_comm]

lemma count_bound (r t : Duo N) (i : Fin N) :
    (occ r + occ t) i ≤ 4 := Nat.add_le_add (occ_le _ _) (occ_le _ _)

lemma pure_side (r t s u : Duo N) (i : Fin N)
    (hi : (occ r + occ t) i = 4) (hs : (occ s + occ u) i = 0)
    (h : ∀ j, (occ r + occ t) j = (occ s + occ u) j ∨
      (occ r + occ t) j = 4 ∨ (occ s + occ u) j = 4) :
    concentrated r t ∧ concentrated s u ∧ r.1 ≠ s.1 := by
  obtain ⟨rfl,rfl⟩ := (count_four r t i).mp hi
  have hj : 0 < (occ s + occ u) s.1 := by
    simp only [Pi.add_apply,occ,↓reduceIte]
    omega
  have hn : i ≠ s.1 := fun e => by rw [← e,hs] at hj; omega
  have hz : (occ (i,i) + occ (i,i)) s.1 = 0 := by simp [occ,hn.symm]
  have h4 := h s.1
  rw [hz] at h4
  have hx := (count_four s u s.1).mp (by omega)
  exact ⟨⟨rfl,rfl⟩,⟨congrArg Prod.snd hx.1,hx.2⟩,hn⟩

def joint (p : Fin N → ℂ) (a b : Fin N → ℕ) :=
  ∏ i, mixed d (p i) (a i) (b i)

def radialJoint (a b : Fin N → ℕ) := ∏ i, balanced d (a i) (b i)

theorem selection (hd : Fourfold d) (p : Fin N → ℂ) (r t s u : Duo N)
    (hne : occ r + occ t ≠ occ s + occ u)
    (h0 : joint d p (occ r + occ t) (occ s + occ u) ≠ 0) :
    concentrated r t ∧ concentrated s u ∧ r.1 ≠ s.1 := by
  have hm (i : Fin N) :
      (occ r + occ t) i = (occ s + occ u) i ∨
      ((occ r + occ t) i = 4 ∧ (occ s + occ u) i = 0) ∨
      ((occ r + occ t) i = 0 ∧ (occ s + occ u) i = 4) := by
    by_contra! e
    apply h0
    exact prod_eq_zero (mem_univ i) (vanished d hd _ (count_bound _ _ _) (count_bound _ _ _)
      e.1 (by tauto) (by tauto))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  rcases (hm i).resolve_left hi with h|h
  · exact pure_side r t s u i h.1 h.2 fun j => by specialize hm j; tauto
  · obtain ⟨a,b,c⟩ := pure_side s u r t i h.2 h.1 fun j => by specialize hm j; grind
    exact ⟨b,a,c.symm⟩

def term (p : Fin N → ℂ) (i j : Fin N) : ℂ :=
  (‖gamma d‖^2 : ℝ) * ((p i)^4 * conj (p j)^4)

lemma isolated (p : Fin N → ℂ) {i j : Fin N} (hne : i ≠ j) :
    joint d p (occ (i,i) + occ (i,i)) (occ (j,j) + occ (j,j)) = term d p i j := by
  unfold joint
  rw [← prod_subset (subset_univ ({i,j} : Finset (Fin N))) ?_]
  · rw [prod_insert (by simp [hne]),prod_singleton]
    simp only [Pi.add_apply,occ,hne,hne.symm,↓reduceIte]
    change mixed d (p i) 4 0 * mixed d (p j) 0 4 = _
    rw [(exceptional d _).1,(exceptional d _).2.1,term,← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj]
    ring
  · intro k _ hk
    simp only [mem_insert,mem_singleton,not_or] at hk
    simpa [occ,hk.1,hk.2] using (exceptional d (p k)).2.2

end
end OFDMISAC.Paper3.Wave

#print axioms OFDMISAC.Paper3.Wave.count_four
#print axioms OFDMISAC.Paper3.Wave.selection
#print axioms OFDMISAC.Paper3.Wave.isolated
