import TailSample

/-! Paper 2, F7. Frobenius tail for the normalized samples, indexed by
all ordered entries (no symmetry needed). A partition argument gives
the manuscript's form with the numerical choice C_dec = 4. -/
namespace OFDMISAC.Paper2.Ranging.Tail
open Finset hiding expect
open OFDMISAC.Paper1.Moments (expect)
open OFDMISAC.Paper2.Ranging.Fourth
open scoped ComplexConjugate
noncomputable section
variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)
open Matrix Real
open OFDMISAC.Paper1 (IsUnitaryMatrix)
open OFDMISAC.Paper2.Coupling (conjugated diagonalSample)
variable {R B : ℝ} (Q : Matrix (Fin N) (Fin N) ℂ)

abbrev Coord (L : ℕ) := Fin 3 × Fin L
abbrev Entry (L : ℕ) := Coord L × Coord L
variable {L : ℕ}

def frobenius (c : Entry L → ℕ → ℝ) (x : Word N A) :=
  √(∑ j, (fluct d Q (c j) x)^2)

lemma cover (hL : 0 < L) (f : Entry L → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (h : δ ≤ √(∑ j, (f j)^2)) : ∃ j, δ/(3*L) ≤ |f j| := by
  by_contra! z
  have hne : (univ : Finset (Entry L)).Nonempty :=
    ⟨((0,⟨0,hL⟩),(0,⟨0,hL⟩)),mem_univ _⟩
  have hh : δ^2 ≤ ∑ j, (f j)^2 := by
    simpa only [Real.sq_sqrt (sum_nonneg fun j _ => sq_nonneg (f j))] using
      pow_le_pow_left₀ hδ.le h 2
  apply (not_lt_of_ge hh)
  calc
    _ < ∑ _j : Entry L, (δ/(3*L))^2 := by
      refine sum_lt_sum_of_nonempty hne fun j _ => ?_
      rw [← sq_abs]
      exact pow_lt_pow_left₀ (z j) (abs_nonneg _) (by decide)
    _ = _ := by
      simp only [sum_const,card_univ,Entry,Coord,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_mul,Nat.cast_ofNat]
      field_simp

lemma union_bound (hL : 0 < L) (c : Entry L → ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    tail d (frobenius d Q c) δ ≤
      ∑ j, tail d (fun x => |fluct d Q (c j) x|) (δ/(3*L)) := by
  let g (j : Entry L) (x : Word N A) :=
    if δ/(3*L) ≤ |fluct d Q (c j) x| then (1:ℝ) else 0
  change _ ≤ ∑ j, expect d (g j)
  rw [← sum_expect]
  apply monotone
  intro x
  have hn (j : Entry L) (_ : j ∈ univ) : 0 ≤ g j x := by unfold g; split <;> norm_num
  split
  · rename_i h
    obtain ⟨j,hj⟩ := cover hL (fun j => fluct d Q (c j) x) hδ h
    exact le_trans (le_of_eq (by simp [g,hj] : (1:ℝ) = g j x))
      (single_le_sum hn (mem_univ _))
  · exact sum_nonneg hn

theorem matrix_tail (hL : 0 < L) (hN : 0 < N) (hq : IsUnitaryMatrix N Q)
    (h0 : ∑ a, (d.p a : ℂ) * d.sym a = 0) (h2 : ∑ a, d.p a * ‖d.sym a‖^2 = 1)
    (hr : ∀ a, ‖d.sym a‖ ≤ R) (hB : 0 < B)
    (c : Entry L → ℕ → ℝ) (hc : ∀ j, ∀ i < N, |c j i| ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    tail d (frobenius d Q c) δ ≤
      2*(3*(L:ℝ))^2 * exp (-(δ^2*N)/(2880*L^2*B^2*R^4)) := by
  refine (union_bound d Q hL c hδ).trans ?_
  refine (sum_le_sum (fun j _ => two_sided d Q hN hq h0 h2 hr hB (c j) (hc j)
    (show 0 < δ/(3*L) by positivity))).trans ?_
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (radius_one d h2 hr)
  have e : -((δ/(3*L))^2*N)/(320*B^2*R^4) = -(δ^2*N)/(2880*L^2*B^2*R^4) := by
    field_simp
    ring
  simp only [e,sum_const,card_univ,Entry,Coord,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

def Ctail (L : ℕ) : ℝ := 2 * (3*(L:ℝ)*(3*L+1)/2) * (1+4)
def rate (L : ℕ) (B R : ℝ) : ℝ := (288 * 4^2 * (L:ℝ)^2 * B^2 * R^4)⁻¹

theorem f7_tail (hL : 0 < L) (hN : 0 < N) (hq : IsUnitaryMatrix N Q)
    (h0 : ∑ a, (d.p a : ℂ) * d.sym a = 0) (h2 : ∑ a, d.p a * ‖d.sym a‖^2 = 1)
    (hr : ∀ a, ‖d.sym a‖ ≤ R) (hB : 0 < B)
    (c : Entry L → ℕ → ℝ) (hc : ∀ j, ∀ i < N, |c j i| ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    0 < rate L B R ∧ tail d (frobenius d Q c) δ ≤
      Ctail L * exp (-rate L B R * δ^2 * N) := by
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (radius_one d h2 hr)
  refine ⟨by unfold rate; positivity,
    (matrix_tail d Q hL hN hq h0 h2 hr hB c hc hδ).trans ?_⟩
  have hc0 : 2*(3*(L:ℝ))^2 ≤ Ctail L := by
    unfold Ctail
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  refine mul_le_mul hc0 (exp_le_exp.mpr ?_) (exp_pos _).le (by unfold Ctail; positivity)
  have h : δ^2*N/(288 * 4^2 * (L:ℝ)^2 * B^2 * R^4) ≤
      δ^2*N/(2880*L^2*B^2*R^4) := by
    gcongr
    norm_num
  unfold rate
  convert neg_le_neg h using 1 <;> ring

end
end OFDMISAC.Paper2.Ranging.Tail

#print axioms OFDMISAC.Paper2.Ranging.Tail.union_bound
#print axioms OFDMISAC.Paper2.Ranging.Tail.matrix_tail
#print axioms OFDMISAC.Paper2.Ranging.Tail.f7_tail
