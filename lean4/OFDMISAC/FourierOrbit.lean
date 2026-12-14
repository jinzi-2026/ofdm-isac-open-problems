import ColumnRigidity
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Exact equality orbit for CP-free OFDM

Orthogonality quantizes the relative slopes of the geometric columns.
One shared phase ramp remains free. The converse follows from invariance
of each lag magnitude under that ramp and independent column phases.
-/

namespace OFDMISAC.Paper1.Fourier
open Finset Matrix
open scoped Matrix ComplexConjugate
noncomputable section

variable {N : ℕ}

private def root (N : ℕ) (k : Fin N) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) / (N : ℂ))

private lemma angle {q : ℂ} (hq : ‖q‖ = 1) :
    ∃ θ : ℝ, θ ∈ Set.Ico 0 (2 * Real.pi) ∧ q = Complex.exp ((θ : ℂ) * Complex.I) := by
  have e := Complex.norm_mul_exp_arg_mul_I q
  rw [hq, Complex.ofReal_one, one_mul] at e
  by_cases h : 0 ≤ q.arg
  · exact ⟨q.arg, ⟨h, by linarith [Complex.arg_le_pi q, Real.pi_pos]⟩, e.symm⟩
  refine ⟨q.arg + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg q, Real.pi_pos],
    by linarith⟩, ?_⟩
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, e]

private lemma root_index (hN : 2 ≤ N) {z : ℂ} (hn : ‖z‖ = 1) (hz : z^N = 1) :
    ∃ j : Fin N, z = root N j := by
  obtain ⟨θ,⟨h0,h1⟩,e⟩ := angle hn
  rw [e, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hz
  obtain ⟨m,hm⟩ := hz
  have h : (N : ℝ) * θ = (m : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hm
  have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hmp : (0 : ℝ) ≤ m := nonneg_of_mul_nonneg_left (h ▸ mul_nonneg hp.le h0)
    (by positivity : (0 : ℝ) < 2 * Real.pi)
  have hml : (m : ℝ) < N := lt_of_mul_lt_mul_right
    (h.symm.trans_lt (mul_lt_mul_of_pos_left h1 hp)) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  have hm0 : 0 ≤ m := by exact_mod_cast hmp
  have hmN : m < (N : ℤ) := by exact_mod_cast hml
  refine ⟨⟨m.toNat, by omega⟩, ?_⟩
  rw [e, root]
  congr 1
  have hnt : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hcast : (m.toNat : ℂ) = m := by exact_mod_cast Int.toNat_of_nonneg hm0
  dsimp only
  rw [hcast, eq_div_iff hnt]
  calc
    _ = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by rw [mul_comm]; exact hm
    _ = _ := by ring

private lemma distinct_slopes (hN : 2 ≤ N) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : IsUnitaryMatrix N U) (a q : Fin N → ℂ)
    (ha : ∀ j, ‖a j‖ = 1 / Real.sqrt N) (hq : ∀ j, ‖q j‖ = 1)
    (hu : ∀ j i : Fin N, U i j = a j * q j ^ i.val) (j k : Fin N) (h : j ≠ k) :
    (conj (q j) * q k)^N = 1 ∧ q j ≠ q k := by
  let r := conj (q j) * q k
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hne : conj (a j) * a k ≠ 0 := by
    apply norm_pos_iff.mp
    rw [norm_mul, Complex.norm_conj, ha, ha]
    positivity
  have hz : ∑ n ∈ range N, r^n = 0 := by
    apply mul_left_cancel₀ hne
    rw [mul_zero, ← Fin.sum_univ_eq_sum_range (fun n => r^n) N, mul_sum]
    have hc := congrArg (fun M => M j k) hU.1
    change (Uᴴ * U) j k = (1 : Matrix (Fin N) (Fin N) ℂ) j k at hc
    rw [Matrix.mul_apply, Matrix.one_apply_ne h] at hc
    refine Eq.trans (sum_congr rfl fun i _ => ?_) hc
    rw [Matrix.conjTranspose_apply, Complex.star_def, hu, hu, map_mul, map_pow,
      show r = conj (q j) * q k from rfl, mul_pow]
    ring
  constructor
  · exact sub_eq_zero.mp (by rw [← geom_sum_mul, hz, zero_mul])
  · intro he
    have h1 : r = 1 := by
      rw [show r = conj (q j) * q k from rfl, he, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, hq]
      norm_num
    have hnc : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    simp [h1, hnc] at hz

/-- Entrywise form of D_theta * IDFT * Pi * Phi with theta in [0,2*pi). -/
def Orbit (U : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∃ (θ : ℝ) (p : Equiv.Perm (Fin N)) (φ : Fin N → ℂ),
    θ ∈ Set.Ico 0 (2 * Real.pi) ∧ (∀ j, ‖φ j‖ = 1) ∧
    ∀ i j, U i j = Complex.exp ((θ : ℂ) * Complex.I) ^ i.val * idftMatrix N i (p j) * φ j

private lemma entry (i j : Fin N) :
    idftMatrix N i j = ((1 / Real.sqrt N : ℝ) : ℂ) * root N j ^ i.val := by
  rw [idftMatrix, root, ← Complex.exp_nat_mul]
  congr 2
  ring

theorem orbit_of_columns (hN : 2 ≤ N) (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : IsUnitaryMatrix N U)
    (hg : ∀ j : Fin N, ∃ a q : ℂ, ‖a‖ = 1 / Real.sqrt N ∧ ‖q‖ = 1 ∧
      ∀ i : Fin N, U i j = a * q ^ i.val) : Orbit U := by
  choose a q ha hq hu using hg
  let b : Fin N := ⟨0,by omega⟩
  have hd := distinct_slopes hN hU a q ha hq hu
  have h1 : q b * conj (q b) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hq]
    norm_num
  have hroot (j : Fin N) : ∃ k : Fin N, conj (q b) * q j = root N k := by
    apply root_index hN
    · rw [norm_mul, Complex.norm_conj, hq, hq, one_mul]
    by_cases h : b = j
    · rw [← h, mul_comm, h1, one_pow]
    exact (hd b j h).1
  choose k hk using hroot
  have hphase (j : Fin N) : q j = q b * root N (k j) := by
    rw [← hk, ← mul_assoc, h1, one_mul]
  have hinj : Function.Injective k := by
    intro i j h
    by_contra hne
    apply (hd i j hne).2
    exact (hphase i).trans (by rw [h]; exact (hphase j).symm)
  let p := Equiv.ofBijective k ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  obtain ⟨θ,hθ,hb⟩ := angle (hq b)
  let c : ℝ := 1 / Real.sqrt N
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp : 0 < c := by unfold c; positivity
  have hc : (c : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  refine ⟨θ, p, fun j => a j / (c : ℂ), hθ, fun j => ?_, fun i j => ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    rw [ha]; exact div_self hp.ne'
  · rw [hu, hphase, hb, entry, mul_pow]
    change a j * _ = _ * ((c : ℂ) * root N (k j) ^ i.val) * (a j / (c : ℂ))
    field_simp

theorem extremizer_orbit (hN : 2 ≤ N) (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : IsUnitaryMatrix N U)
    (heq : fourth N U = (2 * (N : ℝ)^2 + 1) / (6 * (N : ℝ))) : Orbit U := by
  exact orbit_of_columns hN U hU (geometric_columns hN U hU heq)

private lemma unit_mul {z : ℂ} (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

theorem orbit_unitary (hN : 2 ≤ N) (U : Matrix (Fin N) (Fin N) ℂ)
    (ho : Orbit U) : IsUnitaryMatrix N U := by
  obtain ⟨θ,p,φ,_,hφ,hu⟩ := ho
  let w := Complex.exp ((θ : ℂ) * Complex.I)
  have hw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hF := (L1_2_idft_is_unitary N (by omega)).1
  have left : Uᴴ * U = 1 := by
    ext i j
    calc
      _ = conj (φ i) * φ j * ((idftMatrix N)ᴴ * idftMatrix N) (p i) (p j) := by
        rw [Matrix.mul_apply, Matrix.mul_apply, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, Complex.star_def,
          hu, hu, map_mul, map_mul]
        have he := unit_mul (show ‖w ^ k.val‖ = 1 by rw [norm_pow, hw, one_pow])
        calc
          _ = w^k.val * conj (w^k.val) *
              (conj (φ i) * φ j * (conj (idftMatrix N k (p i)) * idftMatrix N k (p j))) := by
            unfold w
            ring
          _ = _ := by rw [he, one_mul]
      _ = _ := by
        simp only [hF, Matrix.one_apply, p.injective.eq_iff]
        split
        · subst j
          rw [mul_one, mul_comm, unit_mul (hφ i)]
        · rw [mul_zero]
  exact ⟨left, mul_eq_one_comm.mp left⟩

theorem orbit_lags (U : Matrix (Fin N) (Fin N) ℂ) (ho : Orbit U) :
    ∃ p : Equiv.Perm (Fin N), ∀ (j : Fin N) (t : ℕ),
      ‖aperiodicACF N (matEntry N U j.val) t‖ =
        ‖aperiodicACF N (matEntry N (idftMatrix N) (p j).val) t‖ := by
  obtain ⟨θ,p,φ,_,hφ,hu⟩ := ho
  let w := Complex.exp ((θ : ℂ) * Complex.I)
  have hw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have e (i j : Fin N) : U i j = w^i.val * idftMatrix N i (p j) * φ j := hu i j
  have lag (j : Fin N) (t : ℕ) :
      ‖aperiodicACF N (matEntry N U j.val) t‖ =
        ‖aperiodicACF N (matEntry N (idftMatrix N) (p j).val) t‖ := by
    have ht : aperiodicACF N (matEntry N U j.val) t =
        w ^ t * aperiodicACF N (matEntry N (idftMatrix N) (p j).val) t := by
      rw [aperiodicACF, aperiodicACF, mul_sum]
      refine sum_congr rfl fun s hs => ?_
      have hst : s+t < N := by have := mem_range.mp hs; omega
      have hsN : s < N := by omega
      simp only [matEntry, j.isLt, (p j).isLt, hst, hsN, ↓reduceDIte, e, map_mul, pow_add]
      have he := unit_mul (show ‖w ^ s‖ = 1 by rw [norm_pow, hw, one_pow])
      calc
        _ = (w ^ s * conj (w ^ s)) * (φ j * conj (φ j)) *
            (w ^ t * (idftMatrix N ⟨s+t,hst⟩ (p j) * conj (idftMatrix N ⟨s,hsN⟩ (p j)))) := by ring
        _ = _ := by rw [he, unit_mul (hφ j), one_mul, one_mul]
    rw [ht, norm_mul, norm_pow, hw, one_pow, one_mul]
  exact ⟨p,lag⟩

theorem orbit_attains (hN : 2 ≤ N) (U : Matrix (Fin N) (Fin N) ℂ)
    (ho : Orbit U) : fourth N U = (2 * (N : ℝ)^2 + 1) / (6 * (N : ℝ)) := by
  obtain ⟨p,lag⟩ := orbit_lags U ho
  rw [fourth, ← (truncated_dft_maximum hN).2.1, fourth]
  refine Eq.trans (sum_congr rfl (g := fun j => ∑ k, ‖(truncated N * idftMatrix N) k (p j)‖ ^ 4)
    fun j _ => ?_) (Equiv.sum_comp p (fun j => ∑ k, ‖(truncated N * idftMatrix N) k j‖ ^ 4))
  have col (V : Matrix (Fin N) (Fin N) ℂ) (l : Fin N) :
      ∑ k, ‖(truncated N * V) k l‖ ^ 4 =
      ∑ k, ‖transform N (matEntry N V l.val) k‖ ^ 4 := by
    refine sum_congr rfl fun k _ => ?_
    simp [transform, Matrix.mul_apply, matEntry, l.isLt]
  rw [col, col, column_fourth_eq (by omega), column_fourth_eq (by omega)]
  simp_rw [lag j]

/-- Sharp bound and exact classification in Theorem main_ofdm. -/
theorem sharp_bound_and_orbit (hN : 2 ≤ N) (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : IsUnitaryMatrix N U) :
    fourth N U ≤ (2 * (N : ℝ)^2 + 1) / (6 * (N : ℝ)) ∧
    (fourth N U = (2 * (N : ℝ)^2 + 1) / (6 * (N : ℝ)) ↔ Orbit U) := by
  have h := truncated_dft_maximum hN
  exact ⟨(h.2.2 U hU).trans_eq h.2.1, extremizer_orbit hN U hU, orbit_attains hN U⟩

end
end OFDMISAC.Paper1.Fourier

#print axioms OFDMISAC.Paper1.Fourier.extremizer_orbit
#print axioms OFDMISAC.Paper1.Fourier.orbit_unitary
#print axioms OFDMISAC.Paper1.Fourier.orbit_attains
#print axioms OFDMISAC.Paper1.Fourier.sharp_bound_and_orbit
