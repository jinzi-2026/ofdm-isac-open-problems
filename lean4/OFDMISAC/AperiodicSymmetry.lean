import MixedMoments
import AmbiguityVolume

/-! # Aperiodic symmetries and PSK universality

The independent symbols can have different alphabet sizes in the two
experiments. The finite PSK proof uses Fourier orthogonality on the
alphabet, independently of the number of subcarriers.
-/
namespace OFDMISAC.Paper3.Hoeffding
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1
open OFDMISAC.Paper1.Fourier (truncated)
open OFDMISAC.Paper1.Ambiguity (character character_sub diff kernel grid_kernel delays)
open OFDMISAC.Paper2.Ranging (Law wordMass)
noncomputable section
variable {A : Type} [Fintype A] {N M L : ℕ}

def psk (M : ℕ) (h : 0 < M) : Law (Fin M) where
  sym i := character i 1
  p _ := 1 / (M : ℝ)
  nonneg _ := by positivity
  sum_one := by
    have hm : (M : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    simp [hm]

lemma char_pow (d : Fin M) (a : ℕ) : character d 1 ^ a = character d a := by
  rw [character,character,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem psk_mixed (hM : 5 ≤ M) {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) :
    mixed (psk M (by omega)) 1 a b = if a = b then 1 else 0 := by
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have he (i : Fin M) :
      character i 1 ^ a * conj (character i 1) ^ b = character i ((a : ℤ) - (b : ℤ)) := by
    rw [← map_pow,char_pow,char_pow]
    exact character_sub i (⟨a,by omega⟩ : Fin M) ⟨b,by omega⟩
  have hk : (a : ℤ) - (b : ℤ) ∈ delays M := by rw [delays,mem_Ioo]; omega
  have h := grid_kernel le_rfl _ hk
  simp only [kernel,one_mul] at h
  simp only [mixed,psk,one_mul,he,← mul_sum,h,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_natCast,sub_eq_zero,Int.ofNat_inj]
  split <;> simp [hm]

theorem psk_universality (hN : 0 < N) (hM : 5 ≤ M) (hL : 5 ≤ L)
    (U : Matrix (Fin N) (Fin N) ℂ) :
    variance (psk M (by omega)) (WA (psk M (by omega)) U) =
      variance (psk L (by omega)) (WA (psk L (by omega)) U) := by
  rw [aperiodic_parseval _ hN,aperiodic_parseval _ hN,variance_scale,variance_scale]
  have h := variance_match (psk M (by omega)) (psk L (by omega)) (truncated N * U) 1
    (fun _ _ _ ha hb => (psk_mixed hM ha hb).trans (psk_mixed hL ha hb).symm)
  have he : phased (truncated N * U) 1 = truncated N * U := by ext; simp [phased]
  rw [he] at h
  rw [h]

def Circular4 (d : Law A) :=
  ∀ a b, a ≤ 4 → b ≤ 4 → a ≠ b → mixed d 1 a b = 0

lemma phase_mixed (d : Law A) (hd : Circular4 d) {w : ℂ} (hw : ‖w‖ = 1)
    {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) : mixed d w a b = mixed d 1 a b := by
  have e : mixed d w a b = w^a * conj w^b * mixed d 1 a b := by
    rw [mixed,mixed,mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    simp only [map_mul,mul_pow,one_mul]
    ring
  rw [e]
  by_cases h : a = b
  · rw [h, ← mul_pow,Complex.mul_conj,Complex.normSq_eq_norm_sq,hw]
    simp
  rw [hd _ _ ha hb h,mul_zero]

theorem phase_invariance (d : Law A) (hd : Circular4 d) (hN : 0 < N)
    (U : Matrix (Fin N) (Fin N) ℂ) (p : Fin N → ℂ) (hp : ∀ i, ‖p i‖ = 1) :
    variance d (WA d (U * diagonal p)) = variance d (WA d U) := by
  have he : truncated N * (U * diagonal p) = phased (truncated N * U) p := by
    rw [← Matrix.mul_assoc]
    ext
    simp [phased]
  rw [aperiodic_parseval _ hN,aperiodic_parseval _ hN,variance_scale,variance_scale,he]
  exact congrArg _ (variance_match d d _ p (fun i _ _ => phase_mixed d hd (hp i)))

def ramp (z q : ℂ) (U : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => z * q^i.val * U i j

/-- An arbitrary constant phase and linear phase ramp preserve every squared lag. -/
theorem left_symmetry (d : Law A) (U : Matrix (Fin N) (Fin N) ℂ)
    {z q : ℂ} (hz : ‖z‖ = 1) (hq : ‖q‖ = 1) :
    WA d (ramp z q U) = WA d U := by
  funext x
  have he (n : ℕ) : Signal.signal d (ramp z q U) x n =
      z * q^n * Signal.signal d U x n := by
    rw [Signal.signal,Signal.signal,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hn : n < N <;> simp [matEntry,j.isLt,hn,ramp,mul_assoc]
  have hf (t : ℕ) :
      ‖aperiodicACF N (Signal.signal d (ramp z q U) x) t‖ =
      ‖aperiodicACF N (Signal.signal d U x) t‖ := by
    have e : aperiodicACF N (Signal.signal d (ramp z q U) x) t =
        q^t * aperiodicACF N (Signal.signal d U x) t := by
      rw [aperiodicACF,aperiodicACF,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [he,he,pow_add,map_mul]
      have h : (z*q^i)*conj (z*q^i) = 1 := by
        rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_mul,norm_pow,hz,hq]
        simp
      calc
        _ = (z*q^i)*conj (z*q^i) * (q^t * (Signal.signal d U x (i+t) *
              conj (Signal.signal d U x i))) := by ring
        _ = _ := by rw [h,one_mul]
    rw [e,norm_mul,norm_pow,hq,one_pow,one_mul]
  simp only [WA,hf]

theorem column_permutation (d : Law A) (U : Matrix (Fin N) (Fin N) ℂ)
    (p : Equiv.Perm (Fin N)) :
    variance d (WA d (fun i j => U i (p j))) = variance d (WA d U) := by
  let e := p.arrowCongr (Equiv.refl A)
  have hw (x : Fin N → A) : wordMass d (e x) = wordMass d x :=
    Equiv.prod_comp p.symm (fun i => d.p (x i))
  have hu (x : Fin N → A) : Signal.signal d (fun i j => U i (p j)) x =
      Signal.signal d U (e x) := by
    funext n
    unfold Signal.signal
    rw [← Equiv.sum_comp p (fun j => matEntry N U j.val n * d.sym (e x j))]
    refine sum_congr rfl fun j _ => ?_
    by_cases hn : n < N <;> simp [matEntry,hn,e]
  have he (f : (Fin N → A) → ℝ) : Moments.expect d (fun x => f (e x)) =
      Moments.expect d f := by
    unfold Moments.expect
    rw [← Equiv.sum_comp e (fun x => wordMass d x * f x)]
    simp only [hw]
  have eq : WA d (fun i j => U i (p j)) = fun x => WA d U (e x) := by
    funext x
    simp only [WA,hu]
  rw [eq,variance_two,variance_two,he,he (fun x => WA d U x ^ 2)]

end
end OFDMISAC.Paper3.Hoeffding

#print axioms OFDMISAC.Paper3.Hoeffding.psk_mixed
#print axioms OFDMISAC.Paper3.Hoeffding.psk_universality
#print axioms OFDMISAC.Paper3.Hoeffding.phase_invariance
#print axioms OFDMISAC.Paper3.Hoeffding.left_symmetry
#print axioms OFDMISAC.Paper3.Hoeffding.column_permutation
