import WaveInputs

/-! # Reflection invariance of the original variance

Conjugation symmetry alone suffices for an untwisted reflection. The
quarter-turn hypothesis is only used for wrapped columns of a ramp. -/
namespace OFDMISAC.Paper3.Station
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1
open OFDMISAC.Paper2.Ranging (Law wordMass)
open OFDMISAC.Paper3.Hoeffding
open OFDMISAC.Paper3.Wave
open Real
noncomputable section
variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

def Mirrors : Prop :=
  ∀ f : ℂ → ℂ, (∑ x, (d.p x : ℂ) * f (conj (d.sym x))) = ∑ x, (d.p x : ℂ) * f (d.sym x)

lemma mirrors_of_perm (e : Equiv.Perm A) (hs : ∀ a, d.sym (e a) = conj (d.sym a))
    (hp : ∀ a, d.p (e a) = d.p a) : Mirrors d := by
  intro f
  simpa only [hs,hp] using Equiv.sum_comp e (fun a => (d.p a : ℂ) * f (d.sym a))

def reflected : Law A := {d with sym := fun a => conj (d.sym a)}

lemma reflected_energy (U : Matrix (Fin N) (Fin N) ℂ) :
    WA d (fun i j => conj (U i j)) = WA (reflected d) U := by
  funext x
  have e (n : ℕ) : Signal.signal d (fun i j => conj (U i j)) x n =
      conj (Signal.signal (reflected d) U x n) := by
    unfold Signal.signal
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : n < N <;> simp [matEntry,h,reflected]
  have h (t : ℕ) : aperiodicACF N (Signal.signal d (fun i j => conj (U i j)) x) t =
      conj (aperiodicACF N (Signal.signal (reflected d) U x) t) := by
    simp only [aperiodicACF,e,map_sum,map_mul]
  simp only [WA,h,RCLike.norm_conj]

theorem reflect_cost (hn : 0 < N) (hd : Mirrors d) (U : Matrix (Fin N) (Fin N) ℂ) :
    variance d (WA d (fun i j => conj (U i j))) = variance d (WA d U) := by
  rw [reflected_energy]
  change variance (reflected d) (WA (reflected d) U) = _
  rw [aperiodic_parseval _ hn,aperiodic_parseval _ hn,variance_scale,variance_scale]
  have h : ∀ (_ : Fin N) (a b : ℕ), a ≤ 4 → b ≤ 4 →
      mixed (reflected d) 1 a b = mixed d 1 a b := by
    intro _ a b _ _
    simpa only [mixed,reflected,one_mul] using hd (fun z => z^a * conj z^b)
  have he := variance_match (reflected d) d (Fourier.truncated N * U) (fun _ => 1) h
  have e : phased (Fourier.truncated N * U) (fun _ => 1) = Fourier.truncated N * U := by
    ext
    simp [phased]
  rw [e] at he
  rw [he]

def Preserves (z : ℂ) : Prop :=
  ∀ f : ℂ → ℂ, (∑ x, (d.p x : ℂ) * f (z * d.sym x)) = ∑ x, (d.p x : ℂ) * f (d.sym x)

lemma preserves_one : Preserves d 1 := by intro f; simp

theorem right_cost (hn : 0 < N) (U : Matrix (Fin N) (Fin N) ℂ)
    (p : Fin N → ℂ) (hp : ∀ j, Preserves d (p j)) :
    variance d (WA d (U * diagonal p)) = variance d (WA d U) := by
  have e : Fourier.truncated N * (U * diagonal p) =
      phased (Fourier.truncated N * U) p := by
    rw [← Matrix.mul_assoc]
    ext
    simp [phased]
  rw [aperiodic_parseval _ hn,aperiodic_parseval _ hn,variance_scale,variance_scale,e]
  congr 1
  apply variance_match
  intro i a b _ _
  simpa only [mixed,one_mul] using hp i (fun z => z^a * conj z^b)

end
end OFDMISAC.Paper3.Station

#print axioms OFDMISAC.Paper3.Station.mirrors_of_perm
#print axioms OFDMISAC.Paper3.Station.reflect_cost
#print axioms OFDMISAC.Paper3.Station.right_cost
