import QuarticLayers

/-! # Bidegrees of symbol polynomials
Bounds refer to each coordinate separately. The inductive description
keeps the integrability proof independent of the number of monomials. -/
namespace OFDMISAC.Paper3.Population
open Finset
open scoped ComplexConjugate
noncomputable section
variable {N : ℕ}

def mon (a b : Fin N → ℕ) (x : Fin N → ℂ) := ∏ i, x i ^ a i * conj (x i) ^ b i

inductive Poly (r s : ℕ) : ((Fin N → ℂ) → ℂ) → Prop where
  | atom (a b : Fin N → ℕ) (ha : ∀ i, a i ≤ r) (hb : ∀ i, b i ≤ s) :
      Poly r s (mon a b)
  | zero : Poly r s (fun _ => 0)
  | scale (c : ℂ) {f} (h : Poly r s f) : Poly r s (fun x => c * f x)
  | add {f g} (h : Poly r s f) (k : Poly r s g) : Poly r s (fun x => f x + g x)

variable {r s u v : ℕ} {f g : (Fin N → ℂ) → ℂ}

lemma Poly.sum {ι : Type} (t : Finset ι) (F : ι → (Fin N → ℂ) → ℂ)
    (h : ∀ i, Poly r s (F i)) : Poly r s (fun x => ∑ i ∈ t, F i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (Poly.zero (N := N) (r := r) (s := s))
  | @insert i t hi ih => simpa only [sum_insert hi] using (h i).add ih

lemma Poly.coord (j : Fin N) : Poly 1 0 (fun x : Fin N → ℂ => x j) := by
  have h := Poly.atom (r := 1) (s := 0) (fun i => if i = j then 1 else 0)
    (fun _ => 0) (by intro i; split <;> simp) (fun _ => le_rfl)
  have e : mon (fun i => if i = j then 1 else 0) (fun _ => 0) =
      (fun x : Fin N → ℂ => x j) := by
    funext x
    simp [mon, apply_ite]
  rw [e] at h
  exact h

lemma Poly.star (h : Poly r s f) : Poly s r (fun x => conj (f x)) := by
  induction h with
  | atom a b ha hb =>
    have e : (fun x => conj (mon a b x)) = mon b a := by
      funext x
      simp only [mon,map_prod,map_mul,map_pow,starRingEnd_self_apply]
      exact prod_congr rfl fun _ _ => mul_comm _ _
    rw [e]
    exact Poly.atom b a hb ha
  | zero => simpa using (Poly.zero (N := N) (r := s) (s := r))
  | scale c _ ih => simpa only [map_mul] using ih.scale (conj c)
  | add _ _ ih ik => simpa only [map_add] using ih.add ik

lemma Poly.mul (h : Poly r s f) (k : Poly u v g) :
    Poly (r+u) (s+v) (fun x => f x * g x) := by
  induction h with
  | zero => simpa using (Poly.zero (N := N) (r := r+u) (s := s+v))
  | scale c _ ih => simpa only [mul_assoc] using ih.scale c
  | add _ _ ih ik => simpa only [add_mul] using ih.add ik
  | atom a b ha hb =>
    induction k with
    | zero => simpa using (Poly.zero (N := N) (r := r+u) (s := s+v))
    | scale c _ ih => simpa only [mul_left_comm c] using ih.scale c
    | add _ _ ih ik => simpa only [mul_add] using ih.add ik
    | atom l m hl hm =>
      have eq : (fun x => mon a b x * mon l m x) = mon (a+l) (b+m) := by
        funext x
        simp only [mon,Pi.add_apply,pow_add,prod_mul_distrib]
        ring
      rw [eq]
      exact Poly.atom _ _ (fun i => Nat.add_le_add (ha i) (hl i))
        (fun i => Nat.add_le_add (hb i) (hm i))

end
end OFDMISAC.Paper3.Population

#print axioms OFDMISAC.Paper3.Population.Poly.coord
#print axioms OFDMISAC.Paper3.Population.Poly.mul
