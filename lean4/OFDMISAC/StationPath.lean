import StationCurves
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # A smooth unitary path with its actual tangent
Each column rotates at a constant angular velocity. The phase parameter
is real. Nonzero phase velocity implies nonzero ambient velocity. -/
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

def orbit (v : Fin N → ℝ) (t : ℝ) : Entries N :=
  entries (modulator (fun j => t * v j))

def speed (v : Fin N → ℝ) : Entries N :=
  fun i j => idftMatrix N i j * ((v j : ℂ) * Complex.I)

theorem orbit_smooth (v : Fin N → ℝ) : ContDiff ℝ ⊤ (orbit v) := by
  change ContDiff ℝ ⊤ (fun t : ℝ => fun i j => orbit v t i j)
  simp only [orbit,entries,modulator,Matrix.mul_diagonal,cis,← Complex.ofRealCLM_apply]
  fun_prop

theorem orbit_start (v : Fin N → ℝ) : orbit v 0 = entries (idftMatrix N) := by
  funext i j
  simp [orbit,entries,modulator,cis]

theorem orbit_unitary (hn : 0 < N) (v : Fin N → ℝ) (t : ℝ) :
    IsUnitaryMatrix N (Matrix.of (orbit v t)) :=
  modulator_unitary hn (fun i => t * v i)

theorem orbit_speed (v : Fin N → ℝ) : HasDerivAt (orbit v) (speed v) 0 := by
  rw [entrywise]
  intro i j
  have h := ((((hasDerivAt_id (0:ℝ)).mul_const (v j)).ofReal_comp.mul_const
    Complex.I).cexp).const_mul (idftMatrix N i j)
  simpa [orbit,entries,modulator,speed,cis] using h

theorem regular (hn : 0 < N) (v : Fin N → ℝ) (hv : v ≠ 0) :
    deriv (orbit v) 0 ≠ 0 := by
  rw [(orbit_speed v).deriv]
  intro he
  apply hv
  funext j
  have ht := congrFun (congrFun he j) j
  have hz : idftMatrix N j j ≠ 0 := by
    rw [idftMatrix]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (Complex.exp_ne_zero _)
  simpa only [speed,Pi.zero_apply,mul_eq_zero,hz,Complex.I_ne_zero,Complex.ofReal_eq_zero,
    false_or,or_false] using ht

lemma cost_path (v : Fin N → ℝ) : (fun t => cost d (orbit v t)) = along d v := rfl

end
end OFDMISAC.Paper3.Station

#print axioms OFDMISAC.Paper3.Station.orbit_smooth
#print axioms OFDMISAC.Paper3.Station.orbit_unitary
#print axioms OFDMISAC.Paper3.Station.orbit_speed
#print axioms OFDMISAC.Paper3.Station.regular
#print axioms OFDMISAC.Paper3.Station.cost_path
