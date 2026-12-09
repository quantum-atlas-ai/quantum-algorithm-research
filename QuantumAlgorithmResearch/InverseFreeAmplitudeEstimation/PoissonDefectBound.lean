import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonSafeDefect
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality

/-! # Mass bounds for the safe one-query Poisson defect

All masses are total squared amplitudes of unnormalized states. The Hilbert
norm below is used only after the explicit `toEuclidean_fromVec` conversion;
the default supremum norm on a bare `QState` is never used as a Hilbert norm.
The final estimate concerns one query with two no-wrap inputs.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open Qatlib Matrix
open scoped BigOperators Classical

section Mass

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Cauchy--Schwarz for arbitrary complex amplitude vectors, in Born masses. -/
theorem poisson_inner_norm_le_mass (psi phi : Qatlib.Foundations.PureStateMath.QState I) :
    ‖Qatlib.Foundations.PureStateMath.Inner psi phi‖ ≤
      Real.sqrt (branchMass psi) * Real.sqrt (branchMass phi) := by
  have hnorm (v : Qatlib.Foundations.PureStateMath.QState I) :
      ‖toEuclidean_fromVec v‖ = Real.sqrt (branchMass v) := by
    rw [← Real.sqrt_sq (norm_nonneg (toEuclidean_fromVec v)),
      norm_toEuclidean_fromVec_sq]
    rfl
  calc
    ‖Qatlib.Foundations.PureStateMath.Inner psi phi‖ =
        ‖inner ℂ (toEuclidean_fromVec psi) (toEuclidean_fromVec phi)‖ := by
      rw [inner_euclidean_fromVec]
    _ ≤ ‖toEuclidean_fromVec psi‖ * ‖toEuclidean_fromVec phi‖ :=
      norm_inner_le_norm (toEuclidean_fromVec psi) (toEuclidean_fromVec phi)
    _ = Real.sqrt (branchMass psi) * Real.sqrt (branchMass phi) := by
      rw [hnorm psi, hnorm phi]

/-- Cauchy--Schwarz charges both sides of a list of pairs separately.
The sum is over positions, so duplicates and zero states are retained. -/
theorem poisson_pair_mass_cauchy (xs : List (Qatlib.Foundations.PureStateMath.QState I × Qatlib.Foundations.PureStateMath.QState I)) :
    (xs.map (fun v =>
      Real.sqrt (branchMass v.1) * Real.sqrt (branchMass v.2))).sum ≤
      Real.sqrt ((xs.map (fun v => branchMass v.1)).sum) *
        Real.sqrt ((xs.map (fun v => branchMass v.2)).sum) := by
  have h := Real.sum_sqrt_mul_sqrt_le
    (f := fun k : Fin xs.length => branchMass xs[k.val].1)
    (g := fun k : Fin xs.length => branchMass xs[k.val].2)
    Finset.univ
    (fun k => branchMass_nonneg xs[k.val].1)
    (fun k => branchMass_nonneg xs[k.val].2)
  simpa only [Fin.sum_univ_fun_getElem xs (fun v =>
      Real.sqrt (branchMass v.1) * Real.sqrt (branchMass v.2)),
    Fin.sum_univ_fun_getElem xs (fun v => branchMass v.1),
    Fin.sum_univ_fun_getElem xs (fun v => branchMass v.2)] using h

end Mass

/-- The actual empty-selected projector contracts total Born mass.
This follows from complementary projective mass conservation and includes
`none` selectors and zero-dimensional visible or table registers. -/
theorem poisson_empty_selected_mass_le {N n d : ℕ}
    (select : Fin d → Option (Fin n))
    (phi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N + 2)))) :
    branchMass (ApplyGate (poissonEmptySelected (N := N) select) phi) ≤
      branchMass phi := by
  have hsum :
      ProjectiveBranchMass (poissonEmptySelected (N := N) select) false phi +
        branchMass (ApplyGate (poissonEmptySelected (N := N) select) phi) =
      branchMass phi :=
    projectiveBranchMass_add (poisson_empty_selected_projector select) phi
  have hnonneg :=
    projectiveBranchMass_nonneg (poissonEmptySelected (N := N) select) false phi
  linarith

/-- The safe cross defect of one actual selected query has constant `2`.
Both hypotheses refer to the input amplitudes; no normalization, dimension
factor, query-prefix invariant, or whole-program bound is assumed. -/
theorem poisson_selected_safe_defect_norm {N n d : ℕ}
    (rho : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1)
    (select : Fin d → Option (Fin n))
    (psi phi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N + 2))))
    (hpsi : PoissonNoWrap psi) (hphi : PoissonNoWrap phi) :
    ‖Qatlib.Foundations.PureStateMath.Inner (ApplyGate (poissonSelectedClock select (poissonClock N (-rho))) psi)
        (ApplyGate (poissonSelectedClock select (poissonClock N rho)) phi) -
      Qatlib.Foundations.PureStateMath.Inner psi phi‖ ≤
      2 * rho ^ 2 *
        (Real.sqrt (branchMass psi) * Real.sqrt (branchMass phi)) := by
  rw [poisson_selected_safe_inner rho h0 h1 select psi phi hpsi hphi]
  have hsub :
      (Qatlib.Foundations.PureStateMath.Inner psi phi - (2 * (rho : ℂ) ^ 2) *
        Qatlib.Foundations.PureStateMath.Inner psi (ApplyGate (poissonEmptySelected (N := N) select) phi)) -
          Qatlib.Foundations.PureStateMath.Inner psi phi =
      -((2 * (rho : ℂ) ^ 2) *
        Qatlib.Foundations.PureStateMath.Inner psi (ApplyGate (poissonEmptySelected (N := N) select) phi)) := by
    ring
  have hscalar : ‖(2 : ℂ) * (rho : ℂ) ^ 2‖ = 2 * rho ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_two, Complex.norm_real,
      Real.norm_of_nonneg h0]
  rw [hsub, norm_neg, norm_mul, hscalar]
  apply mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (sq_nonneg rho))
  calc
    ‖Qatlib.Foundations.PureStateMath.Inner psi (ApplyGate (poissonEmptySelected (N := N) select) phi)‖ ≤
        Real.sqrt (branchMass psi) * Real.sqrt
          (branchMass (ApplyGate (poissonEmptySelected (N := N) select) phi)) :=
      poisson_inner_norm_le_mass psi _
    _ ≤ Real.sqrt (branchMass psi) * Real.sqrt (branchMass phi) :=
      mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (poisson_empty_selected_mass_le select phi))
        (Real.sqrt_nonneg _)

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
