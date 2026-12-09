import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonOffsetGeometry
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality

/-! # Strict consumers of the canonical coherent offset geometry

The complete expected types below keep the space at `Fin (n + 1)` and keep the
amplitude conclusion free of a unit-phase or amplitude-identity hypothesis.
The concrete input has two nonzero coordinates and a nonreal relative phase.
At `m = 4/9` with phase `-1`, the amplitude is `1/9` and the Born mass is `1/81`.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.PoissonOffsetGeometryRegression

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped BigOperators Classical

-- Independent complete types for all five requested claims.
example (n : ℕ) (hn : 0 < n) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    Qatlib.Foundations.PureStateMath.Normalized (poissonOffsetAnchor n m) :=
  poisson_offset_anchor_normalized n hn m hm0 hm1

example (n : ℕ) (hn : 0 < n) (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1) :
    IsOrthogonalProjector (poissonOffsetProjector n m) ∧
      poissonOffsetProjector n m ≠ 0 ∧ poissonOffsetProjector n m ≠ 1 :=
  poisson_offset_projector n hn m hm0 hm1

example (n : ℕ) (hn : 0 < n) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) (hv : Qatlib.Foundations.PureStateMath.Normalized v) :
    poissonOffsetPreparation n m v ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ ∧
      ApplyGate (poissonOffsetPreparation n m v) v = poissonOffsetAnchor n m :=
  poisson_offset_preparation n hn m hm0 hm1 v hv

example (n : ℕ) (hn : 0 < n) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (z : Fin n → ℂ) (hz : ∀ j, ‖z j‖ = 1) :
    poissonOffsetOracle n m v z ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
  poisson_offset_oracle_unitary n hn m hm0 hm1 v hv z hz

example (n : ℕ) (hn : 0 < n) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (z : Fin n → ℂ) :
    Real.sqrt (branchMass (ApplyGate (poissonOffsetProjector n m)
        (ApplyGate (poissonOffsetOracle n m v z) v))) =
      ‖(m : ℂ) + (1 - m : ℂ) * ((∑ j, z j) / (n : ℂ))‖ :=
  poisson_offset_amplitude n hn m hm0 hm1 v hv z

example (n : ℕ) : poissonOffsetSelector n 0 = none := rfl

example (n : ℕ) (j : Fin n) : poissonOffsetSelector n j.succ = some j := rfl

example {n k : ℕ} (z : Fin k → ℂ) (omega : Fin n → Fin k) :
    poissonOffsetDiagonal (fun j => z (omega j)) =
      poissonSelectedPhase (poissonOffsetSelector n) z omega :=
  poisson_offset_diagonal_selected_phase z omega

private noncomputable def complexInput : Qatlib.Foundations.PureStateMath.QState (Fin 2) :=
  Fin.cases (3 / 5 : ℂ) (fun _ => 4 * Complex.I / 5)

private theorem complex_input_normalized : Qatlib.Foundations.PureStateMath.Normalized complexInput := by
  rw [normalized_iff_inner_self]
  norm_num [Qatlib.Foundations.PureStateMath.Inner, dotProduct, complexInput, Fin.sum_univ_succ,
    Complex.star_def, map_ofNat]
  ring_nf
  norm_num [Complex.I_sq]

-- The input is an actual superposition with a nonzero imaginary coordinate.
example : complexInput 0 = (3 / 5 : ℂ) ∧
    complexInput 1 = 4 * Complex.I / 5 ∧ (complexInput 1).im = (4 / 5 : ℝ) := by
  change (3/5:ℂ)=3/5 ∧ (4*Complex.I/5:ℂ)=4*Complex.I/5 ∧ (4*Complex.I/5:ℂ).im=(4/5:ℝ)
  norm_num

example : IsOrthogonalProjector (poissonOffsetProjector 1 (4 / 9)) ∧
    poissonOffsetProjector 1 (4 / 9) ≠ 0 ∧
    poissonOffsetProjector 1 (4 / 9) ≠ 1 :=
  poisson_offset_projector 1 (by norm_num) (4 / 9) (by norm_num) (by norm_num)

example : poissonOffsetProjector 1 (4 / 9) 0 0 = (4 / 9 : ℂ) := by
  simpa using poisson_offset_projector_reference 1 (4 / 9) (by norm_num)

example : poissonOffsetPreparation 1 (4 / 9) complexInput ∈
      Matrix.unitaryGroup (Fin 2) ℂ ∧
    ApplyGate (poissonOffsetPreparation 1 (4 / 9) complexInput) complexInput =
      poissonOffsetAnchor 1 (4 / 9) :=
  poisson_offset_preparation 1 (by norm_num) (4 / 9) (by norm_num) (by norm_num)
    complexInput complex_input_normalized

example : poissonOffsetOracle 1 (4 / 9) complexInput (fun _ => (-1 : ℂ)) ∈
    Matrix.unitaryGroup (Fin 2) ℂ :=
  poisson_offset_oracle_unitary 1 (by norm_num) (4 / 9) (by norm_num) (by norm_num)
    complexInput complex_input_normalized (fun _ => -1) (by intro j; simp)

-- A second unit phase retains genuinely complex coherent output at m = 1/2.
example : poissonOffsetOracle 1 (1 / 2) complexInput (fun _ => Complex.I) ∈
    Matrix.unitaryGroup (Fin 2) ℂ :=
  poisson_offset_oracle_unitary 1 (by norm_num) (1 / 2) (by norm_num) (by norm_num)
    complexInput complex_input_normalized (fun _ => Complex.I) (by intro j; simp)

example : ApplyGate (poissonOffsetProjector 1 (1 / 2))
      (ApplyGate (poissonOffsetOracle 1 (1 / 2) complexInput (fun _ => Complex.I))
        complexInput) =
    (1 / 2 + Complex.I / 2 : ℂ) • poissonOffsetAnchor 1 (1 / 2) := by
  rw [poisson_offset_projected_state 1 (by norm_num) (1 / 2) (by norm_num)
    (by norm_num) complexInput complex_input_normalized (fun _ => Complex.I)]
  congr 1
  norm_num [Fin.sum_univ_succ]
  ring

private theorem negative_offset :
    ((4 / 9 : ℝ) : ℂ) + (1 - (4 / 9 : ℝ) : ℂ) *
      ((∑ _j : Fin 1, (-1 : ℂ)) / (1 : ℂ)) = (-1 / 9 : ℂ) := by
  norm_num [Fin.sum_univ_succ, Complex.ext_iff]

private theorem negative_offset_norm : ‖(-1 / 9 : ℂ)‖ = (1 / 9 : ℝ) := by
  rw [show (-1 / 9 : ℂ) = ((-1 / 9 : ℝ) : ℂ) by norm_num,
    Complex.norm_real, Real.norm_eq_abs]
  norm_num

-- Compute the actual rank-one projected state before taking its mass or amplitude.
example : ApplyGate (poissonOffsetProjector 1 (4 / 9))
      (ApplyGate (poissonOffsetOracle 1 (4 / 9) complexInput (fun _ => (-1 : ℂ)))
        complexInput) =
    (-1 / 9 : ℂ) • poissonOffsetAnchor 1 (4 / 9) := by
  rw [poisson_offset_projected_state 1 (by norm_num) (4 / 9) (by norm_num)
    (by norm_num) complexInput complex_input_normalized (fun _ => -1)]
  rw [Nat.cast_one, negative_offset]

private theorem negative_branch_mass :
    branchMass (ApplyGate (poissonOffsetProjector 1 (4 / 9))
      (ApplyGate (poissonOffsetOracle 1 (4 / 9) complexInput (fun _ => (-1 : ℂ)))
        complexInput)) = (1 / 81 : ℝ) := by
  rw [poisson_offset_branch_mass 1 (by norm_num) (4 / 9) (by norm_num)
    (by norm_num) complexInput complex_input_normalized (fun _ => -1),
    Nat.cast_one, negative_offset, negative_offset_norm]
  norm_num

private theorem negative_branch_amplitude :
    Real.sqrt (branchMass (ApplyGate (poissonOffsetProjector 1 (4 / 9))
      (ApplyGate (poissonOffsetOracle 1 (4 / 9) complexInput (fun _ => (-1 : ℂ)))
        complexInput))) = (1 / 9 : ℝ) := by
  rw [poisson_offset_amplitude 1 (by norm_num) (4 / 9) (by norm_num)
    (by norm_num) complexInput complex_input_normalized (fun _ => -1),
    Nat.cast_one, negative_offset, negative_offset_norm]

-- In particular the amplitude cannot be mistaken for the Born probability.
example : Real.sqrt (branchMass (ApplyGate (poissonOffsetProjector 1 (4 / 9))
      (ApplyGate (poissonOffsetOracle 1 (4 / 9) complexInput (fun _ => (-1 : ℂ)))
        complexInput))) ≠
    branchMass (ApplyGate (poissonOffsetProjector 1 (4 / 9))
      (ApplyGate (poissonOffsetOracle 1 (4 / 9) complexInput (fun _ => (-1 : ℂ)))
        complexInput)) := by
  rw [negative_branch_amplitude, negative_branch_mass]
  norm_num

-- The algebraic amplitude theorem also applies to a nonunit phase table.
example : Real.sqrt (branchMass (ApplyGate (poissonOffsetProjector 1 (4 / 9))
      (ApplyGate (poissonOffsetOracle 1 (4 / 9) complexInput (fun _ => (0 : ℂ)))
        complexInput))) = (4 / 9 : ℝ) := by
  rw [poisson_offset_amplitude 1 (by norm_num) (4 / 9) (by norm_num)
    (by norm_num) complexInput complex_input_normalized (fun _ => 0)]
  have he : ((4 / 9 : ℝ) : ℂ) + (1 - (4 / 9 : ℝ) : ℂ) *
      ((∑ _j : Fin 1, (0 : ℂ)) / (1 : ℂ)) = ((4 / 9 : ℝ) : ℂ) := by simp
  rw [Nat.cast_one, he, Complex.norm_real, Real.norm_eq_abs]
  norm_num

example : Qatlib.Foundations.PureStateMath.Normalized (poissonOffsetAnchor 1 0) :=
  poisson_offset_anchor_normalized 1 (by norm_num) 0 (by norm_num) (by norm_num)

example : Qatlib.Foundations.PureStateMath.Normalized (poissonOffsetAnchor 1 1) :=
  poisson_offset_anchor_normalized 1 (by norm_num) 1 (by norm_num) (by norm_num)

#print axioms poisson_offset_anchor_normalized
#print axioms poisson_offset_projector
#print axioms poisson_offset_preparation
#print axioms poisson_offset_oracle_unitary
#print axioms poisson_offset_amplitude
#print axioms poisson_offset_overlap
#print axioms poisson_offset_projected_state
#print axioms poisson_offset_branch_mass
#print axioms poisson_offset_diagonal_selected_phase
#print axioms negative_branch_mass
#print axioms negative_branch_amplitude

end Qatlib.Tests.PoissonOffsetGeometryRegression
