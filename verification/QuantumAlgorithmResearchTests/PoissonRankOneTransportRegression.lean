import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonRankOneTransport
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Concepts.BlockEncoding.EncodingCore.PrepareUnitary
import Qatlib.Foundations.BornMetrics.EventProbability
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AdversaryBounds.AdvDuality

/-! # Strict consumers of same-dimension complex rank-one transport

All five public transport interfaces are independently bound below. A normalized
target `(3/5, 4i/5)` and a different input `(4/5, 3/5)` consume the actual known
rotation and canonical oracle at `m = 4/9`. The projector's complex cross
entries, transported output, mass `1/81`, and amplitude `1/9` are checked.
Zero inputs and a nonnormalized input with a nonunitary matrix also consume
the algebraic interface; the latter has projected mass `36` and amplitude `6`.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.PoissonRankOneTransportRegression

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped BigOperators Classical

-- Independently stated full interfaces: no premises on the input or oracle
-- are added to the second theorem.
example (n : ℕ) (hn : 0 < n) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (u : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) (hu : Qatlib.Foundations.PureStateMath.Normalized u) :
    poissonRankOneRotation n m u ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ ∧
      ApplyGate (poissonRankOneRotation n m u) (poissonOffsetAnchor n m) = u :=
  poisson_rankOne_rotation n hn m hm0 hm1 u hu

example (n : ℕ) (hn : 0 < n) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (u : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) (hu : Qatlib.Foundations.PureStateMath.Normalized u)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) (U : Operator (n + 1)) :
    poissonRankOneAmplitude u v (poissonRankOneRotation n m u * U) =
      poissonCanonicalAmplitude m v U :=
  poisson_rankOne_amplitude_transport n hn m hm0 hm1 u hu v U

example (n : ℕ) (m : ℝ) (u : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) :
    poissonRankOneRotation n m u = Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare u 0 *
      (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare (poissonOffsetAnchor n m) 0).conjTranspose := rfl

example {n : ℕ} (u v : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) (U : Operator (n + 1)) :
    poissonRankOneAmplitude u v U =
      Real.sqrt (branchMass (ApplyGate (outerProduct u) (ApplyGate U v))) := rfl

-- Public intermediate interfaces also have complete independent consumers.
example (n : ℕ) (hn : 0 < n) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (u : Qatlib.Foundations.PureStateMath.QState (Fin (n+1))) (hu : Qatlib.Foundations.PureStateMath.Normalized u) (x : Qatlib.Foundations.PureStateMath.QState (Fin (n+1))) :
    Qatlib.Foundations.PureStateMath.Inner u (ApplyGate (poissonRankOneRotation n m u) x) =
      Qatlib.Foundations.PureStateMath.Inner (poissonOffsetAnchor n m) x :=
  poisson_rankOne_inner_transport n hn m hm0 hm1 u hu x

example (n : ℕ) (hn : 0 < n) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (u : Qatlib.Foundations.PureStateMath.QState (Fin (n+1))) (hu : Qatlib.Foundations.PureStateMath.Normalized u) (x : Qatlib.Foundations.PureStateMath.QState (Fin (n+1))) :
    ApplyGate (outerProduct u) (ApplyGate (poissonRankOneRotation n m u) x) =
      ApplyGate (poissonRankOneRotation n m u) (ApplyGate (poissonOffsetProjector n m) x) :=
  poisson_rankOne_projected_state_transport n hn m hm0 hm1 u hu x

example (n : ℕ) (hn : 0 < n) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (u : Qatlib.Foundations.PureStateMath.QState (Fin (n+1))) (hu : Qatlib.Foundations.PureStateMath.Normalized u) (x : Qatlib.Foundations.PureStateMath.QState (Fin (n+1))) :
    branchMass (ApplyGate (outerProduct u) (ApplyGate (poissonRankOneRotation n m u) x)) =
      branchMass (ApplyGate (poissonOffsetProjector n m) x) :=
  poisson_rankOne_branch_mass_transport n hn m hm0 hm1 u hu x

private noncomputable def phaseTarget : Qatlib.Foundations.PureStateMath.QState (Fin 2) :=
  Fin.cases (3 / 5 : ℂ) (fun _ => 4 * Complex.I / 5)

private noncomputable def phaseInput : Qatlib.Foundations.PureStateMath.QState (Fin 2) :=
  Fin.cases (4 / 5 : ℂ) (fun _ => (3 / 5 : ℂ))

private theorem phase_target_normalized : Qatlib.Foundations.PureStateMath.Normalized phaseTarget := by
  rw [normalized_iff_inner_self]
  norm_num [Qatlib.Foundations.PureStateMath.Inner, dotProduct, phaseTarget, Fin.sum_univ_succ,
    Complex.star_def, map_ofNat]
  ring_nf
  norm_num [Complex.I_sq]

private theorem phase_input_normalized : Qatlib.Foundations.PureStateMath.Normalized phaseInput := by
  rw [normalized_iff_inner_self]
  norm_num [Qatlib.Foundations.PureStateMath.Inner, dotProduct, phaseInput, Fin.sum_univ_succ,
    Complex.star_def, map_ofNat]

example : phaseTarget 0 = (3 / 5 : ℂ) ∧
    phaseTarget 1 = 4 * Complex.I / 5 ∧
    (phaseTarget 1).im = (4 / 5 : ℝ) := by
  change (3 / 5 : ℂ) = 3 / 5 ∧
    (4 * Complex.I / 5 : ℂ) = 4 * Complex.I / 5 ∧
    (4 * Complex.I / 5 : ℂ).im = (4 / 5 : ℝ)
  norm_num

example : phaseInput ≠ phaseTarget := by
  intro h
  have hzero := congrArg (fun x : Qatlib.Foundations.PureStateMath.QState (Fin 2) => (x 0).re) h
  norm_num [phaseInput, phaseTarget] at hzero

-- The cross entries fix the conjugation sign of the relative complex phase.
example : outerProduct phaseTarget 0 0 = (9 / 25 : ℂ) ∧
    outerProduct phaseTarget 0 1 = -12 * Complex.I / 25 ∧
    outerProduct phaseTarget 1 0 = 12 * Complex.I / 25 ∧
    outerProduct phaseTarget 1 1 = (16 / 25 : ℂ) := by
  change (3/5:ℂ)*star (3/5:ℂ) = 9/25 ∧
    (3/5:ℂ)*star (4*Complex.I/5) = -12*Complex.I/25 ∧
    (4*Complex.I/5)*star (3/5:ℂ) = 12*Complex.I/25 ∧
    (4*Complex.I/5)*star (4*Complex.I/5) = (16/25:ℂ)
  norm_num [Complex.star_def, Complex.ext_iff, map_ofNat]

example : IsOrthogonalProjector (outerProduct phaseTarget) :=
  isOrthogonalProjector_outerProduct phase_target_normalized

example : poissonRankOneRotation 1 (4 / 9) phaseTarget ∈
      Matrix.unitaryGroup (Fin 2) ℂ ∧
    ApplyGate (poissonRankOneRotation 1 (4 / 9) phaseTarget)
      (poissonOffsetAnchor 1 (4 / 9)) = phaseTarget :=
  poisson_rankOne_rotation 1 (by norm_num) (4 / 9) (by norm_num) (by norm_num)
    phaseTarget phase_target_normalized

private noncomputable def canonicalOracle : Operator 2 :=
  poissonOffsetOracle 1 (4 / 9) phaseInput (fun _ => (-1 : ℂ))

private noncomputable def transportedOracle : Operator 2 :=
  poissonRankOneRotation 1 (4 / 9) phaseTarget * canonicalOracle

private theorem canonical_oracle_unitary :
    canonicalOracle ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  poisson_offset_oracle_unitary 1 (by norm_num) (4 / 9) (by norm_num) (by norm_num)
    phaseInput phase_input_normalized (fun _ => -1) (by intro j; simp)

example : transportedOracle ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  (Matrix.unitaryGroup (Fin 2) ℂ).mul_mem
    (poisson_rankOne_rotation 1 (by norm_num) (4 / 9) (by norm_num) (by norm_num)
      phaseTarget phase_target_normalized).1 canonical_oracle_unitary

example : poissonRankOneAmplitude phaseTarget phaseInput transportedOracle =
    poissonCanonicalAmplitude (4 / 9) phaseInput canonicalOracle :=
  poisson_rankOne_amplitude_transport 1 (by norm_num) (4 / 9) (by norm_num)
    (by norm_num) phaseTarget phase_target_normalized phaseInput canonicalOracle

private theorem negative_offset :
    ((4 / 9 : ℝ) : ℂ) + (1 - (4 / 9 : ℝ) : ℂ) *
      ((∑ _j : Fin 1, (-1 : ℂ)) / (1 : ℂ)) = (-1 / 9 : ℂ) := by
  norm_num [Fin.sum_univ_succ, Complex.ext_iff]

private theorem negative_offset_norm : ‖(-1 / 9 : ℂ)‖ = (1 / 9 : ℝ) := by
  rw [show (-1 / 9 : ℂ) = ((-1 / 9 : ℝ) : ℂ) by norm_num,
    Complex.norm_real, Real.norm_eq_abs]
  norm_num

-- Transport the actual projected state, before taking mass or its square root.
example : ApplyGate (outerProduct phaseTarget)
      (ApplyGate transportedOracle phaseInput) = (-1 / 9 : ℂ) • phaseTarget := by
  rw [transportedOracle, applyGate_mul,
    poisson_rankOne_projected_state_transport 1 (by norm_num) (4 / 9)
      (by norm_num) (by norm_num) phaseTarget phase_target_normalized,
    canonicalOracle,
    poisson_offset_projected_state 1 (by norm_num) (4 / 9) (by norm_num)
      (by norm_num) phaseInput phase_input_normalized (fun _ => -1),
    Nat.cast_one, negative_offset]
  change poissonRankOneRotation 1 (4 / 9) phaseTarget *ᵥ
    ((-1 / 9 : ℂ) • poissonOffsetAnchor 1 (4 / 9)) = _
  rw [Matrix.mulVec_smul]
  change (-1 / 9 : ℂ) • ApplyGate (poissonRankOneRotation 1 (4 / 9) phaseTarget)
    (poissonOffsetAnchor 1 (4 / 9)) = _
  rw [(poisson_rankOne_rotation 1 (by norm_num) (4 / 9) (by norm_num)
    (by norm_num) phaseTarget phase_target_normalized).2]

private theorem transported_branch_mass :
    branchMass (ApplyGate (outerProduct phaseTarget)
      (ApplyGate transportedOracle phaseInput)) = (1 / 81 : ℝ) := by
  rw [transportedOracle, applyGate_mul,
    poisson_rankOne_branch_mass_transport 1 (by norm_num) (4 / 9)
      (by norm_num) (by norm_num) phaseTarget phase_target_normalized,
    canonicalOracle,
    poisson_offset_branch_mass 1 (by norm_num) (4 / 9) (by norm_num)
      (by norm_num) phaseInput phase_input_normalized (fun _ => -1),
    Nat.cast_one, negative_offset, negative_offset_norm]
  norm_num

private theorem transported_amplitude :
    poissonRankOneAmplitude phaseTarget phaseInput transportedOracle = (1 / 9 : ℝ) := by
  rw [transportedOracle,
    poisson_rankOne_amplitude_transport 1 (by norm_num) (4 / 9) (by norm_num)
      (by norm_num) phaseTarget phase_target_normalized phaseInput canonicalOracle]
  change Real.sqrt (branchMass (ApplyGate (poissonOffsetProjector 1 (4 / 9))
    (ApplyGate canonicalOracle phaseInput))) = _
  rw [canonicalOracle,
    poisson_offset_amplitude 1 (by norm_num) (4 / 9) (by norm_num)
      (by norm_num) phaseInput phase_input_normalized (fun _ => -1),
    Nat.cast_one, negative_offset, negative_offset_norm]

example : poissonRankOneAmplitude phaseTarget phaseInput transportedOracle ≠
    branchMass (ApplyGate (outerProduct phaseTarget)
      (ApplyGate transportedOracle phaseInput)) := by
  rw [transported_amplitude, transported_branch_mass]
  norm_num

-- Zero input remains compatible with an arbitrary matrix, with no physical promise.
example (U : Operator 2) :
    poissonRankOneAmplitude phaseTarget (0 : Qatlib.Foundations.PureStateMath.QState (Fin 2))
        (poissonRankOneRotation 1 (4 / 9) phaseTarget * U) = 0 ∧
      poissonCanonicalAmplitude (4 / 9) (0 : Qatlib.Foundations.PureStateMath.QState (Fin 2)) U = 0 := by
  constructor
  · simp [poissonRankOneAmplitude, ApplyGate, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb]
  · simp [poissonCanonicalAmplitude, ApplyGate, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb]

example (v : Qatlib.Foundations.PureStateMath.QState (Fin 2)) :
    poissonRankOneAmplitude phaseTarget v
      (poissonRankOneRotation 1 (4 / 9) phaseTarget * (0 : Operator 2)) = 0 := by
  simp [poissonRankOneAmplitude, ApplyGate, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb]

private noncomputable def unnormalizedInput : Qatlib.Foundations.PureStateMath.QState (Fin 2) :=
  (2 : ℂ) • poissonOffsetAnchor 1 (4 / 9)

private noncomputable def nonunitaryGate : Operator 2 := (3 : ℂ) • (1 : Operator 2)

private theorem unnormalized_input_mass : branchMass unnormalizedInput = 4 := by
  change Qatlib.Foundations.PureStateMath.MeasureProb ((2 : ℂ) • poissonOffsetAnchor 1 (4 / 9)) Finset.univ = 4
  rw [measureProb_smul, measureProb_univ
    (poisson_offset_anchor_normalized 1 (by norm_num) (4 / 9) (by norm_num) (by norm_num))]
  norm_num

example : ¬ Qatlib.Foundations.PureStateMath.Normalized unnormalizedInput := by
  intro h
  have hmass : branchMass unnormalizedInput = 1 := measureProb_univ h
  rw [unnormalized_input_mass] at hmass
  norm_num at hmass

example : nonunitaryGate ∉ Matrix.unitaryGroup (Fin 2) ℂ := by
  intro h
  have hUU : nonunitaryGate.conjTranspose * nonunitaryGate = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp h
  have hzero := congrArg (fun A : Operator 2 => A 0 0) hUU
  norm_num [nonunitaryGate, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_succ, Complex.star_def] at hzero

-- This is a nonzero algebraic consumer with neither normalization of v nor
-- unitarity of U; its amplitude is allowed to exceed one.
example : poissonRankOneAmplitude phaseTarget unnormalizedInput
      (poissonRankOneRotation 1 (4 / 9) phaseTarget * nonunitaryGate) =
    poissonCanonicalAmplitude (4 / 9) unnormalizedInput nonunitaryGate :=
  poisson_rankOne_amplitude_transport 1 (by norm_num) (4 / 9) (by norm_num)
    (by norm_num) phaseTarget phase_target_normalized unnormalizedInput nonunitaryGate

private theorem scaled_output :
    ApplyGate (poissonRankOneRotation 1 (4 / 9) phaseTarget * nonunitaryGate)
      unnormalizedInput = (6 : ℂ) • phaseTarget := by
  rw [applyGate_mul]
  change poissonRankOneRotation 1 (4 / 9) phaseTarget *ᵥ
    (((3 : ℂ) • (1 : Operator 2)) *ᵥ
      ((2 : ℂ) • poissonOffsetAnchor 1 (4 / 9))) = _
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, Matrix.mulVec_smul,
    show (3 * 2 : ℂ) = 6 by norm_num]
  change (6 : ℂ) • ApplyGate (poissonRankOneRotation 1 (4 / 9) phaseTarget)
    (poissonOffsetAnchor 1 (4 / 9)) = _
  rw [(poisson_rankOne_rotation 1 (by norm_num) (4 / 9) (by norm_num)
    (by norm_num) phaseTarget phase_target_normalized).2]

private theorem scaled_branch_mass :
    branchMass (ApplyGate (outerProduct phaseTarget)
      (ApplyGate (poissonRankOneRotation 1 (4 / 9) phaseTarget * nonunitaryGate)
        unnormalizedInput)) = 36 := by
  rw [scaled_output]
  change Qatlib.Foundations.PureStateMath.MeasureProb (outerProduct phaseTarget *ᵥ ((6 : ℂ) • phaseTarget)) Finset.univ = 36
  rw [Matrix.mulVec_smul, outerProduct_mulVec, inner_self_eq_one phase_target_normalized,
    one_smul, measureProb_smul, measureProb_univ phase_target_normalized]
  norm_num

example : poissonRankOneAmplitude phaseTarget unnormalizedInput
    (poissonRankOneRotation 1 (4 / 9) phaseTarget * nonunitaryGate) = 6 := by
  change Real.sqrt (branchMass (ApplyGate (outerProduct phaseTarget)
    (ApplyGate (poissonRankOneRotation 1 (4 / 9) phaseTarget * nonunitaryGate)
      unnormalizedInput))) = 6
  rw [scaled_branch_mass, show (36 : ℝ) = (6 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : 0 ≤ (6 : ℝ))]

-- Both endpoint offsets retain the same-dimensional rotation guarantee.
example : poissonRankOneRotation 1 0 phaseTarget ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    ApplyGate (poissonRankOneRotation 1 0 phaseTarget) (poissonOffsetAnchor 1 0) =
      phaseTarget :=
  poisson_rankOne_rotation 1 (by norm_num) 0 (by norm_num) (by norm_num)
    phaseTarget phase_target_normalized

example : poissonRankOneRotation 1 1 phaseTarget ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    ApplyGate (poissonRankOneRotation 1 1 phaseTarget) (poissonOffsetAnchor 1 1) =
      phaseTarget :=
  poisson_rankOne_rotation 1 (by norm_num) 1 (by norm_num) (by norm_num)
    phaseTarget phase_target_normalized

#print axioms poisson_rankOne_rotation
#print axioms poisson_rankOne_inner_transport
#print axioms poisson_rankOne_projected_state_transport
#print axioms poisson_rankOne_branch_mass_transport
#print axioms poisson_rankOne_amplitude_transport
#print axioms transported_branch_mass
#print axioms transported_amplitude
#print axioms scaled_output
#print axioms scaled_branch_mass

end Qatlib.Tests.PoissonRankOneTransportRegression
