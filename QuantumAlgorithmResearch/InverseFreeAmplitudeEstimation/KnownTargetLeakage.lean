import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownTargetSubspace
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PolarLeakageExecution
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP

/-! # Production of the original target's leakage measurements

Both complement and fifth projection are computed from Pi/U0/v. Their
projector laws, annihilation and the actual one-query Born probabilities
are derived under the known nondegeneracy guard, including all bad outcomes.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
variable {d : ℕ}

noncomputable def knownTargetProjector (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) : Operator d :=
  Qatlib.Concepts.Execution.WorkspaceCP.rangeProjector (knownTargetFrame Pi U0 v)
noncomputable def knownTargetComplement (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) : Operator d :=
  1-knownTargetProjector Pi U0 v
noncomputable def knownFifthProjector (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) : Operator d :=
  knownTargetOperator Pi U0 * knownTargetComplement Pi U0 v

/-- The explicit compression is Hermitian, without consulting the unknown oracle. -/
theorem known_target_compression_hermitian (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) :
    (knownTargetCompression Pi U0 v).conjTranspose = knownTargetCompression Pi U0 v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [knownTargetCompression, Matrix.conjTranspose_apply]

section Geometry
variable (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (ha : 0 < localBaseAmplitude Pi U0 v)
    (ha1 : localBaseAmplitude Pi U0 v < 1)
include hPi hU0 hv ha ha1

theorem known_target_projector_valid : IsOrthogonalProjector (knownTargetProjector Pi U0 v) :=
  Qatlib.Concepts.Execution.WorkspaceCP.rangeProjector_isOrthogonalProjector
    (known_target_frame_isometry Pi U0 v hPi hU0 hv ha ha1)

theorem known_target_complement_valid : IsOrthogonalProjector (knownTargetComplement Pi U0 v) :=
  (known_target_projector_valid Pi U0 v hPi hU0 hv ha ha1).one_sub

theorem known_target_complement_kills : knownTargetComplement Pi U0 v * knownTargetFrame Pi U0 v = 0 := by
  have hE := known_target_frame_isometry Pi U0 v hPi hU0 hv ha ha1
  simp only [knownTargetComplement, Matrix.sub_mul, Matrix.one_mul,
    knownTargetProjector, Qatlib.Concepts.Execution.WorkspaceCP.rangeProjector_mul hE, sub_self]

/-- The original known target preserves the frame and its full orthogonal complement. -/
theorem known_target_projector_commute :
    Commute (knownTargetOperator Pi U0) (knownTargetProjector Pi U0 v) := by
  have hAE := known_target_frame_invariant Pi U0 v hPi hU0 ha ha1
  have hA : (knownTargetOperator Pi U0).conjTranspose = knownTargetOperator Pi U0 :=
    (known_target_operator_projector Pi U0 hPi hU0).2
  have hEA := congrArg Matrix.conjTranspose hAE
  simp only [Matrix.conjTranspose_mul, known_target_compression_hermitian, hA] at hEA
  change knownTargetOperator Pi U0 *
      (knownTargetFrame Pi U0 v * (knownTargetFrame Pi U0 v).conjTranspose) =
    (knownTargetFrame Pi U0 v * (knownTargetFrame Pi U0 v).conjTranspose) * knownTargetOperator Pi U0
  rw [← Matrix.mul_assoc, hAE, Matrix.mul_assoc, ← hEA, ← Matrix.mul_assoc]

/-- The fifth observable is an actual known orthogonal projector, not a supplied certificate. -/
theorem known_fifth_projector_valid : IsOrthogonalProjector (knownFifthProjector Pi U0 v) := by
  apply (known_target_operator_projector Pi U0 hPi hU0).mul
    (known_target_complement_valid Pi U0 v hPi hU0 hv ha ha1)
  change knownTargetOperator Pi U0 * (1-knownTargetProjector Pi U0 v) =
    (1-knownTargetProjector Pi U0 v) * knownTargetOperator Pi U0
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    (known_target_projector_commute Pi U0 v hPi hU0 hv ha ha1).eq]

theorem known_fifth_projector_kills : knownFifthProjector Pi U0 v * knownTargetFrame Pi U0 v = 0 := by
  rw [knownFifthProjector, Matrix.mul_assoc,
    known_target_complement_kills Pi U0 v hPi hU0 hv ha ha1, Matrix.mul_zero]

/-- The actual compressed observable agrees with its explicit known formula. -/
theorem known_target_compression_eq :
    (knownTargetFrame Pi U0 v).conjTranspose * knownTargetOperator Pi U0 * knownTargetFrame Pi U0 v =
      knownTargetCompression Pi U0 v := by
  rw [Matrix.mul_assoc, known_target_frame_invariant Pi U0 v hPi hU0 ha ha1,
    ← Matrix.mul_assoc, known_target_frame_isometry Pi U0 v hPi hU0 hv ha ha1,
    Matrix.one_mul]

/-- Both original known projections are now supplied to the actual one-query consumer. -/
theorem known_target_leakage_probabilities (U : Operator d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (zero : Fin d) (delta : ℝ)
    (hc : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z•U0‖ ≤ delta) :
    (∀ k : Fin 4,
      (∑ b : Bool, polarLeakageProbability (knownTargetComplement Pi U0 v) U U0
        (knownTargetFrame Pi U0 v) zero k b) = 1 ∧
      polarLeakageProbability (knownTargetComplement Pi U0 v) U U0
        (knownTargetFrame Pi U0 v) zero k true ≤ delta^2) ∧
    ((∑ b : Bool, polarLeakageProbability (knownFifthProjector Pi U0 v) U U0
        (knownTargetFrame Pi U0 v) zero 0 b) = 1 ∧
      polarLeakageProbability (knownFifthProjector Pi U0 v) U U0
        (knownTargetFrame Pi U0 v) zero 0 true ≤ delta^2) := by
  have hE := known_target_frame_isometry Pi U0 v hPi hU0 hv ha ha1
  have hP := known_target_complement_valid Pi U0 v hPi hU0 hv ha ha1
  have hQ := known_fifth_projector_valid Pi U0 v hPi hU0 hv ha ha1
  constructor
  · intro k
    exact ⟨polar_leakage_probability_sum _ U U0 _ zero k hP hU hU0 hE,
      polar_leakage_probability_rare _ U U0 _ zero k hP hU0 hE
        (known_target_complement_kills Pi U0 v hPi hU0 hv ha ha1) delta hc⟩
  · exact ⟨polar_leakage_probability_sum _ U U0 _ zero 0 hQ hU hU0 hE,
      polar_leakage_probability_rare _ U U0 _ zero 0 hQ hU0 hE
        (known_fifth_projector_kills Pi U0 v hPi hU0 hv ha ha1) delta hc⟩

end Geometry

/-- The fifth experiment prepares exactly the original anchor, not an assumed copy of Uv. -/
theorem known_target_fifth_run (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d) :
    Run U (polarLeakageCircuit U0 (knownTargetFrame Pi U0 v) zero 0) (Qatlib.Foundations.PureStateMath.Ket zero) =
      (U0.conjTranspose * U) *ᵥ v := by
  rw [polar_leakage_circuit_run, ← Matrix.mulVec_mulVec]
  congr 1
  funext i
  simp [knownTargetFrame, polarLeakageProbe, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket]

/-- The four actual complement probes recover the residual Gram in the produced frame. -/
theorem known_target_leakage_gram (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d) :
    polarLeakageReconstruct (fun k => polarLeakageProbability (knownTargetComplement Pi U0 v)
      U U0 (knownTargetFrame Pi U0 v) zero k true) =
      (knownTargetComplement Pi U0 v * U0.conjTranspose * U * knownTargetFrame Pi U0 v).conjTranspose *
      (knownTargetComplement Pi U0 v * U0.conjTranspose * U * knownTargetFrame Pi U0 v) :=
  polar_leakage_executed_gram _ _ _ _ _

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
