import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownTargetAxes
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP

/-! # Exact target decomposition with the actually measured fifth leakage

The target is not approximated by a Taylor expansion. Its full Hilbert squared
norm splits into the produced two-dimensional compression and the measured
complementary component. Only normalization/rarity, not this identity, needs
unitarity of the unknown matrix.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
variable {d : ℕ}

/-- The first coordinate in the produced plane is exactly the original anchor. -/
theorem known_target_frame_anchor (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) :
    knownTargetFrame Pi U0 v *ᵥ (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) = v := by
  funext i
  simp [knownTargetFrame, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket]

section Identity
variable (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (ha : 0 < localBaseAmplitude Pi U0 v)
    (ha1 : localBaseAmplitude Pi U0 v < 1)
include hPi hU0 hv ha ha1

/-- Leakage Gram and the actual residual compression obey the unitary identity. -/
theorem known_target_residual_gram (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    let B := knownResidualCompression Pi U U0 v
    let F := knownTargetComplement Pi U0 v * (U0.conjTranspose*U) * knownTargetFrame Pi U0 v
    B.conjTranspose*B + F.conjTranspose*F = 1 := by
  let E := knownTargetFrame Pi U0 v
  let R := U0.conjTranspose*U
  let P := knownTargetProjector Pi U0 v
  let Q := knownTargetComplement Pi U0 v
  have hE : E.conjTranspose*E=1 := known_target_frame_isometry Pi U0 v hPi hU0 hv ha ha1
  have hR : R.conjTranspose*R=1 := Matrix.mem_unitaryGroup_iff'.mp
    ((Matrix.unitaryGroup (Fin d) ℂ).mul_mem (Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary hU0) hU)
  have hQ := known_target_complement_valid Pi U0 v hPi hU0 hv ha ha1
  have hQh : Q.conjTranspose=Q := hQ.2
  have hQQ : Q*Q=Q := hQ.1
  have hsplit : P+Q=1 := by dsimp [Q, knownTargetComplement, P]; abel
  change (E.conjTranspose*R*E).conjTranspose*(E.conjTranspose*R*E) +
    (Q*R*E).conjTranspose*(Q*R*E)=1
  have hfirst : (E.conjTranspose*R*E).conjTranspose*(E.conjTranspose*R*E)=
      E.conjTranspose*R.conjTranspose*P*R*E := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      P, knownTargetProjector, Qatlib.Concepts.Execution.WorkspaceCP.rangeProjector, E, Matrix.mul_assoc]
  have hsecond : (Q*R*E).conjTranspose*(Q*R*E)=E.conjTranspose*R.conjTranspose*Q*R*E := by
    simp only [Matrix.conjTranspose_mul, hQh, Matrix.mul_assoc,
      ← Matrix.mul_assoc Q Q, hQQ]
  rw [hfirst, hsecond]
  calc
    _ = E.conjTranspose*R.conjTranspose*(P+Q)*R*E := by
      simp only [Matrix.mul_add, Matrix.add_mul]
    _ = 1 := by rw [hsplit, Matrix.mul_one, Matrix.mul_assoc E.conjTranspose,
      hR, Matrix.mul_one, hE]

/-- Exact original squared amplitude, with the fifth term supplied by actual measurement. -/
theorem known_target_amplitude_split (zero : Fin d) :
    (localBaseAmplitude Pi U v)^2 =
      ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (knownTargetCompression Pi U0 v *ᵥ
        (knownResidualCompression Pi U U0 v *ᵥ Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)))‖^2 +
      polarLeakageProbability (knownFifthProjector Pi U0 v) U U0
        (knownTargetFrame Pi U0 v) zero 0 true := by
  let E := knownTargetFrame Pi U0 v
  let A := knownTargetOperator Pi U0
  let C := knownTargetCompression Pi U0 v
  let P := knownTargetProjector Pi U0 v
  let P0 := knownTargetComplement Pi U0 v
  let R := U0.conjTranspose*U
  let x := R *ᵥ v
  let b := E.conjTranspose *ᵥ x
  have hE : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry E := known_target_frame_isometry Pi U0 v hPi hU0 hv ha ha1
  have hA : A.conjTranspose=A := (known_target_operator_projector Pi U0 hPi hU0).2
  have hAE : A*E=E*C := known_target_frame_invariant Pi U0 v hPi hU0 ha ha1
  have hEA : E.conjTranspose*A=C*E.conjTranspose := by
    have h := congrArg Matrix.conjTranspose hAE
    have hC : C.conjTranspose=C := known_target_compression_hermitian Pi U0 v
    simpa only [Matrix.conjTranspose_mul, hA, hC] using h
  have hAP : A*P=P*A := (known_target_projector_commute Pi U0 v hPi hU0 hv ha ha1).eq
  have hP0A : P0*A=A*P0 := by
    simp only [P0, knownTargetComplement, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, ← hAP, P]
  have hleft : P *ᵥ (A *ᵥ x) = E *ᵥ (C *ᵥ b) := by
    change (E*E.conjTranspose) *ᵥ (A*ᵥ x)=_
    simp only [b, Matrix.mulVec_mulVec, Matrix.mul_assoc, hEA]
  have hright : P0 *ᵥ (A*ᵥ x) = knownFifthProjector Pi U0 v *ᵥ x := by
    rw [Matrix.mulVec_mulVec, hP0A]
    rfl
  have hmass := projectiveBranchMass_add
    (known_target_projector_valid Pi U0 v hPi hU0 hv ha ha1) (A*ᵥ x)
  change Qatlib.Foundations.PureStateMath.MeasureProb (P0*ᵥ(A*ᵥ x)) Finset.univ + Qatlib.Foundations.PureStateMath.MeasureProb (P*ᵥ(A*ᵥ x)) Finset.univ =
    Qatlib.Foundations.PureStateMath.MeasureProb (A*ᵥ x) Finset.univ at hmass
  rw [hleft, hright, ← Qatlib.Concepts.BlockEncoding.Postselection.stateVector_norm_sq,
    ← Qatlib.Concepts.BlockEncoding.Postselection.stateVector_norm_sq, (Qatlib.Concepts.BlockEncoding.Postselection.Encoding.IsIsometry.stateVector_norm hE)] at hmass
  have hU0' : U0*U0.conjTranspose=1 := Matrix.mem_unitaryGroup_iff.mp hU0
  have hAx : A*ᵥ x = U0.conjTranspose *ᵥ (Pi*ᵥ(U*ᵥ v)) := by
    have he : A*R=U0.conjTranspose*Pi*U := by
      dsimp [A, knownTargetOperator, R]
      calc
        _ = U0.conjTranspose*Pi*(U0*U0.conjTranspose)*U := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU0', Matrix.mul_one]
    simp only [x, Matrix.mulVec_mulVec, he, Matrix.mul_assoc]
  have horiginal : Qatlib.Foundations.PureStateMath.MeasureProb (A*ᵥ x) Finset.univ=(localBaseAmplitude Pi U v)^2 := by
    rw [hAx, ← Qatlib.Concepts.BlockEncoding.Postselection.stateVector_norm_sq]
    exact congrArg (fun t : ℝ => t^2)
      (Qatlib.Concepts.BlockEncoding.Postselection.Encoding.IsIsometry.stateVector_norm (Matrix.mem_unitaryGroup_iff'.mp
        (Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary hU0)) _)
  have hb : knownResidualCompression Pi U U0 v *ᵥ Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2) = b := by
    simp only [knownResidualCompression, ← Matrix.mulVec_mulVec,
      known_target_frame_anchor, b, x, R, E]
  have hell : polarLeakageProbability (knownFifthProjector Pi U0 v) U U0 E zero 0 true =
      ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (knownFifthProjector Pi U0 v *ᵥ x)‖^2 := by
    rw [polarLeakageProbability, known_target_fifth_run]
    exact (Qatlib.Concepts.BlockEncoding.Postselection.stateVector_norm_sq _).symm
  rw [horiginal] at hmass
  rw [hb, hell]
  linarith

end Identity
end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
