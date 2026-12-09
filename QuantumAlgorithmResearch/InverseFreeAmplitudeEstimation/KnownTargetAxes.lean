import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownTargetLeakage
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseConfidence
import Qatlib.Concepts.AmplitudeCore.InvFreePhase.SubspaceUnitary
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.PauliClifford.ExactRank.MeasuredPauliShadows
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open QuantumAlgorithmResearch.InvFreeAmpRate.PhaseEstimation
open Qatlib.Concepts.HhlAlgorithms.Postselection

/-! # Actual Pauli bases produced from original known data

The algebraic Pauli convention uses T C T-adjoint. The physical compiler uses
B-adjoint R B, so the gate lifted into the known frame is T-adjoint, not T.
The new basis matrices contain no unknown oracle or unknown residual eigenvectors.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
variable {d : ℕ}

noncomputable def knownCoordinatePair (p m : Fin d) : Matrix (Fin d) (Fin 2) ℂ :=
  fun i j => if j=0 then Qatlib.Foundations.PureStateMath.Ket p i else Qatlib.Foundations.PureStateMath.Ket m i

/-- Coordinate compression selects exactly the designated rows and columns. -/
theorem known_coordinate_compress (p m : Fin d) (X : Operator d) :
    (knownCoordinatePair p m).conjTranspose * X * knownCoordinatePair p m =
      !![X p p, X p m; X m p, X m m] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [knownCoordinatePair, Matrix.mul_apply, Matrix.conjTranspose_apply, Qatlib.Foundations.PureStateMath.Ket]

noncomputable def knownTargetAxisBasis (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m : Fin d) (j : Fin 3) : Operator d :=
  Qatlib.Concepts.AmplitudeCore.InvFreePhase.frameUnitary (knownTargetFrame Pi U0 v) (pauliBasisMatrix j).conjTranspose *
    knownTargetBasis Pi U0 v p m

noncomputable def knownResidualCompression (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) : Operator 2 :=
  (knownTargetFrame Pi U0 v).conjTranspose * (U0.conjTranspose*U) * knownTargetFrame Pi U0 v

section Geometry
variable (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (ha : 0 < localBaseAmplitude Pi U0 v)
    (ha1 : localBaseAmplitude Pi U0 v < 1) (p m : Fin d) (hpm : p ≠ m)
include hPi hU0 hv ha ha1 hpm

/-- The full two-column construction produces exactly the original invariant frame. -/
theorem known_target_basis_frame :
    knownTargetBasis Pi U0 v p m * knownCoordinatePair p m = knownTargetFrame Pi U0 v := by
  have h := known_target_basis_columns Pi U0 v hPi hU0 hv ha ha1 p m hpm
  ext i j
  fin_cases j
  · simpa [knownCoordinatePair, knownTargetFrame, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      using congrFun h.2.1 i
  · simpa [knownCoordinatePair, knownTargetFrame, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      using congrFun h.2.2 i

/-- Every axis basis is a known full-space unitary, with the required direction. -/
theorem known_target_axis_unitary (j : Fin 3) :
    knownTargetAxisBasis Pi U0 v p m j ∈ Matrix.unitaryGroup (Fin d) ℂ :=
  (Matrix.unitaryGroup (Fin d) ℂ).mul_mem
    (Qatlib.Concepts.AmplitudeCore.InvFreePhase.frameUnitary_unitary _ (known_target_frame_isometry Pi U0 v hPi hU0 hv ha ha1)
      _ (Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary (pauliBasisMatrix_unitary j)))
    (known_target_basis_columns Pi U0 v hPi hU0 hv ha ha1 p m hpm).1

/-- The axis columns are the original frame times the adjoint Pauli change of basis. -/
theorem known_target_axis_columns (j : Fin 3) :
    knownTargetAxisBasis Pi U0 v p m j * knownCoordinatePair p m =
      knownTargetFrame Pi U0 v * (pauliBasisMatrix j).conjTranspose := by
  rw [knownTargetAxisBasis, Matrix.mul_assoc,
    known_target_basis_frame Pi U0 v hPi hU0 hv ha ha1 p m hpm,
    Qatlib.Concepts.AmplitudeCore.InvFreePhase.frameUnitary_frame _ (known_target_frame_isometry Pi U0 v hPi hU0 hv ha ha1)]

/-- Compression of the original oracle circuit has the algebraic Pauli convention exactly. -/
theorem known_target_axis_compression (U : Operator d) (j : Fin 3) :
    let B := knownTargetAxisBasis Pi U0 v p m j
    (knownCoordinatePair p m).conjTranspose * (B.conjTranspose*(U0.conjTranspose*U)*B) *
      knownCoordinatePair p m =
        pauliBasisMatrix j * knownResidualCompression Pi U U0 v * (pauliBasisMatrix j).conjTranspose := by
  let E := knownTargetFrame Pi U0 v
  let K := knownCoordinatePair p m
  let B := knownTargetAxisBasis Pi U0 v p m j
  let T := pauliBasisMatrix j
  have hBK : B*K=E*T.conjTranspose :=
    known_target_axis_columns Pi U0 v hPi hU0 hv ha ha1 p m hpm j
  change K.conjTranspose*(B.conjTranspose*(U0.conjTranspose*U)*B)*K = _
  calc
    _ = (B*K).conjTranspose*(U0.conjTranspose*U)*(B*K) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hBK]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      knownResidualCompression, Matrix.mul_assoc, E, T]

/-- The same actual diagonal signal is the one used by the polar inverse. -/
theorem known_target_axis_signal (U : Operator d) (j : Fin 3) :
    let B := knownTargetAxisBasis Pi U0 v p m j
    (B.conjTranspose*(U0.conjTranspose*U)*B) p p *
      star ((B.conjTranspose*(U0.conjTranspose*U)*B) m m) =
        polarAxisProduct (knownResidualCompression Pi U U0 v) j := by
  have h := known_target_axis_compression Pi U0 v hPi hU0 hv ha ha1 p m hpm U j
  dsimp only at h ⊢
  rw [known_coordinate_compress] at h
  have hp := congrArg (fun X : Operator 2 => X 0 0) h
  have hm := congrArg (fun X : Operator 2 => X 1 1) h
  simpa only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val_succ, polarAxisProduct] using congrArg₂
    (fun x y : ℂ => x*star y) hp hm

end Geometry

/-- Original known data now supply the basis to the complete actual phase protocol.
This is one axis; the full three-axis/leakage joint report is a separate consumer. -/
theorem known_target_axis_success_and_queries
    (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (ha : 0 < localBaseAmplitude Pi U0 v) (ha1 : localBaseAmplitude Pi U0 v < 1)
    (p m zero : Fin d) (hpm : p ≠ m) (j : Fin 3) (delta tau : ℝ) (hd : delta ≤ 1/32)
    (hc : ∃ zeta : ℂ, ‖zeta‖=1 ∧ ‖U-zeta•U0‖ ≤ delta)
    (ht0 : 0 < tau) (ht1 : tau < 1/4) :
    let B := knownTargetAxisBasis Pi U0 v p m j
    let z := polarAxisProduct (knownResidualCompression Pi U U0 v) j
    (253/256 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : FiveRepeatedRecord 3 delta tau => |fiveConfidentEstimate delta tau omega-z.arg| ≤ tau),
      fiveRepeatedMass B U U0 p m zero hpm 3 delta tau omega) ∧
    (∀ r : FiveFreshCoins (fiveRepeatedPower 3 delta tau),
      (freshDataQueries (fiveRepeatedProgram B U0 p m zero 3 delta tau r) : ℝ) ≤
        600000*(1/tau+delta^2/tau^2)) := by
  have h := five_confident_success_and_queries (knownTargetAxisBasis Pi U0 v p m j) U U0
    (known_target_axis_unitary Pi U0 v hPi hU0 hv ha ha1 p m hpm j) hU hU0
    p m zero hpm delta tau hd hc ht0 ht1
  rwa [known_target_axis_signal Pi U0 v hPi hU0 hv ha ha1 p m hpm U j] at h

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
