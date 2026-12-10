import QuantumAlgorithmResearch.CouplingCPCharacterization.ObservedMapLaws
import Qatlib.Concepts.SharedAncilla.AncillaProduct.SharedAncillaUnitaryProduct
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Foundations.OperatorErrors.OperatorError
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
open Qatlib.Foundations.InstrumentCore.Measurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.SharedAncilla.AncillaProduct
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# Reference-stable error of the complete actual observed program

The actual and ideal trees have the same existing-label measurement and the
same two environment measurements/resets. Their difference comes only from
the certified unitary prefixes. All leaves and arbitrary raw inputs are kept.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSource

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
open Matrix FixedWord
open scoped BigOperators Matrix.Norms.L2Operator

private noncomputable def inputProjection (o : Fin 2) : Operator 2048 :=
  Projector (Finset.univ.filter (fun x : Fin 2048 =>
    readWire 4 ((bitVecEquiv 11).symm x) = o))

private noncomputable def actualBranch (o : Fin 2) : Operator 2048 :=
  relabelGate (bitVecEquiv 11) (actualPrefix (decide (o ≠ 0)))

private noncomputable def idealBranch (o : Fin 2) : Operator 2048 :=
  relabelGate (bitVecEquiv 11) (idealPrefix (decide (o ≠ 0)))

private noncomputable def suffixChannel : QuantumChannel 2048 2048 :=
  leafChannel (relabelObserved (bitVecEquiv 11) eraseEnvironment)
    (relabelObserved_wellFormed (bitVecEquiv 11) eraseEnvironment eraseEnvironment_wellFormed)

private theorem suffixChannel_map : suffixChannel.map = programMap eraseEnvironment := rfl

/-- The first measured label is retained as an unnormalized branch, then the actual suffix runs. -/
private theorem actual_decomposition :
    programMap contextualProgram = ∑ o : Fin 2,
      (programMap eraseEnvironment).comp
        ((conjBranch (actualBranch o)).comp (conjBranch (inputProjection o))) := by
  apply LinearMap.ext
  intro A
  conv_rhs => rw [LinearMap.sum_apply]
  change programMap contextualProgram A = ∑ o : Fin 2,
    programMap eraseEnvironment (actualBranch o *
      (inputProjection o * A * (inputProjection o).conjTranspose) * (actualBranch o).conjTranspose)
  rw [contextualProgram,programMap_measure]
  apply Finset.sum_congr rfl
  intro o _
  dsimp only
  rw [programMap_prependWord]
  rfl

private theorem ideal_decomposition :
    programMap idealProgram = ∑ o : Fin 2,
      (programMap eraseEnvironment).comp
        ((conjBranch (idealBranch o)).comp (conjBranch (inputProjection o))) := by
  apply LinearMap.ext
  intro A
  conv_rhs => rw [LinearMap.sum_apply]
  change programMap idealProgram A = ∑ o : Fin 2,
    programMap eraseEnvironment (idealBranch o *
      (inputProjection o * A * (inputProjection o).conjTranspose) * (idealBranch o).conjTranspose)
  rw [idealProgram,programMap_measure]
  apply Finset.sum_congr rfl
  intro o _
  dsimp only
  rw [programMap_gate]
  rfl

private noncomputable def projectedInput (o : Fin 2) (r : ℕ)
    (X : Matrix (Fin 2048 × Fin r) (Fin 2048 × Fin r) ℂ) :=
  TensorGate (inputProjection o) (1 : Operator r) * X *
    (TensorGate (inputProjection o) (1 : Operator r)).conjTranspose

private noncomputable def prefixDifference (o : Fin 2) (r : ℕ)
    (X : Matrix (Fin 2048 × Fin r) (Fin 2048 × Fin r) ℂ) :=
  TensorGate (actualBranch o) (1 : Operator r) * projectedInput o r X *
      (TensorGate (actualBranch o) (1 : Operator r)).conjTranspose -
    TensorGate (idealBranch o) (1 : Operator r) * projectedInput o r X *
      (TensorGate (idealBranch o) (1 : Operator r)).conjTranspose

private theorem reference_difference (r : ℕ)
    (X : Matrix (Fin 2048 × Fin r) (Fin 2048 × Fin r) ℂ) :
    withReference (programMap contextualProgram) r X -
        withReference (programMap idealProgram) r X =
      ∑ o : Fin 2, tensorLeft (programMap eraseEnvironment) (prefixDifference o r X) := by
  rw [withReference_eq_tensorLeft,withReference_eq_tensorLeft,
    actual_decomposition,ideal_decomposition,tensorLeft_sum,tensorLeft_sum]
  simp only [tensorLeft_comp,tensorLeft_conjBranch]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro o _
  rw [← tensorLeft_sub]
  rfl

private theorem inputProjection_norm (o : Fin 2) : ‖inputProjection o‖ ≤ 1 := by
  apply shared_projector_norm_le_one
  exact ⟨projector_mul_self _,projector_conjTranspose _⟩

private theorem projectedInput_traceNorm (o : Fin 2) (r : ℕ)
    (X : Matrix (Fin 2048 × Fin r) (Fin 2048 × Fin r) ℂ) :
    Matrix.traceNorm (projectedInput o r X) ≤ Matrix.traceNorm X := by
  have hp : ‖TensorGate (inputProjection o) (1 : Operator r)‖ ≤ 1 := by
    rw [l2_norm_tensorGate]
    exact (mul_le_mul (inputProjection_norm o) l2_norm_one_le
      (norm_nonneg _) zero_le_one).trans_eq (by ring)
  have hph : ‖(TensorGate (inputProjection o) (1 : Operator r)).conjTranspose‖ ≤ 1 := by
    rwa [Matrix.l2_opNorm_conjTranspose]
  exact Matrix.traceNorm_sandwich_le hp hph

private theorem suffix_reference_bound (r : ℕ)
    (X : Matrix (Fin 2048 × Fin r) (Fin 2048 × Fin r) ℂ) :
    Matrix.traceNorm (tensorLeft (programMap eraseEnvironment) X) ≤ 2 * Matrix.traceNorm X := by
  rw [← suffixChannel_map]
  exact channel_reference_raw_le_two suffixChannel r X

/-- One measured input branch pays a factor two for raw suffix transport. -/
private theorem branch_reference_bound (o : Fin 2) (r : ℕ)
    (X : Matrix (Fin 2048 × Fin r) (Fin 2048 × Fin r) ℂ) :
    Matrix.traceNorm (tensorLeft (programMap eraseEnvironment) (prefixDifference o r X)) ≤
      (1 / 64 : ℝ) * Matrix.traceNorm X := by
  have hp := prefix_reference_error (decide (o ≠ 0)) r (projectedInput o r X)
  change Matrix.traceNorm (prefixDifference o r X) / 2 ≤
    (1 / 256 : ℝ) * Matrix.traceNorm (projectedInput o r X) at hp
  have hs := suffix_reference_bound r (prefixDifference o r X)
  have ht := projectedInput_traceNorm o r X
  calc
    _ ≤ 2 * Matrix.traceNorm (prefixDifference o r X) := hs
    _ ≤ (1 / 64 : ℝ) * Matrix.traceNorm (projectedInput o r X) := by linarith
    _ ≤ (1 / 64 : ℝ) * Matrix.traceNorm X :=
      mul_le_mul_of_nonneg_left ht (by norm_num)

/-- Full physical-register error for every raw complex input and finite reference. -/
theorem actual_ideal_reference_error (r : ℕ)
    (X : Matrix (Fin 2048 × Fin r) (Fin 2048 × Fin r) ℂ) :
    Matrix.traceNorm
      (withReference (programMap contextualProgram) r X -
       withReference (programMap idealProgram) r X) / 2 ≤
      (1 / 64 : ℝ) * Matrix.traceNorm X := by
  rw [reference_difference,Fin.sum_univ_two]
  have hsum := Matrix.traceNorm_add_le
    (tensorLeft (programMap eraseEnvironment) (prefixDifference 0 r X))
    (tensorLeft (programMap eraseEnvironment) (prefixDifference 1 r X))
  have h0 := branch_reference_bound 0 r X
  have h1 := branch_reference_bound 1 r X
  linarith

/-- Full frozen program-error endpoint, with no source-identity premise. -/
theorem program_error_endpoint :
    ∀ (r : ℕ) (X : Matrix (Fin 2048 × Fin r) (Fin 2048 × Fin r) ℂ),
      Matrix.traceNorm
        (withReference (programMap contextualProgram) r X -
         withReference (programMap idealProgram) r X) / 2 ≤
        (1 / 64 : ℝ) * Matrix.traceNorm X :=
  actual_ideal_reference_error

end QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSource
