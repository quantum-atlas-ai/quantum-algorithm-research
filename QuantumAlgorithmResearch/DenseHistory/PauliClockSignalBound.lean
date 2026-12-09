import QuantumAlgorithmResearch.DenseHistory.PauliClockSignalExpectation
import Qatlib.Concepts.ShadowModels.ShadowChannel.PauliRealMoments
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.OperatorErrors.OperatorError
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.QspSimulation.Achievability

/-!
Uniform unit bound for the original-cut evolved-Y expectation of the same
finite paid preparation word used by PauliClockSignalExpectation. The data
density is its actual marginal rhoPrep; positivity and trace one are
consumed from that module, not supplied as unrelated density hypotheses.

The original cut is Hermitian, so its actual exponential is unitary, and
conjugating the real local Y gives a unitary norm-one observable. Frozen's
density/trace operator estimate then gives the absolute scalar bound without
a data or purifier dimension factor. This includes n=0, where the actual
empty local Pauli word is identity. No state-preparation existence, new
instruction word, threshold approximation or three-signal budget is added.
Validation is recorded with the source PR.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PauliClockSignalBound

open Matrix Qatlib TaylorFiniteInstructions
open scoped Classical Matrix.Norms.L2Operator

theorem evolvedY_unitary (n R : ℕ) (h J : ℕ → ℚ) (t : ℝ) :
    PauliClockSignalExpectation.evolvedY n R h J t ∈ Matrix.unitaryGroup (Reg n) ℂ := by
  have hu : hamiltonianEvolution (PauliSourceBudget.originalCut n R h J) t ∈
      Matrix.unitaryGroup (Reg n) ℂ :=
    Qatlib.Foundations.PureStateMath.hamiltonianEvolution_unitary
      (PauliFiniteInputEvolution.originalCut_hermitian n R h J) t
  exact (Matrix.unitaryGroup _ ℂ).mul_mem
    ((Matrix.unitaryGroup _ ℂ).mul_mem (adjoint_unitary hu) (PaidLocalY.localTarget_unitary n)) hu

theorem evolvedY_norm_le_one (n R : ℕ) (h J : ℕ → ℚ) (t : ℝ) :
    ‖PauliClockSignalExpectation.evolvedY n R h J t‖≤1 :=
  l2_norm_unitary_le_one (evolvedY_unitary n R h J t)

/-- All times and all actual finite legal preparation words, with the same rhoPrep. -/
theorem scalarObservable_abs_le_one {n e : ℕ} (R : ℕ) (h J : ℕ → ℚ)
    (Pprep : List (Instruction (n+e))) (hP : reflectionLegal (Pprep.map interpret)) (t : ℝ) :
    |PauliClockSignalExpectation.scalarObservable (n:=n) (e:=e) R h J Pprep t|≤1 := by
  unfold PauliClockSignalExpectation.scalarObservable
  rw [Matrix.trace_mul_comm]
  exact (Qatlib.Concepts.ShadowModels.ShadowChannel.abs_trace_density_le_norm _ _
    (PauliClockSignalExpectation.rhoPrep_positive (n:=n) (e:=e) Pprep)
    (PauliClockSignalExpectation.rhoPrep_trace (n:=n) (e:=e) Pprep hP)).trans
      (evolvedY_norm_le_one n R h J t)

/-- Direct R=1 input for each of the three actual threshold signal families. -/
theorem scalarObservable_norm_le_one {n e : ℕ} (R : ℕ) (h J : ℕ → ℚ)
    (Pprep : List (Instruction (n+e))) (hP : reflectionLegal (Pprep.map interpret)) (t : ℝ) :
    ‖PauliClockSignalExpectation.scalarObservable (n:=n) (e:=e) R h J Pprep t‖≤1 := by
  simpa only [Real.norm_eq_abs] using
    scalarObservable_abs_le_one (n:=n) (e:=e) R h J Pprep hP t

theorem evolvedY_zero_data (R : ℕ) (h J : ℕ → ℚ) (t : ℝ) :
    PauliClockSignalExpectation.evolvedY 0 R h J t=1 := by
  have hu : hamiltonianEvolution (PauliSourceBudget.originalCut 0 R h J) t ∈
      Matrix.unitaryGroup (Reg 0) ℂ :=
    Qatlib.Foundations.PureStateMath.hamiltonianEvolution_unitary
      (PauliFiniteInputEvolution.originalCut_hermitian 0 R h J) t
  change (hamiltonianEvolution (PauliSourceBudget.originalCut 0 R h J) t)ᴴ *
      PaidLocalY.localTarget 0 * hamiltonianEvolution (PauliSourceBudget.originalCut 0 R h J) t=1
  rw [PaidLocalY.localTarget_zero,Matrix.mul_one]
  exact hu.1

theorem scalarObservable_zero_data {e : ℕ} (R : ℕ) (h J : ℕ → ℚ)
    (Pprep : List (Instruction (0+e))) (hP : reflectionLegal (Pprep.map interpret)) (t : ℝ) :
    PauliClockSignalExpectation.scalarObservable (n:=0) (e:=e) R h J Pprep t=1 := by
  simp only [PauliClockSignalExpectation.scalarObservable,evolvedY_zero_data,Matrix.mul_one,
    PauliClockSignalExpectation.rhoPrep_trace (n:=0) (e:=e) Pprep hP,Complex.one_re]

end QuantumAlgorithmResearch.DenseHistory.PauliClockSignalBound
