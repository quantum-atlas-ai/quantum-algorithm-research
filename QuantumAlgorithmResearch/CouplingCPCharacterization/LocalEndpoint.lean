import QuantumAlgorithmResearch.CouplingCPCharacterization.LocalTarget
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Actual finite-word endpoint for the fixed-angle local update -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 2000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open LocalRecipe
open Matrix
open scoped BigOperators Classical

/-- The actual word, its complete bill and all positive-isometry columns
with the very same physical phase, at arbitrary injective wire positions. -/
theorem local_word_endpoint {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire) :
    finiteWordLegal N (LocalRecipe.word wire) = true ∧
      QueryCount (finiteCodeCircuit N (LocalRecipe.word wire)) = 0 ∧
      GateCount (finiteCodeCircuit N (LocalRecipe.word wire)) = 1415 ∧
      commonPhase * star commonPhase = 1 ∧
      ∀ (outside : Reg N) (a : Fin 4),
        Run 1 (finiteCodeCircuit N (LocalRecipe.word wire))
            (Qatlib.Foundations.PureStateMath.Ket (embed wire outside (input a))) =
          commonPhase • target wire outside a := by
  have hcounts := finiteCodeCircuit_counts N (LocalRecipe.word wire)
  refine ⟨word_legal wire hinj, hcounts.1, ?_, commonPhase_amplitudes.1,
    columns_common_phase wire hinj⟩
  rw [hcounts.2, word_length]

/-- Same complete unitary on both sides of every raw clean-context unit.
The common phase cancels across different free/blocked and spectator data. -/
theorem local_word_matrixUnit {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire)
    (outside outside' : Reg N) (a b : Fin 4) :
    let e := bitVecEquiv N
    let U := relabelGate e (finiteCodeWordMatrix N (LocalRecipe.word wire))
    U * Matrix.single (e (embed wire outside (input a)))
        (e (embed wire outside' (input b))) 1 * U.conjTranspose =
      labelPair (target wire outside a) (target wire outside' b) := by
  dsimp only
  rw [← labelPair_ket, labelPair_conjugate]
  simpa only [finite_phase_word_run] using local_raw_pair wire hinj outside outside' a b

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
