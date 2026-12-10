import QuantumAlgorithmResearch.CouplingCPCharacterization.LocalEndpoint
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

/-! Full-type consumers of the actual paid local fixed-angle word. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace Tests.CouplingCPLocalWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open LocalRecipe

example {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire) :
    finiteWordLegal N (LocalRecipe.word wire) = true ∧
      QueryCount (finiteCodeCircuit N (LocalRecipe.word wire)) = 0 ∧
      GateCount (finiteCodeCircuit N (LocalRecipe.word wire)) = 1415 ∧
      commonPhase * star commonPhase = 1 ∧
      ∀ (outside : Reg N) (a : Fin 4),
        Run 1 (finiteCodeCircuit N (LocalRecipe.word wire))
            (Qatlib.Foundations.PureStateMath.Ket (embed wire outside (input a))) =
          commonPhase • target wire outside a :=
  local_word_endpoint wire hinj

-- Spectator ket/bra and coherent free/blocked inputs may all differ.
example {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire)
    (outside outside' : Reg N) (a b : Fin 4) :
    let e := bitVecEquiv N
    let U := relabelGate e (finiteCodeWordMatrix N (LocalRecipe.word wire))
    U * Matrix.single (e (embed wire outside (input a)))
        (e (embed wire outside' (input b))) 1 * U.conjTranspose =
      labelPair (target wire outside a) (target wire outside' b) :=
  local_word_matrixUnit wire hinj outside outside' a b

-- The independently prescribed masses and all local columns use one phase.
example : occupiedMass / vacantMass = 3 - 2 * Real.sqrt 2 := fixed_angle_mass_ratio
example : cv sineCoeff = commonPhase * (Real.sqrt occupiedMass : ℂ) ∧
    cv cosineCoeff = commonPhase * (Real.sqrt vacantMass : ℂ) := commonPhase_amplitudes.2

-- Four legal clean contexts: three free symbols, one blocked vacancy.
example : input 0 5 = true ∧ input 1 5 = true ∧ input 2 5 = true ∧ input 3 5 = false := by decide +kernel
example (a : Fin 4) (i : Fin 3) : input a ⟨6 + i.val, by omega⟩ = false := by
  fin_cases i <;> rfl

#print axioms local_word_endpoint
#print axioms local_word_matrixUnit
#print axioms commonPhase_amplitudes
#print axioms fixed_angle_mass_ratio

end Tests.CouplingCPLocalWord
