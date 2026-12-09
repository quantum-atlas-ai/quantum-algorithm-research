import QuantumAlgorithmResearch.QuantumMaxCutConstructive.WordJoinResources
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedGateExecution
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract

namespace QuantumAlgorithmResearchTests.WordJoinResourcesRegression

-- The actual machine joins two original encoded gate lists; its result is
-- decoded by the original contract and runs the gates in their original order.
example :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))), 0<coef ∧
 ∀ (d : ℕ) (xs ys : List (LocalGate d)) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin d → Fin 2)),
 let input := framed (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits xs) ++ QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits ys
 Runs M input (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (xs++ys)) (coef*(1+input.length)^4) (coef*(1+input.length)^4) ∧
 decodeWord d (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (xs++ys))=some (xs++ys) ∧
 Run 1 (fixedCircuit (xs++ys)) ψ = Run 1 (fixedCircuit ys) (Run 1 (fixedCircuit xs) ψ) := by
 obtain ⟨states,coef,M,hcoef,hM⟩:=WordJoinResources.raw_gate_words
 refine ⟨states,coef,M,hcoef,?_⟩
 intro d xs ys ψ
 exact ⟨(hM d xs ys).1,(hM d xs ys).2,fixedCircuit_run_append xs ys ψ⟩

-- Two empty lists still carry two real list-length headers.
example :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))), 0<coef ∧
 Runs M (framed [false] ++ [false]) [false]
  (coef*(1+(framed [false] ++ [false]).length)^4)
  (coef*(1+(framed [false] ++ [false]).length)^4) := by
 obtain ⟨states,coef,M,hcoef,hM⟩:=WordJoinResources.raw_gate_words
 refine ⟨states,coef,M,hcoef,?_⟩
 simpa only [List.nil_append,WordJoinData.wordBits_nil] using
  (hM 0 ([] : List (LocalGate 0)) []).1

end QuantumAlgorithmResearchTests.WordJoinResourcesRegression
