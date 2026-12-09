import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSelectedR05Certificate
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open FixedGateExecution LocalMacroCompiler

-- The exact machine-written bytes decode to the exact word whose executed
-- output density is certified. k remains an explicitly supplied input field.
example : ∃ (states : ℕ) (P : PellSelectedR05Word.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (ζ : ℚ),0<ζ → ζ ≤ 1 →
 ∀ (U : Matrix (Fin 2) (Fin 2) ℂ),U ∈ Matrix.unitaryGroup (Fin 2) ℂ → U.det=1 →
 ∀ (A : MatrixCodec.Matrix),
 PellRationalSelection.Approximates (RedundantPellSelection.valuesMatrix A) U
  (PellRationalSelection.scoreTolerance (PellGateParameters.precisionIndex ζ)) →
 ∀ (ψ : QState (Fin 1 → Fin 2)),Normalized ψ →
 let k:=PellGateParameters.precisionIndex ζ
 let word:=onWire (0:Fin 1) (RedundantPellSelection.codes k A)
 Runs M (MatrixCodec.encode A++natBits k) (FiniteAlgorithmContract.wordBits word)
  (coef*PellSelectedR05Word.budget P (MatrixCodec.encode A++natBits k).length (PellGateParameters.denominator k))
  (coef*PellSelectedR05Word.budget P (MatrixCodec.encode A++natBits k).length (PellGateParameters.denominator k)) ∧
 FiniteAlgorithmContract.decodeWord 1 (FiniteAlgorithmContract.wordBits word)=some word ∧
 (outerProduct (Run 1 (fixedCircuit word) ψ)-
  outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit (0:Fin 1) U) ψ)).traceNorm<2*(ζ:ℝ) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=PellSelectedR05Certificate.raw_certified_word
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro ζ hζ hζ1 U hU hdet A hA ψ hψ
 obtain ⟨hrun,hdecode,_,hdensity⟩:=hM ζ hζ hζ1 U hU hdet A hA ψ hψ
 exact ⟨hrun,hdecode,hdensity⟩
