import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSelectedR05Word
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Physical correctness of the actual emitted R05 word. The precision field
is still supplied as the original k input. Specializing it mathematically to
precisionIndex ζ connects the same machine output to the existing projective
error, gate-count and executed-density guarantees. This does not construct k
from an encoded ζ, or construct the rational approximation of a graph input. -/
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSelectedR05Certificate
open FixedGateExecution LocalMacroCompiler

noncomputable def phase (k : ℕ) (A : MatrixCodec.Matrix) : ℂ :=
 PellRationalSelection.selectedPhase k (RedundantPellSelection.valuesMatrix A) (PellGridTable.certifiedTable k)

theorem precision_certificate (ζ : ℚ) (hζ:0<ζ) (hζ1:ζ ≤ 1)
 (U : Matrix (Fin 2) (Fin 2) ℂ) (hU:U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet:U.det=1)
 (A : MatrixCodec.Matrix)
 (hA:PellRationalSelection.Approximates (RedundantPellSelection.valuesMatrix A) U
  (PellRationalSelection.scoreTolerance (PellGateParameters.precisionIndex ζ))) :
 let k:=PellGateParameters.precisionIndex ζ
 ‖phase k A‖=1 ∧ ‖oneWordMatrix (RedundantPellSelection.codes k A)-phase k A • U‖<(ζ:ℝ) ∧
 ((RedundantPellSelection.codes k A).length:ℚ)<288/ζ := by
 have h:=PellGridTable.compile_precision ζ hζ hζ1 U hU hdet (RedundantPellSelection.valuesMatrix A) hA
 simpa only [phase,RedundantPellSelection.codes_eq,PellGridTable.codes] using h

theorem density_certificate (ζ : ℚ) (hζ:0<ζ) (hζ1:ζ ≤ 1)
 (U : Matrix (Fin 2) (Fin 2) ℂ) (hU:U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet:U.det=1)
 (A : MatrixCodec.Matrix)
 (hA:PellRationalSelection.Approximates (RedundantPellSelection.valuesMatrix A) U
  (PellRationalSelection.scoreTolerance (PellGateParameters.precisionIndex ζ)))
 (ψ : QState (Fin 1 → Fin 2)) (hψ:Normalized ψ) :
 let k:=PellGateParameters.precisionIndex ζ
 (outerProduct (Run 1 (fixedCircuit (onWire (0:Fin 1) (RedundantPellSelection.codes k A))) ψ)-
  outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit (0:Fin 1) U) ψ)).traceNorm<2*(ζ:ℝ) := by
 have h:=PellGridTable.compile_wire_density (0:Fin 1) ζ hζ hζ1 U hU hdet
  (RedundantPellSelection.valuesMatrix A) hA ψ hψ
 simpa only [RedundantPellSelection.codes_eq] using h

/-- The same actual emitted and decoded word has the stated physical guarantee.
All machine choices precede ζ, target, rational input and normalized state. -/
theorem raw_certified_word :
 ∃ (states : ℕ) (P : PellSelectedR05Word.Constants) (coef : ℕ)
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
 (‖phase k A‖=1 ∧ ‖oneWordMatrix (RedundantPellSelection.codes k A)-phase k A • U‖<(ζ:ℝ) ∧
  ((RedundantPellSelection.codes k A).length:ℚ)<288/ζ) ∧
 (outerProduct (Run 1 (fixedCircuit word) ψ)-
  outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit (0:Fin 1) U) ψ)).traceNorm<2*(ζ:ℝ) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=PellSelectedR05Word.raw_selected_word
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro ζ hζ hζ1 U hU hdet A hA ψ hψ
 exact ⟨hM _ A,FiniteAlgorithmContract.decodeWord_wordBits _,
  precision_certificate ζ hζ hζ1 U hU hdet A hA,
  density_certificate ζ hζ hζ1 U hU hdet A hA ψ hψ⟩
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSelectedR05Certificate
