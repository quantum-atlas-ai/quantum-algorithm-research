import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellReciprocalR05WireCertificate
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
open scoped Matrix.Norms.L2Operator
open Turing

open QuantumAlgorithmResearch.QuantumMaxCutConstructive FixedGateExecution LocalMacroCompiler
namespace QuantumAlgorithmResearchTests.PellReciprocalR05WireCertificateRegression

example (N : ℕ) : PellGateParameters.precisionIndex (1/(N:ℚ))=PaidReciprocalPellIndex.index N :=
 PaidReciprocalPellIndex.precisionIndex_eq N
example : PellGateParameters.precisionIndex (1/(0:ℚ))=PaidReciprocalPellIndex.index 0 :=
 PaidReciprocalPellIndex.precisionIndex_eq 0

example (N : ℕ) (hN : 0<N)
 (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : U.det=1)
 (A : MatrixCodec.Matrix)
 (hA : PellRationalSelection.Approximates (RedundantPellSelection.valuesMatrix A) U
  (PellRationalSelection.scoreTolerance (PaidReciprocalPellIndex.index N))) :
 let k:=PaidReciprocalPellIndex.index N
 ‖PellSelectedR05Certificate.phase k A‖=1 ∧
 ‖oneWordMatrix (RedundantPellSelection.codes k A)-PellSelectedR05Certificate.phase k A • U‖<1/(N:ℝ) ∧
 (RedundantPellSelection.codes k A).length<288*N :=
 PellReciprocalR05WireCertificate.precision_certificate N hN U hU hdet A hA

example {d : ℕ} (w : Fin d) (N : ℕ) (hN : 0<N)
 (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : U.det=1)
 (A : MatrixCodec.Matrix)
 (hA : PellRationalSelection.Approximates (RedundantPellSelection.valuesMatrix A) U
  (PellRationalSelection.scoreTolerance (PaidReciprocalPellIndex.index N)))
 (ψ : QState (Fin d → Fin 2)) (hψ : Normalized ψ) :
 (outerProduct (Run 1 (fixedCircuit (onWire w (RedundantPellSelection.codes (PaidReciprocalPellIndex.index N) A))) ψ)-
  outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w U) ψ)).traceNorm<2/(N:ℝ) :=
 PellReciprocalR05WireCertificate.density_certificate w N hN U hU hdet A hA ψ hψ

example :
 ∃ (states : ℕ) (P : PellReciprocalR05WireWord.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (w : Fin d) (N : ℕ),0<N →
 ∀ (U : Matrix (Fin 2) (Fin 2) ℂ),U ∈ Matrix.unitaryGroup (Fin 2) ℂ → U.det=1 →
 ∀ (A : MatrixCodec.Matrix),
 PellRationalSelection.Approximates (RedundantPellSelection.valuesMatrix A) U
  (PellRationalSelection.scoreTolerance (PaidReciprocalPellIndex.index N)) →
 ∀ (ψ : QState (Fin d → Fin 2)),Normalized ψ →
 let k:=PaidReciprocalPellIndex.index N
 let word:=onWire w (RedundantPellSelection.codes k A)
 Runs M (natBits w.val++(MatrixCodec.encode A++natBits N)) (FiniteAlgorithmContract.wordBits word)
  (coef*PellReciprocalR05WireWord.budget P (natBits w.val++(MatrixCodec.encode A++natBits N)).length N)
  (coef*PellReciprocalR05WireWord.budget P (natBits w.val++(MatrixCodec.encode A++natBits N)).length N) ∧
 FiniteAlgorithmContract.decodeWord d (FiniteAlgorithmContract.wordBits word)=some word ∧
 (‖PellSelectedR05Certificate.phase k A‖=1 ∧
  ‖oneWordMatrix (RedundantPellSelection.codes k A)-PellSelectedR05Certificate.phase k A • U‖<1/(N:ℝ) ∧
  word.length<288*N) ∧
 (outerProduct (Run 1 (fixedCircuit word) ψ)-
  outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w U) ψ)).traceNorm<2/(N:ℝ) :=
 PellReciprocalR05WireCertificate.raw_certified_word

-- Zero accuracy denominator has a real total producer, with no quality claim.
example :
 ∃ (states : ℕ) (P : PellReciprocalR05WireWord.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (w : Fin d) (A : MatrixCodec.Matrix),
 Runs M (natBits w.val++(MatrixCodec.encode A++natBits 0))
  (FiniteAlgorithmContract.wordBits (onWire w (RedundantPellSelection.codes (PaidReciprocalPellIndex.index 0) A)))
  (coef*PellReciprocalR05WireWord.budget P (natBits w.val++(MatrixCodec.encode A++natBits 0)).length 0)
  (coef*PellReciprocalR05WireWord.budget P (natBits w.val++(MatrixCodec.encode A++natBits 0)).length 0) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=PellReciprocalR05WireWord.raw_word
 exact ⟨states,P,coef,M,hcoef,fun d w A=>hM d w A 0⟩

end QuantumAlgorithmResearchTests.PellReciprocalR05WireCertificateRegression
