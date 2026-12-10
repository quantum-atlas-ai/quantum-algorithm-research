import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ReciprocalFrameResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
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
namespace QuantumAlgorithmResearchTests.ReciprocalFrameResourcesRegression

-- The entire matrix and its original precision index are physically produced
-- from N/rho/vector. No coordinate precision, matrix or index is an input.
example :
 ∃ (states : ℕ) (P : ReciprocalFrameResources.PreparationConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : ReciprocalFrameData.Vec),
 Runs M (ReciprocalFrameData.input N rho x)
  (MatrixCodec.encode (ReciprocalFrameData.matrix N rho x)++natBits (PaidReciprocalPellIndex.index N))
  (coef*ReciprocalFrameResources.preparationSize P (ReciprocalFrameData.input N rho x).length N)
  (coef*ReciprocalFrameResources.preparationSize P (ReciprocalFrameData.input N rho x).length N) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=ReciprocalFrameResources.raw_prepare
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro N rho x
 simpa only [ReciprocalFrameData.selectorInput_eq,ReciprocalFrameData.index] using hM N rho x

-- One fixed complete machine writes the exact original reciprocal Frame codes.
-- It includes all candidate generation, score work, selection and serialization.
example :
 ∃ (states : ℕ) (P : ReciprocalFrameResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : ReciprocalFrameData.Vec),
 Runs M (natBits N++(RedundantGridTable.encode rho++VectorNormRadiusData.encode x))
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire (0:Fin 1)
   (RationalFrameCoordinates.codes (1/(N:ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (VectorNormRadiusData.values x))))
  (coef*ReciprocalFrameResources.sizeBudget P (ReciprocalFrameData.input N rho x).length N)
  (coef*ReciprocalFrameResources.sizeBudget P (ReciprocalFrameData.input N rho x).length N) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=ReciprocalFrameResources.raw_word
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro N rho x
 simpa only [ReciprocalFrameData.input,ReciprocalFrameResources.word,ReciprocalFrameData.codes_eq_frame] using hM N rho x

-- The same raw machine precedes the ambient dimension and every legal runtime
-- wire. Its density guarantee concerns the same decoded code word and every
-- normalized, possibly entangled quantum input, quantified after that output.
example :
 ∃ (states : ℕ) (P : ReciprocalFrameResources.WireConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (w : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : ReciprocalFrameData.Vec),
 Runs M (ReciprocalFrameResources.wireInput w.val N rho x) (ReciprocalFrameResources.word w N rho x)
  (coef*ReciprocalFrameResources.wireBudget P (ReciprocalFrameResources.wireInput w.val N rho x).length N)
  (coef*ReciprocalFrameResources.wireBudget P (ReciprocalFrameResources.wireInput w.val N rho x).length N) ∧
 (0<N→0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho→Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤
   RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x)→
  ∀ (ψ : QState (Fin d→Fin 2)),Normalized ψ→
   (outerProduct (Run 1 (FixedGateExecution.fixedCircuit
     (LocalMacroCompiler.onWire w (ReciprocalFrameData.codes N rho x))) ψ)-
    outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w
     (spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x)))) ψ)).traceNorm<2/(N:ℝ)) :=
 ReciprocalFrameResources.raw_wire_certified

example (P : ReciprocalFrameResources.PreparationConstants) {n m N M : ℕ} (hn:n ≤ m) (hN:N ≤ M) :
 ReciprocalFrameResources.preparationSize P n N ≤ ReciprocalFrameResources.preparationSize P m M :=
 ReciprocalFrameResources.preparationSize_mono P hn hN
example (P : ReciprocalFrameResources.Constants) {n m N M : ℕ} (hn:n ≤ m) (hN:N ≤ M) :
 ReciprocalFrameResources.sizeBudget P n N ≤ ReciprocalFrameResources.sizeBudget P m M :=
 ReciprocalFrameResources.sizeBudget_mono P hn hN
example (P : ReciprocalFrameResources.WireConstants) {n m N M : ℕ} (hn:n ≤ m) (hN:N ≤ M) :
 ReciprocalFrameResources.wireBudget P n N ≤ ReciprocalFrameResources.wireBudget P m M :=
 ReciprocalFrameResources.wireBudget_mono P hn hN
end QuantumAlgorithmResearchTests.ReciprocalFrameResourcesRegression
