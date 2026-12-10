import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ReciprocalSchmidtResources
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
open scoped Matrix.Norms.L2Operator
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.ReciprocalSchmidtResourcesRegression

-- The paid preparation emits the exact original matrix and the same index,
-- both computed from the encoded inputs.
example :
 ∃ (states : ℕ) (P : ReciprocalSchmidtResources.PreparationConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : SchmidtReciprocalData.Vec),
 Runs M (SchmidtReciprocalData.input N rho x y)
  (MatrixCodec.encode (SchmidtReciprocalData.matrix N rho x y)++natBits (PaidReciprocalPellIndex.index N))
  (coef*ReciprocalSchmidtResources.preparationSize P (SchmidtReciprocalData.input N rho x y).length N)
  (coef*ReciprocalSchmidtResources.preparationSize P (SchmidtReciprocalData.input N rho x y).length N) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=ReciprocalSchmidtResources.raw_prepare
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro N rho x y
 simpa only [SchmidtReciprocalData.selectorInput_eq,SchmidtReciprocalData.index] using hM N rho x y

-- This is the original code target, including the total N=0 case.
example :
 ∃ (states : ℕ) (P : ReciprocalSchmidtResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : SchmidtReciprocalData.Vec),
 Runs M (natBits N++(RedundantGridTable.encode rho++
   (VectorNormRadiusData.encode x++VectorNormRadiusData.encode y)))
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire (0:Fin 1)
   (RationalSchmidtCoordinates.codes (1/(N:ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
    (VectorNormRadiusData.values x) (VectorNormRadiusData.values y))))
  (coef*ReciprocalSchmidtResources.sizeBudget P (SchmidtReciprocalData.input N rho x y).length N)
  (coef*ReciprocalSchmidtResources.sizeBudget P (SchmidtReciprocalData.input N rho x y).length N) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=ReciprocalSchmidtResources.raw_word
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro N rho x y
 simpa only [SchmidtReciprocalData.input,ReciprocalSchmidtResources.word,SchmidtReciprocalData.codes_eq_schmidt] using hM N rho x y

-- The machine and its paid bounds precede all ambient dimensions and wires.
example :
 ∃ (states : ℕ) (P : ReciprocalSchmidtResources.WireConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (w : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : SchmidtReciprocalData.Vec),
 Runs M (natBits w.val++natBits N++(RedundantGridTable.encode rho++
   (VectorNormRadiusData.encode x++VectorNormRadiusData.encode y)))
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire w
   (RationalSchmidtCoordinates.codes (1/(N:ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
    (VectorNormRadiusData.values x) (VectorNormRadiusData.values y))))
  (coef*ReciprocalSchmidtResources.wireBudget P (ReciprocalSchmidtResources.wireInput w.val N rho x y).length N)
  (coef*ReciprocalSchmidtResources.wireBudget P (ReciprocalSchmidtResources.wireInput w.val N rho x y).length N) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=ReciprocalSchmidtResources.raw_wire_word
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro d w N rho x y
 simpa only [ReciprocalSchmidtResources.wireInput,SchmidtReciprocalData.input,
  ReciprocalSchmidtResources.word,SchmidtReciprocalData.codes_eq_schmidt,List.append_assoc] using hM d w N rho x y

-- The quality statements hold for the same emitted word and retain both
-- direction lower bounds and the original nonnegative gain hypothesis.
example :
 ∃ (states : ℕ) (P : ReciprocalSchmidtResources.WireConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (w : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : SchmidtReciprocalData.Vec),
 Runs M (ReciprocalSchmidtResources.wireInput w.val N rho x y)
  (ReciprocalSchmidtResources.word w N rho x y)
  (coef*ReciprocalSchmidtResources.wireBudget P (ReciprocalSchmidtResources.wireInput w.val N rho x y).length N)
  (coef*ReciprocalSchmidtResources.wireBudget P (ReciprocalSchmidtResources.wireInput w.val N rho x y).length N) ∧
 FiniteAlgorithmContract.decodeWord d (ReciprocalSchmidtResources.word w N rho x y)=
  some (LocalMacroCompiler.onWire w (SchmidtReciprocalData.codes N rho x y)) ∧
 (0<N→0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho→
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x)→
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y)→
  0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
   (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
   (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y)))→
  ‖SchmidtReciprocalData.phase N rho x y‖=1 ∧
  ‖LocalMacroCompiler.oneWordMatrix (SchmidtReciprocalData.codes N rho x y)-
   SchmidtReciprocalData.phase N rho x y • UPMMacroPreparation.schmidtGate
    (RationalSchmidtCoordinates.targetPhase (VectorNormRadiusData.values x) (VectorNormRadiusData.values y))‖<1/(N:ℝ) ∧
  (SchmidtReciprocalData.codes N rho x y).length<288*N ∧
  ∀ (ψ : QState (Fin d→Fin 2)),Normalized ψ→
   (outerProduct (Run 1 (FixedGateExecution.fixedCircuit
     (LocalMacroCompiler.onWire w (SchmidtReciprocalData.codes N rho x y))) ψ)-
    outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w
     (UPMMacroPreparation.schmidtGate (RationalSchmidtCoordinates.targetPhase
      (VectorNormRadiusData.values x) (VectorNormRadiusData.values y)))) ψ)).traceNorm<2/(N:ℝ)) :=
 ReciprocalSchmidtResources.raw_wire_certified

example (P : ReciprocalSchmidtResources.PreparationConstants) {n m N M : ℕ} (hn:n ≤ m) (hN:N ≤ M) :
 ReciprocalSchmidtResources.preparationSize P n N ≤ ReciprocalSchmidtResources.preparationSize P m M :=
 ReciprocalSchmidtResources.preparationSize_mono P hn hN
example (P : ReciprocalSchmidtResources.WireConstants) {n m N M : ℕ} (hn:n ≤ m) (hN:N ≤ M) :
 ReciprocalSchmidtResources.wireBudget P n N ≤ ReciprocalSchmidtResources.wireBudget P m M :=
 ReciprocalSchmidtResources.wireBudget_mono P hn hN
end QuantumAlgorithmResearchTests.ReciprocalSchmidtResourcesRegression
