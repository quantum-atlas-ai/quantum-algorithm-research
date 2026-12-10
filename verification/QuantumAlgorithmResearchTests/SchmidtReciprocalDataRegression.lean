import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtReciprocalData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.SchmidtReciprocalDataRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational SchmidtReciprocalData

example (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : selectorInput N rho x y=
 MatrixCodec.encode (matrix N rho x y)++natBits (PaidReciprocalPellIndex.index N) := selectorInput_eq N rho x y
example (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : codes N rho x y=
 RationalSchmidtCoordinates.codes (1/(N:ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (VectorNormRadiusData.values x) (VectorNormRadiusData.values y) :=
 codes_eq_schmidt N rho x y
example (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : codes 0 rho x y=
 RationalSchmidtCoordinates.codes 0 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (VectorNormRadiusData.values x) (VectorNormRadiusData.values y) := by
 simpa using codes_eq_schmidt 0 rho x y
example : index 0=0 := by decide
example : index 1=5 := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (precision 0)=(1/1000:ℚ) := by
 rw [precision,PellCoordinatePrecisionData.delta_value]
 change 1/(1000*(PellGateParameters.denominator (index 0):ℚ)^2)=(1/1000:ℚ)
 rw [show index 0=0 by decide]
 norm_num [PellGateParameters.denominator, PellGateParameters.pair]
example (N : ℕ) : PellGateParameters.denominator (index N) ≤ 96*N+1 := denominator_bound N
example (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 (matrixInput N rho x y).length ≤ dataInputWidth (input N rho x y).length N := matrixInput_length N rho x y
example (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 (selectorInput N rho x y).length ≤ selectorWidth (input N rho x y).length N := selectorInput_length N rho x y
example {n m N M : ℕ} (hn:n ≤ m) (hN:N ≤ M) : selectorWidth n N ≤ selectorWidth m M := selectorWidth_mono hn hN

example (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) (hN:0<N) (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
 (hx:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
 (hy:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
 (hg:0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y)))) :
 ‖phase N rho x y‖=1 ∧
 ‖LocalMacroCompiler.oneWordMatrix (codes N rho x y)-phase N rho x y •
  UPMMacroPreparation.schmidtGate (RationalSchmidtCoordinates.targetPhase
   (VectorNormRadiusData.values x) (VectorNormRadiusData.values y))‖<1/(N:ℝ) ∧
 (codes N rho x y).length<288*N := compile_schmidt N rho x y hN hρ hx hy hg

example {d : ℕ} (w : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) (hN:0<N) (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
 (hx:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
 (hy:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
 (hg:0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))))
 (ψ : QState (Fin d→Fin 2)) (hψ:Normalized ψ) :
 (outerProduct (Run 1 (FixedGateExecution.fixedCircuit (LocalMacroCompiler.onWire w (codes N rho x y))) ψ)-
  outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w
   (UPMMacroPreparation.schmidtGate (RationalSchmidtCoordinates.targetPhase
    (VectorNormRadiusData.values x) (VectorNormRadiusData.values y)))) ψ)).traceNorm<2/(N:ℝ) :=
 compile_wire_density w N rho x y hN hρ hx hy hg ψ hψ

-- Noncanonical and negative-denominator input fields remain byte-for-byte encoded.
def cancelled : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(7,7),(2,9),by decide⟩
def negativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(6,0),(0,2),by decide⟩
def sample : Vec | 0=>cancelled | 1=>negativeDen | _=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1
example : input 0 negativeDen sample sample=natBits 0++
 ((natBits 6++(natBits 0++(natBits 0++natBits 2)))++
  (((natBits 7++(natBits 7++(natBits 2++natBits 9)))++
    ((natBits 6++(natBits 0++(natBits 0++natBits 2)))++RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)))++
   ((natBits 7++(natBits 7++(natBits 2++natBits 9)))++
    ((natBits 6++(natBits 0++(natBits 0++natBits 2)))++RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1))))) := rfl
example : matrixInput 0 negativeDen sample sample=SchmidtSpinorData.input negativeDen (precision 0) sample sample := rfl
end QuantumAlgorithmResearchTests.SchmidtReciprocalDataRegression
