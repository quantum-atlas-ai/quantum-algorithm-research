import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ReciprocalFrameData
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
namespace QuantumAlgorithmResearchTests.ReciprocalFrameDataRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational ReciprocalFrameData
example (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) : selectorInput N rho x=
 MatrixCodec.encode (matrix N rho x)++natBits (PaidReciprocalPellIndex.index N) := selectorInput_eq N rho x
example (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) : codes N rho x=
 RationalFrameCoordinates.codes (1/(N:ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (VectorNormRadiusData.values x) := codes_eq_frame N rho x
example (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) : codes 0 rho x=RationalFrameCoordinates.codes 0 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (VectorNormRadiusData.values x) := by
 simpa using codes_eq_frame 0 rho x
example : index 0=0 := by decide
example : index 1=5 := by decide
example (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) (hN:0<N) (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
 (hlo:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x)) :
 ‖phase N rho x‖=1 ∧
 ‖LocalMacroCompiler.oneWordMatrix (codes N rho x)-phase N rho x •
 spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))‖<1/(N:ℝ) ∧
 (codes N rho x).length<288*N := compile_frame N rho x hN hρ hlo
example {d : ℕ} (w : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) (hN:0<N) (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
 (hlo:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
 (ψ : QState (Fin d→Fin 2)) (hψ:Normalized ψ) :
 (outerProduct (Run 1 (FixedGateExecution.fixedCircuit (LocalMacroCompiler.onWire w (codes N rho x))) ψ)-
 outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w
  (spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x)))) ψ)).traceNorm<2/(N:ℝ) :=
 compile_wire_density w N rho x hN hρ hlo ψ hψ
example (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) :
 (frameInput N rho x).length ≤ dataInputWidth (input N rho x).length N := frameInput_length N rho x
example (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) :
 (selectorInput N rho x).length ≤ selectorWidth (input N rho x).length N := selectorInput_length N rho x
example {n m N M : ℕ} (hn:n ≤ m) (hN:N ≤ M) : selectorWidth n N ≤ selectorWidth m M := selectorWidth_mono hn hN
-- Original redundant inputs are preserved; no rational reduction is inserted.
def cancelled : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(7,7),(2,9),by decide⟩
def negativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(6,0),(0,2),by decide⟩
def sample : Vec | 0=>cancelled | 1=>negativeDen | _=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1
example : input 0 negativeDen sample=natBits 0++
 ((natBits 6++(natBits 0++(natBits 0++natBits 2)))++
 ((natBits 7++(natBits 7++(natBits 2++natBits 9)))++
 ((natBits 6++(natBits 0++(natBits 0++natBits 2)))++RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)))) := rfl
end QuantumAlgorithmResearchTests.ReciprocalFrameDataRegression
