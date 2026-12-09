import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtSpinorData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.SchmidtSpinorDataRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational SchmidtSpinorData
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : carrier rho delta x y 0 0=(rho,delta) ∧
 carrier rho delta x y 0 1=(x 0,x 1) ∧ carrier rho delta x y 1 0=(x 2,y 0) ∧
 carrier rho delta x y 1 1=(y 1,y 2) := ⟨rfl,rfl,rfl,rfl⟩
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : input rho delta x y=
 GaussianCodec.encode (rho,delta)++(VectorNormRadiusData.encode x++VectorNormRadiusData.encode y) := input_eq rho delta x y
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) (i : Fin 2) :
 RedundantCayley.values (frameMatrix rho delta x i 0)=RationalSchmidtCoordinates.spinorData
  (VectorNormRadiusData.values x) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta/2048) i := spinor_value rho delta x i
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) (i : Fin 2) (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (hδ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta)
 (hlo:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x)) :
 ‖gaussianRatComplex (RedundantCayley.values (spinor rho delta x i))-
 cartesianSpinor (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x)) i‖ ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta:ℝ)/1024 :=
 spinor_error rho delta x i hρ hδ hlo
example (A : MatrixCodec.Matrix) : (columnWord A).length ≤ (MatrixCodec.encode A).length := columnWord_length A
-- Row-major serialization must take 00 and 10, rather than the first two entries.
def distinguished : MatrixCodec.Matrix := fun i j=>
 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (if i=0 then (if j=0 then 1 else 2) else if j=0 then 3 else 4),Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)
example : columnWord distinguished=GaussianCodec.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1,ofNat 0)++GaussianCodec.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 3,ofNat 0) := rfl
example : columnWord distinguished≠GaussianCodec.encode (distinguished 0 0)++GaussianCodec.encode (distinguished 0 1) := by decide
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : (output rho delta x y).length ≤ outputWidth (input rho delta x y).length := output_length rho delta x y
example {m n : ℕ} (h:m ≤ n) : frameOutputWidth m ≤ frameOutputWidth n := frameOutputWidth_mono h
example {m n : ℕ} (h:m ≤ n) : outputWidth m ≤ outputWidth n := outputWidth_mono h
def cancelled : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(7,7),(2,9),by decide⟩
def negativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(6,0),(0,2),by decide⟩
def sample : Vec | 0=>cancelled | 1=>negativeDen | _=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1
example : carrier cancelled negativeDen sample sample 0 0=(cancelled,negativeDen) := rfl
example : carrier cancelled negativeDen sample sample 1 0=(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1,cancelled) := rfl
example (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) (i : Fin 2) :
 RedundantCayley.values (spinor rho (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0) x i)=RationalSchmidtCoordinates.spinorData
 (VectorNormRadiusData.values x) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) 0 i := by simpa only [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat,Nat.cast_zero,zero_div] using spinor_value rho (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0) x i
end QuantumAlgorithmResearchTests.SchmidtSpinorDataRegression
