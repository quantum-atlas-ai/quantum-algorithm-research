import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellCoordinatePrecisionData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.PellCoordinatePrecisionDataRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational PellCoordinatePrecisionData
example (k : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (delta k)=1/(1000*(PellGateParameters.denominator k:ℚ)^2) := delta_value k
example (k : ℕ) : (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (delta k):ℝ)=PellRationalSelection.scoreTolerance k := cast_scoreTolerance k
example (ζ : ℚ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (delta (PellGateParameters.precisionIndex ζ))=RationalFrameCoordinates.coordinatePrecision ζ := delta_at_precision ζ
example (k : ℕ) : 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (delta k) := delta_pos k
example : square 0=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1 := rfl
example : scaled 0=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1000) := rfl
example : delta 0=⟨(1,0),(1000,0),by decide⟩ := by decide
example : delta 1=⟨(1,0),(4000,0),by decide⟩ := by decide
example : RedundantGridTable.encode (delta 0)=natBits 1++(natBits 0++(natBits 1000++natBits 0)) := rfl
example (k : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (4*k+11) (delta k) := delta_bound k
example (k : ℕ) : (RedundantGridTable.encode (square k)++RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1000)).length≤width k := scaled_input_length k
example (k : ℕ) : (RedundantGridTable.encode (delta k)).length≤width k := delta_length k
example {k l : ℕ} (h:k≤l) : width k≤width l := width_mono h
example : (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1000)).length=26 := literal_length
end QuantumAlgorithmResearchTests.PellCoordinatePrecisionDataRegression
