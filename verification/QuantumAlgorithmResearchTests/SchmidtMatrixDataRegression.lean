import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtMatrixData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.SchmidtMatrixDataRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational RedundantCayley SchmidtMatrixData

-- These samples distinguish the two off-diagonal real signs and retain
-- the same positive imaginary part in both positions.
example : valuesMatrix (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 4) 0 0=(7/4,0) := by
 rw [valuesMatrix_layout]
 norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
example : valuesMatrix (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 4) 0 1=(-1/4,1/2) := by
 rw [valuesMatrix_layout]
 norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
example : valuesMatrix (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 4) 1 0=(1/4,1/2) := by
 rw [valuesMatrix_layout]
 norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
example : valuesMatrix (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 4) 1 1=(7/4,0) := by
 rw [valuesMatrix_layout]
 norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]

def negativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(3,0),(0,6),by decide⟩
def cancelled : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(7,7),(2,9),by decide⟩
example : valuesMatrix (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2) negativeDen 0 1=(2,-4) := by
 rw [valuesMatrix_layout]
 norm_num [negativeDen,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat]
example (z : Gaussian) (i j : Fin 2) : valuesMatrix z cancelled i j=(0,0) := by
 rw [valuesMatrix_layout]
 have hc:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value cancelled=0:=by norm_num [cancelled,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value]
 simp [hc]
example : cancelled ≠ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0 := by decide

-- Assembly produces the precise stored matrix word, including both actual
-- negations. No equality with a normalized rational codec is assumed.
example (z : Gaussian) (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 CandidateMatrixData.encodeParts (parts z s)=MatrixCodec.encode (matrix z s) := output_eq_parts z s
example (z : Gaussian) (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : matrix z s 1 0=(real z s,imag z s) := by
 simp [matrix,FrameMatrixData.matrixOfParts,parts,RedundantGridTable.negate,
  RedundantGridTable.conj,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.neg]
example (z : Gaussian) (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : matrix z s 1 1=(diag s,ofNat 0) := by
 simp [matrix,FrameMatrixData.matrixOfParts,parts,RedundantGridTable.conj,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.neg,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat]

-- Both phase and upper root refer to the same original delta.
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 valuesMatrix (SchmidtPhaseData.originalPhase rho delta x y) (SchmidtRootUpperData.endpoint delta)=
 RationalSchmidtCoordinates.data (VectorNormRadiusData.values x) (VectorNormRadiusData.values y)
  (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta) := original_valuesMatrix rho delta x y
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec)
 (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (hδ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta) (hδ1:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta ≤ 1)
 (hx:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
 (hy:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
 (hg:0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y)))) :
 PellRationalSelection.Approximates (valuesMatrix (phase rho delta x y) (root delta))
  (UPMMacroPreparation.schmidtGate (RationalSchmidtCoordinates.targetPhase (VectorNormRadiusData.values x)
   (VectorNormRadiusData.values y))) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta:ℝ) :=
 original_accuracy rho delta x y hρ hδ hδ1 hx hy hg

example (z : Gaussian) (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 (MatrixCodec.encode (matrix z s)).length ≤ 80*(input z s).length+180 := output_length z s
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 (preparedInput rho delta x y).length ≤
 SchmidtPhaseData.originalWidth (originalInput rho delta x y).length+
 SchmidtRootUpperData.outputWidth (originalInput rho delta x y).length := preparedInput_length rho delta x y
example {m n : ℕ} (h:m ≤ n) : originalWidth m ≤ originalWidth n := originalWidth_mono h
end QuantumAlgorithmResearchTests.SchmidtMatrixDataRegression
