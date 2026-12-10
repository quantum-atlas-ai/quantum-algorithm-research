import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtPhaseData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtRootUpperData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FrameMatrixData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! The original Schmidt matrix from an actual phase and upper root. The
storage representatives are unreduced; value identities hold on the total
input domain, while approximation retains the original hypotheses. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtMatrixData
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational RedundantCayley
abbrev Vec := SchmidtSpinorData.Vec

def input (z : Gaussian) (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := GaussianCodec.encode z++RedundantGridTable.encode s
def inverse (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv s
def diag (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 7) (inverse s)
def real (z : Gaussian) (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul z.1 (inverse s)
def imag (z : Gaussian) (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul z.2 (inverse s)
def parts (z : Gaussian) (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : CandidateMatrixData.Parts
 | 0=>diag s | 1=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0 | 2=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (real z s) | _=>imag z s
def matrix (z : Gaussian) (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : MatrixCodec.Matrix := FrameMatrixData.matrixOfParts (parts z s)
def output (z : Gaussian) (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := MatrixCodec.encode (matrix z s)
def valuesMatrix (z : Gaussian) (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := RedundantPellSelection.valuesMatrix (matrix z s)
def originalInput := SchmidtPhaseData.originalInput
def phase (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) := SchmidtPhaseData.originalPhase rho delta x y
def root (delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := SchmidtRootUpperData.endpoint delta
def preparedInput (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) := input (phase rho delta x y) (root delta)
def originalMatrix (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) := matrix (phase rho delta x y) (root delta)
def originalOutput (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) := output (phase rho delta x y) (root delta)
def phaseWidth (n : ℕ) := SchmidtPhaseData.originalWidth n
def rootWidth (n : ℕ) := SchmidtRootUpperData.outputWidth n
def preparedWidth (n : ℕ) := phaseWidth n+rootWidth n
def outputWidth (n : ℕ) := 80*n+180
def originalWidth (n : ℕ) := outputWidth (preparedWidth n)

theorem output_eq_parts (z : Gaussian) (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 CandidateMatrixData.encodeParts (parts z s)=output z s := by
 rw [FrameMatrixData.encodeParts_eq_entries]
 simp only [output,matrix,MatrixCodec.encode,List.append_assoc]

theorem valuesMatrix_layout (z : Gaussian) (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (i j : Fin 2) :
 valuesMatrix z s i j =
  if i=0 then (if j=0 then (7/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value s,0) else (-(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z.1/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value s),Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z.2/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value s))
  else if j=0 then (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value z.1/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value s,value z.2/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value s) else (7/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value s,0) := by
 fin_cases i <;> fin_cases j <;>
  simp [valuesMatrix,RedundantPellSelection.valuesMatrix,matrix,FrameMatrixData.matrixOfParts,parts,
   RedundantGridTable.negate,RedundantGridTable.conj,values,diag,real,imag,inverse,
   Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_neg,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_mul,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_inv,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat,div_eq_mul_inv]

theorem original_valuesMatrix (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 valuesMatrix (phase rho delta x y) (root delta)=RationalSchmidtCoordinates.data
  (VectorNormRadiusData.values x) (VectorNormRadiusData.values y) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta) := by
 funext i j
 rw [valuesMatrix_layout]
 have hz:=SchmidtPhaseData.originalPhase_values rho delta x y
 have hzr:=congrArg Prod.fst hz
 have hzi:=congrArg Prod.snd hz
 have hs:=SchmidtRootUpperData.endpoint_value delta
 change Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (phase rho delta x y).1 = (RationalSchmidtCoordinates.phaseData
  (VectorNormRadiusData.values x) (VectorNormRadiusData.values y) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta)).1 at hzr
 change Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (phase rho delta x y).2 = (RationalSchmidtCoordinates.phaseData
  (VectorNormRadiusData.values x) (VectorNormRadiusData.values y) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta)).2 at hzi
 fin_cases i <;> fin_cases j <;>
  simp [root] at ⊢
 all_goals rw [hs]
 all_goals simp [RationalSchmidtCoordinates.data,hzr,hzi]

theorem original_accuracy (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec)
 (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (hδ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta) (hδ1:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta ≤ 1)
 (hx:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
 (hy:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
 (hg:0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y)))) :
 PellRationalSelection.Approximates (valuesMatrix (phase rho delta x y) (root delta))
  (UPMMacroPreparation.schmidtGate (RationalSchmidtCoordinates.targetPhase (VectorNormRadiusData.values x) (VectorNormRadiusData.values y))) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta:ℝ) := by
 rw [original_valuesMatrix]
 exact RationalSchmidtCoordinates.data_accuracy _ _ _ _ hρ hδ hδ1 hx hy hg

theorem input_lengths (z : Gaussian) (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 (GaussianCodec.encode z).length ≤ (input z s).length ∧
 (RedundantGridTable.encode s).length ≤ (input z s).length := by
 simp only [input,List.length_append]
 omega

theorem input_bounds (z : Gaussian) (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 PairBound (input z s).length z ∧ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (input z s).length s := by
 obtain ⟨hz,hs⟩:=input_lengths z s
 exact ⟨pair_mono (GaussianCodec.encode_bound z) hz,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono (ScaledDyadicSqrtData.codec_bound s) hs⟩

theorem diag_bound (z : Gaussian) (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound ((input z s).length+4) (diag s) := by
 have hs:=(input_bounds z s).2
 have h:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat_bound (b:=3) (n:=7) (by decide)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv_bound hs)
 convert h using 1 <;> first | rfl | omega

theorem real_bound (z : Gaussian) (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (2*(input z s).length+1) (real z s) := by
 obtain ⟨hz,hs⟩:=input_bounds z s
 have h:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hz.1 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv_bound hs)
 convert h using 1 <;> first | rfl | omega

theorem imag_bound (z : Gaussian) (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (2*(input z s).length+1) (imag z s) := by
 obtain ⟨hz,hs⟩:=input_bounds z s
 have h:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hz.2 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv_bound hs)
 convert h using 1 <;> first | rfl | omega

theorem parts_bound (z : Gaussian) (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (i : Fin 4) :
 Bound (2*(input z s).length+4) (parts z s i) := by
 have hd:=diag_bound z s
 have hr:=real_bound z s
 have hi:=imag_bound z s
 have h0:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (2*(input z s).length+4) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0):=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat_bound (Nat.zero_le _)
 fin_cases i <;> simp only [parts]
 · exact Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono hd (by omega)
 · exact h0
 · exact Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg_bound hr) (by omega)
 · exact Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono hi (by omega)

theorem output_length (z : Gaussian) (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : (output z s).length ≤ outputWidth (input z s).length := by
 have hd:=RedundantGridTable.encode_length (diag_bound z s)
 have hr:=RedundantGridTable.encode_length (real_bound z s)
 have hi:=RedundantGridTable.encode_length (imag_bound z s)
 have hn:=RedundantGridTable.encode_length (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg_bound (real_bound z s))
 have hnn:=RedundantGridTable.encode_length (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg_bound (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg_bound (real_bound z s)))
 have hz:(RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)).length=6:=by decide
 have hzn:(RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0))).length=6:=by decide
 rw [←output_eq_parts]
 simp only [CandidateMatrixData.encodeParts,parts,List.length_append,hz,hzn]
 unfold outputWidth
 omega

theorem preparedInput_length (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 (preparedInput rho delta x y).length ≤ preparedWidth (originalInput rho delta x y).length := by
 have hp:(GaussianCodec.encode (phase rho delta x y)).length ≤ phaseWidth (originalInput rho delta x y).length:=
  SchmidtPhaseData.originalOutput_length rho delta x y
 have hd:(RedundantGridTable.encode delta).length ≤ (originalInput rho delta x y).length:=
  SchmidtSpinorData.delta_length rho delta x y
 have hs:=(SchmidtRootUpperData.output_length delta).trans (SchmidtRootUpperData.outputWidth_mono hd)
 change (RedundantGridTable.encode (root delta)).length ≤ rootWidth (originalInput rho delta x y).length at hs
 simp only [preparedInput,input,List.length_append,preparedWidth]
 omega

theorem outputWidth_mono {m n : ℕ} (h:m ≤ n) : outputWidth m ≤ outputWidth n := by unfold outputWidth;omega
theorem preparedWidth_mono {m n : ℕ} (h:m ≤ n) : preparedWidth m ≤ preparedWidth n := by
 have hp:=SchmidtPhaseData.originalWidth_mono h
 have hs:=SchmidtRootUpperData.outputWidth_mono h
 unfold preparedWidth phaseWidth rootWidth
 omega
theorem originalWidth_mono {m n : ℕ} (h:m ≤ n) : originalWidth m ≤ originalWidth n :=
 outputWidth_mono (preparedWidth_mono h)

theorem originalOutput_length (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 (originalOutput rho delta x y).length ≤ originalWidth (originalInput rho delta x y).length :=
 (output_length (phase rho delta x y) (root delta)).trans (outputWidth_mono (preparedInput_length rho delta x y))
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtMatrixData
