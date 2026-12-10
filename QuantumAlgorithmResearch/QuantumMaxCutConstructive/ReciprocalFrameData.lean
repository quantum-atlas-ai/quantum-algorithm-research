import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellCoordinatePrecisionData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.OriginalFrameData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellReciprocalR05Word
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Exact reciprocal-accuracy specialization of the original rational frame.
All matrix codecs retain the stored fields of the executed rational operations.
These identities and bounds do not implement a producer from arbitrary accuracy
or from a graph. -/
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ReciprocalFrameData
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
abbrev Vec := VectorNormRadiusData.Vec

def input (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) := natBits N++(RedundantGridTable.encode rho++VectorNormRadiusData.encode x)
def index (N : ℕ) := PaidReciprocalPellIndex.index N
def precision (N : ℕ) := PellCoordinatePrecisionData.delta (index N)
def frameInput (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) := OriginalFrameData.input rho (precision N) x
def matrixWord (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) := OriginalFrameData.output rho (precision N) x
def matrix (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) := OriginalFrameData.matrix rho (precision N) x
def selectorInput (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) := matrixWord N rho x++natBits (index N)
def codes (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) := RedundantPellSelection.codes (index N) (matrix N rho x)
def indexBound (N : ℕ) := 32*N
def indexWidth (N : ℕ) := 64*N+1
def dataInputWidth (n N : ℕ) := n+PellCoordinatePrecisionData.width (indexBound N)
def matrixWidth (n N : ℕ) := OriginalFrameData.outputWidth (dataInputWidth n N)
def selectorWidth (n N : ℕ) := matrixWidth n N+indexWidth N
abbrev qCap := PellReciprocalR05Word.qCap

theorem index_le (N : ℕ) : index N ≤ indexBound N := PaidReciprocalPellIndex.index_le N
theorem index_length (N : ℕ) : (natBits (index N)).length ≤ indexWidth N := PaidReciprocalPellIndex.output_length N
theorem denominator_bound (N : ℕ) : PellGateParameters.denominator (index N) ≤ qCap N :=
 PellReciprocalR05Word.denominator_bound N

theorem precision_value (N : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (precision N)=RationalFrameCoordinates.coordinatePrecision (1/(N:ℚ)) := by
 rw [RationalFrameCoordinates.coordinatePrecision,PaidReciprocalPellIndex.precisionIndex_eq]
 exact PellCoordinatePrecisionData.delta_value _

theorem selectorInput_eq (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) :
 selectorInput N rho x=MatrixCodec.encode (matrix N rho x)++natBits (index N) := by
 rw [selectorInput,matrixWord,OriginalFrameData.output_eq_encode]
 rfl

theorem valuesMatrix_eq_data (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) :
 RedundantPellSelection.valuesMatrix (matrix N rho x)=RationalFrameCoordinates.data (VectorNormRadiusData.values x)
  (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (RationalFrameCoordinates.coordinatePrecision (1/(N:ℚ))) := by
 have h:=OriginalFrameData.valuesMatrix_eq_data rho (precision N) x
 rw [precision_value] at h
 exact h

theorem codes_eq_frame (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) : codes N rho x=
 RationalFrameCoordinates.codes (1/(N:ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (VectorNormRadiusData.values x) := by
 rw [codes,RedundantPellSelection.codes_eq,valuesMatrix_eq_data]
 rw [RationalFrameCoordinates.codes,PaidReciprocalPellIndex.precisionIndex_eq]
 rfl

theorem reciprocal_pos (N : ℕ) (hN:0<N) : (0:ℚ)<1/(N:ℚ) := by positivity
theorem reciprocal_le_one (N : ℕ) (hN:0<N) : (1/(N:ℚ)) ≤ 1 := by
 have hp : (0:ℚ)<N := by exact_mod_cast hN
 have h1 : (1:ℚ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
 exact (div_le_iff₀ hp).2 (by simpa using h1)

noncomputable def phase (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) :=
 RationalFrameCoordinates.phase (1/(N:ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (VectorNormRadiusData.values x)

theorem compile_frame (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) (hN:0<N) (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
 (hlo:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x)) :
 ‖phase N rho x‖=1 ∧
 ‖LocalMacroCompiler.oneWordMatrix (codes N rho x)-phase N rho x •
  spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))‖<1/(N:ℝ) ∧
 (codes N rho x).length<288*N := by
 have h:=RationalFrameCoordinates.compile_frame (VectorNormRadiusData.values x) (1/(N:ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
  (reciprocal_pos N hN) (reciprocal_le_one N hN) hρ hlo
 rw [← codes_eq_frame] at h
 refine ⟨h.1,?_,?_⟩
 · simpa only [phase,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using h.2.1
 · have hh : ((codes N rho x).length:ℚ)<288*(N:ℚ) := by
    simpa only [div_div_eq_mul_div,div_one] using h.2.2
   exact_mod_cast hh

theorem compile_wire_density {d : ℕ} (w : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec)
 (hN:0<N) (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
 (hlo:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
 (ψ : QState (Fin d→Fin 2)) (hψ:Normalized ψ) :
 (outerProduct (Run 1 (FixedGateExecution.fixedCircuit (LocalMacroCompiler.onWire w (codes N rho x))) ψ)-
  outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w
   (spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x)))) ψ)).traceNorm<2/(N:ℝ) := by
 have h:=RationalFrameCoordinates.compile_wire_density w (VectorNormRadiusData.values x) (1/(N:ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
  (reciprocal_pos N hN) (reciprocal_le_one N hN) hρ hlo ψ hψ
 rw [← codes_eq_frame] at h
 simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast,mul_one_div] using h

theorem input_components (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) :
 (natBits N).length ≤ (input N rho x).length ∧
 (RedundantGridTable.encode rho).length ≤ (input N rho x).length ∧
 (VectorNormRadiusData.encode x).length ≤ (input N rho x).length := by
 simp only [input,List.length_append]
 omega

theorem rho_vector_length (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) :
 (RedundantGridTable.encode rho++VectorNormRadiusData.encode x).length ≤ (input N rho x).length := by
 simp only [input,List.length_append]
 omega

theorem precision_length (N : ℕ) : (RedundantGridTable.encode (precision N)).length ≤
 PellCoordinatePrecisionData.width (indexBound N) :=
 (PellCoordinatePrecisionData.delta_length _).trans (PellCoordinatePrecisionData.width_mono (index_le N))

theorem frameInput_length (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) :
 (frameInput N rho x).length ≤ dataInputWidth (input N rho x).length N := by
 have hp:=precision_length N
 have hi:=rho_vector_length N rho x
 simp only [frameInput,OriginalFrameData.input,GaussianCodec.encode,List.length_append] at hi ⊢
 unfold dataInputWidth
 omega

theorem matrixWord_length (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) :
 (matrixWord N rho x).length ≤ matrixWidth (input N rho x).length N :=
 (OriginalFrameData.output_length rho (precision N) x).trans (OriginalFrameData.outputWidth_mono (frameInput_length N rho x))

theorem selectorInput_length (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) :
 (selectorInput N rho x).length ≤ selectorWidth (input N rho x).length N := by
 have hm:=matrixWord_length N rho x
 have hi:=index_length N
 simp only [selectorInput,List.length_append,selectorWidth]
 omega

theorem indexBound_mono {N M : ℕ} (h:N ≤ M) : indexBound N ≤ indexBound M := by unfold indexBound; omega
theorem indexWidth_mono {N M : ℕ} (h:N ≤ M) : indexWidth N ≤ indexWidth M := by unfold indexWidth; omega
theorem dataInputWidth_mono {n m N M : ℕ} (hn:n ≤ m) (hN:N ≤ M) : dataInputWidth n N ≤ dataInputWidth m M :=
 Nat.add_le_add hn (PellCoordinatePrecisionData.width_mono (indexBound_mono hN))
theorem matrixWidth_mono {n m N M : ℕ} (hn:n ≤ m) (hN:N ≤ M) : matrixWidth n N ≤ matrixWidth m M :=
 OriginalFrameData.outputWidth_mono (dataInputWidth_mono hn hN)
theorem selectorWidth_mono {n m N M : ℕ} (hn:n ≤ m) (hN:N ≤ M) : selectorWidth n N ≤ selectorWidth m M :=
 Nat.add_le_add (matrixWidth_mono hn hN) (indexWidth_mono hN)
theorem qCap_mono {N M : ℕ} (h:N ≤ M) : qCap N ≤ qCap M := by unfold qCap PellReciprocalR05Word.qCap; omega
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ReciprocalFrameData
