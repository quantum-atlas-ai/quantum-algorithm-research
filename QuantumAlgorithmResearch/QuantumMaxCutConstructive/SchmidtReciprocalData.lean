import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtMatrixData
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

/-! Total reciprocal-accuracy specialization of the original Schmidt data.
The representations are the actual unreduced fractions and matrix fields.
This data layer alone does not assert a machine or graph-level producer. -/
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtReciprocalData
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
abbrev Vec := VectorNormRadiusData.Vec

def input (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :=
 natBits N++(RedundantGridTable.encode rho++(VectorNormRadiusData.encode x++VectorNormRadiusData.encode y))
def index (N : ℕ) := PaidReciprocalPellIndex.index N
def precision (N : ℕ) := PellCoordinatePrecisionData.delta (index N)
def matrixInput (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) := SchmidtMatrixData.originalInput rho (precision N) x y
def matrixWord (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) := SchmidtMatrixData.originalOutput rho (precision N) x y
def matrix (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) := SchmidtMatrixData.originalMatrix rho (precision N) x y
def selectorInput (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) := matrixWord N rho x y++natBits (index N)
def codes (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) := RedundantPellSelection.codes (index N) (matrix N rho x y)
def indexBound (N : ℕ) := 32*N
def indexWidth (N : ℕ) := 64*N+1
def dataInputWidth (n N : ℕ) := n+PellCoordinatePrecisionData.width (indexBound N)
def matrixWidth (n N : ℕ) := SchmidtMatrixData.originalWidth (dataInputWidth n N)
def selectorWidth (n N : ℕ) := matrixWidth n N+indexWidth N
abbrev qCap := PellReciprocalR05Word.qCap

theorem index_le (N : ℕ) : index N ≤ indexBound N := PaidReciprocalPellIndex.index_le N
theorem index_length (N : ℕ) : (natBits (index N)).length ≤ indexWidth N := PaidReciprocalPellIndex.output_length N
theorem denominator_bound (N : ℕ) : PellGateParameters.denominator (index N) ≤ qCap N :=
 PellReciprocalR05Word.denominator_bound N

theorem precision_value (N : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (precision N)=RationalFrameCoordinates.coordinatePrecision (1/(N:ℚ)) := by
 rw [RationalFrameCoordinates.coordinatePrecision,PaidReciprocalPellIndex.precisionIndex_eq]
 exact PellCoordinatePrecisionData.delta_value _

theorem selectorInput_eq (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 selectorInput N rho x y=MatrixCodec.encode (matrix N rho x y)++natBits (index N) := by
 rfl

theorem valuesMatrix_eq_data (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 RedundantPellSelection.valuesMatrix (matrix N rho x y)=RationalSchmidtCoordinates.data
  (VectorNormRadiusData.values x) (VectorNormRadiusData.values y) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
  (RationalFrameCoordinates.coordinatePrecision (1/(N:ℚ))) := by
 have h:=SchmidtMatrixData.original_valuesMatrix rho (precision N) x y
 rw [precision_value] at h
 exact h

theorem codes_eq_schmidt (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : codes N rho x y=
 RationalSchmidtCoordinates.codes (1/(N:ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (VectorNormRadiusData.values x) (VectorNormRadiusData.values y) := by
 rw [codes,RedundantPellSelection.codes_eq,valuesMatrix_eq_data]
 rw [RationalSchmidtCoordinates.codes,PaidReciprocalPellIndex.precisionIndex_eq]
 rfl

noncomputable def phase (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :=
 RationalSchmidtCoordinates.phase (1/(N:ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (VectorNormRadiusData.values x) (VectorNormRadiusData.values y)

theorem compile_schmidt (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) (hN:0<N) (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
 (hx:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
 (hy:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
 (hg:0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y)))) :
 ‖phase N rho x y‖=1 ∧
 ‖LocalMacroCompiler.oneWordMatrix (codes N rho x y)-phase N rho x y •
  UPMMacroPreparation.schmidtGate (RationalSchmidtCoordinates.targetPhase
   (VectorNormRadiusData.values x) (VectorNormRadiusData.values y))‖<1/(N:ℝ) ∧
 (codes N rho x y).length<288*N := by
 have h:=RationalSchmidtCoordinates.compile_schmidt (VectorNormRadiusData.values x) (VectorNormRadiusData.values y)
  (1/(N:ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (ReciprocalFrameData.reciprocal_pos N hN) (ReciprocalFrameData.reciprocal_le_one N hN) hρ hx hy hg
 rw [← codes_eq_schmidt] at h
 refine ⟨h.1,?_,?_⟩
 · simpa only [phase,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using h.2.1
 · have hh : ((codes N rho x y).length:ℚ)<288*(N:ℚ) := by
    simpa only [div_div_eq_mul_div,div_one] using h.2.2
   exact_mod_cast hh

theorem compile_wire_density {d : ℕ} (w : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec)
 (hN:0<N) (hρ:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
 (hx:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
 (hy:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
 (hg:0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))))
 (ψ : QState (Fin d→Fin 2)) (hψ:Normalized ψ) :
 (outerProduct (Run 1 (FixedGateExecution.fixedCircuit (LocalMacroCompiler.onWire w (codes N rho x y))) ψ)-
  outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w
   (UPMMacroPreparation.schmidtGate (RationalSchmidtCoordinates.targetPhase
    (VectorNormRadiusData.values x) (VectorNormRadiusData.values y)))) ψ)).traceNorm<2/(N:ℝ) := by
 have h:=RationalSchmidtCoordinates.compile_wire_density w (VectorNormRadiusData.values x) (VectorNormRadiusData.values y)
  (1/(N:ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (ReciprocalFrameData.reciprocal_pos N hN) (ReciprocalFrameData.reciprocal_le_one N hN) hρ hx hy hg ψ hψ
 rw [← codes_eq_schmidt] at h
 simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast,mul_one_div] using h

theorem input_components (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 (natBits N).length ≤ (input N rho x y).length ∧
 (RedundantGridTable.encode rho).length ≤ (input N rho x y).length ∧
 (VectorNormRadiusData.encode x).length ≤ (input N rho x y).length ∧
 (VectorNormRadiusData.encode y).length ≤ (input N rho x y).length := by
 simp only [input,List.length_append]
 omega

theorem rho_vectors_length (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 (RedundantGridTable.encode rho++(VectorNormRadiusData.encode x++VectorNormRadiusData.encode y)).length ≤
  (input N rho x y).length := by
 simp only [input,List.length_append]
 omega

theorem precision_length (N : ℕ) : (RedundantGridTable.encode (precision N)).length ≤
 PellCoordinatePrecisionData.width (indexBound N) :=
 (PellCoordinatePrecisionData.delta_length _).trans (PellCoordinatePrecisionData.width_mono (index_le N))

theorem matrixInput_length (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 (matrixInput N rho x y).length ≤ dataInputWidth (input N rho x y).length N := by
 have hp:=precision_length N
 have hi:=rho_vectors_length N rho x y
 change (SchmidtSpinorData.input rho (precision N) x y).length ≤ _
 rw [SchmidtSpinorData.input_eq]
 simp only [GaussianCodec.encode,List.length_append] at hi ⊢
 unfold dataInputWidth
 omega

theorem matrixWord_length (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 (matrixWord N rho x y).length ≤ matrixWidth (input N rho x y).length N :=
 (SchmidtMatrixData.originalOutput_length rho (precision N) x y).trans
  (SchmidtMatrixData.originalWidth_mono (matrixInput_length N rho x y))

theorem selectorInput_length (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
 (selectorInput N rho x y).length ≤ selectorWidth (input N rho x y).length N := by
 have hm:=matrixWord_length N rho x y
 have hi:=index_length N
 simp only [selectorInput,List.length_append,selectorWidth]
 omega

theorem indexBound_mono {N M : ℕ} (h:N ≤ M) : indexBound N ≤ indexBound M := by unfold indexBound; omega
theorem indexWidth_mono {N M : ℕ} (h:N ≤ M) : indexWidth N ≤ indexWidth M := by unfold indexWidth; omega
theorem dataInputWidth_mono {n m N M : ℕ} (hn:n ≤ m) (hN:N ≤ M) : dataInputWidth n N ≤ dataInputWidth m M :=
 Nat.add_le_add hn (PellCoordinatePrecisionData.width_mono (indexBound_mono hN))
theorem matrixWidth_mono {n m N M : ℕ} (hn:n ≤ m) (hN:N ≤ M) : matrixWidth n N ≤ matrixWidth m M :=
 SchmidtMatrixData.originalWidth_mono (dataInputWidth_mono hn hN)
theorem selectorWidth_mono {n m N M : ℕ} (hn:n ≤ m) (hN:N ≤ M) : selectorWidth n N ≤ selectorWidth m M :=
 Nat.add_le_add (matrixWidth_mono hn hN) (indexWidth_mono hN)
theorem qCap_mono {N M : ℕ} (h:N ≤ M) : qCap N ≤ qCap M := by unfold qCap PellReciprocalR05Word.qCap; omega
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtReciprocalData
