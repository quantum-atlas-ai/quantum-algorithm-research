import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidReciprocalSchmidtInput
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearchTests.PaidReciprocalSchmidtInputRegression
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

/-- The sole input contains N, rho, and both original vectors. All three
child runs consume the index and precision actually produced by the machine. -/
example {qI qD qF : ℕ} (I : TM0.Machine Symbol (Fin (qI+1)))
 (D : TM0.Machine Symbol (Fin (qD+1))) (F : TM0.Machine Symbol (Fin (qF+1)))
 (N : ℕ) (rho : Frac) (x y : SchmidtSpinorData.Vec) (tI sI tD sD tF sF : ℕ)
 (hI : Runs I (natBits N) (natBits (PaidReciprocalPellIndex.index N)) tI sI)
 (hD : Runs D (natBits (PaidReciprocalPellIndex.index N))
  (RedundantGridTable.encode (PellCoordinatePrecisionData.delta (PaidReciprocalPellIndex.index N))) tD sD)
 (hF : Runs F (SchmidtMatrixData.originalInput rho
   (PellCoordinatePrecisionData.delta (PaidReciprocalPellIndex.index N)) x y)
  (SchmidtMatrixData.originalOutput rho
   (PellCoordinatePrecisionData.delta (PaidReciprocalPellIndex.index N)) x y) tF sF) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidReciprocalSchmidtInput.program I D F)
  (TM2.init PaidReciprocalSchmidtInput.rawSlot
   (natBits N++(RedundantGridTable.encode rho++
    (VectorNormRadiusData.encode x++VectorNormRadiusData.encode y))).reverse)
  ⟨none,default,PaidReciprocalSchmidtInput.finalState N rho x y⟩
  (PaidReciprocalSchmidtInput.budget N rho x y tI tD tF) :=
 PaidReciprocalSchmidtInput.source_exec I D F N rho x y tI sI tD sD tF sF hI hD hF

example (N : ℕ) (rho : Frac) (x y : SchmidtSpinorData.Vec) :
 PaidReciprocalSchmidtInput.finalState N rho x y PaidReciprocalSchmidtInput.outputSlot =
 (SchmidtMatrixData.originalOutput rho
  (PellCoordinatePrecisionData.delta (PaidReciprocalPellIndex.index N)) x y++
   natBits (PaidReciprocalPellIndex.index N)).reverse :=
 PaidReciprocalSchmidtInput.output_only N rho x y

example (N : ℕ) (rho : Frac) (x y : SchmidtSpinorData.Vec)
 (s : PaidReciprocalSchmidtInput.Slot) (h : s≠PaidReciprocalSchmidtInput.outputSlot) :
 PaidReciprocalSchmidtInput.finalState N rho x y s=[] :=
 PaidReciprocalSchmidtInput.outside N rho x y s h

example (rho : Frac) (x y : SchmidtSpinorData.Vec) :
 PaidReciprocalSchmidtInput.input 0 rho x y = natBits 0++
  (RedundantGridTable.encode rho++(VectorNormRadiusData.encode x++VectorNormRadiusData.encode y)) := rfl

example (x y : SchmidtSpinorData.Vec) :
 VectorNormRadiusData.encode x++VectorNormRadiusData.encode y =
 RedundantGridTable.encode (x 0)++PaidReciprocalSchmidtInput.restWord x y :=
 PaidReciprocalSchmidtInput.vector_eq x y

/-- The advertised source clock includes parsing, both physical handoffs,
index copying, packing, and each of the three child calls. -/
example (N : ℕ) (rho : Frac) (x y : SchmidtSpinorData.Vec) (tI tD tF : ℕ) :
 PaidReciprocalSchmidtInput.budget N rho x y tI tD tF =
 PaidPellPrecisionParity.budget N
   (RedundantGridTable.encode rho++(VectorNormRadiusData.encode x++VectorNormRadiusData.encode y))+20+
 GaussianPrefixInput.budget (rho,x 0) (PaidReciprocalSchmidtInput.restWord x y)+
 20*(1+(PaidReciprocalSchmidtInput.restWord x y).length)^2+
 PaidFractionMultiplicationAdditionHandoff.handoffBudget
  (RedundantGridTable.encode (x 0)).reverse (PaidReciprocalSchmidtInput.restWord x y).reverse+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits N).length tI+
 PaidWordCopy.budget (natBits (PaidReciprocalPellIndex.index N))+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits (PaidReciprocalPellIndex.index N)).length tD+
 PaidIndexedScoreInputPack.budget (RedundantGridTable.encode rho)
  (RedundantGridTable.encode (PellCoordinatePrecisionData.delta (PaidReciprocalPellIndex.index N)))
  (VectorNormRadiusData.encode x++VectorNormRadiusData.encode y) []+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (SchmidtMatrixData.originalInput rho
  (PellCoordinatePrecisionData.delta (PaidReciprocalPellIndex.index N)) x y).length tF+
 PaidFractionMultiplicationAdditionHandoff.handoffBudget
  (SchmidtMatrixData.originalOutput rho
   (PellCoordinatePrecisionData.delta (PaidReciprocalPellIndex.index N)) x y).reverse
  (natBits (PaidReciprocalPellIndex.index N)).reverse+1 := rfl
end QuantumAlgorithmResearchTests.PaidReciprocalSchmidtInputRegression
