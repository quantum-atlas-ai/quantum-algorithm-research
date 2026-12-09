import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticHamiltonianLocality
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticOriginalPrefixCone
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! The formal defect of the original left generator, with its actual
Hamiltonian subtracted. The zero coefficient is proved from signed sums. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticResearch
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open TrotterConnectedIsingResearch (coefficientExp coefficientExp_coeff)
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem taggedStages_value_sum (N k : ℕ) :
    ((taggedStages N k).map taggedValue).sum = (jointInput N).sum := by
  induction k with
  | zero => exact taggedStages_zero_value_sum N
  | succ k ih =>
    simp only [taggedStages,List.map_append,List.sum_append,scaleTagged_map_value,
      ← List.smul_sum,ih,← add_smul]
    rw [show recursiveSuzukiScale k+recursiveSuzukiScale k+
      (1-4*recursiveSuzukiScale k)+recursiveSuzukiScale k+recursiveSuzukiScale k=1 by ring,
      one_smul]

theorem sourceSeriesWord_constant {N : ℕ} (xs : List (TaggedStage N)) (a : ℝ) :
    PowerSeries.constantCoeff (sourceSeriesWord xs a) = 1 := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    rw [sourceSeriesWord_cons,map_mul,ih,mul_one]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,sourceSeriesExp,
      coefficientExp_coeff (R := Joint (RegisterMatrix N)) (taggedValue z) a 0]
    norm_num

theorem sourceSeriesConjList_constant {N : ℕ} (xs : List (TaggedStage N))
    (a : ℝ) (q : Joint (RegisterMatrix N)) :
    PowerSeries.constantCoeff (sourceSeriesConjList xs a (PowerSeries.C q)) = q := by
  have hC : PowerSeries.constantCoeff (PowerSeries.C q) = q := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_zero_C]
  rw [sourceSeriesConjList,map_mul,map_mul,sourceSeriesWord_constant,
    sourceSeriesWord_constant,hC,one_mul,mul_one]

def originalDefectSeries (N k : ℕ) : PowerSeries (Joint (RegisterMatrix N)) :=
  (∑ j : Fin (taggedStages N k).length,
    sourceSeriesConjList ((taggedStages N k).take j.val) 1
      (PowerSeries.C (taggedValue ((taggedStages N k).get j)))) -
    PowerSeries.C (jointInput N).sum

def originalDefectCoefficient (N k n : ℕ) : Joint (RegisterMatrix N) :=
  PowerSeries.coeff n (originalDefectSeries N k)

/-- The exact full Hamiltonian cancels, including all negative and repeated
Suzuki positions. This is not assumed as a target matching premise. -/
theorem originalDefectCoefficient_zero (N k : ℕ) : originalDefectCoefficient N k 0 = 0 := by
  rw [originalDefectCoefficient,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [originalDefectSeries,map_sub,map_sum]
  simp_rw [sourceSeriesConjList_constant]
  have hC : PowerSeries.constantCoeff (PowerSeries.C (jointInput N).sum) = (jointInput N).sum := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_zero_C]
  rw [hC,← List.sum_ofFn]
  change (List.ofFn (taggedValue ∘ (taggedStages N k).get)).sum-(jointInput N).sum=0
  rw [← List.map_ofFn,List.ofFn_get,taggedStages_value_sum]
  abel

theorem originalDefectCoefficient_pos (N k n : ℕ) (hn : 0 < n) :
    originalDefectCoefficient N k n =
      ∑ j : Fin (taggedStages N k).length,
        PowerSeries.coeff n (sourceSeriesConjList ((taggedStages N k).take j.val) 1
          (PowerSeries.C (taggedValue ((taggedStages N k).get j)))) := by
  rw [originalDefectCoefficient,originalDefectSeries,map_sub,map_sum,
    PowerSeries.coeff_C_of_ne_zero (Nat.ne_of_gt hn)]
  abel

#print axioms taggedStages_value_sum
#print axioms sourceSeriesWord_constant
#print axioms sourceSeriesConjList_constant
#print axioms originalDefectSeries
#print axioms originalDefectCoefficient
#print axioms originalDefectCoefficient_zero
#print axioms originalDefectCoefficient_pos
end TrotterNonquadraticResearch
