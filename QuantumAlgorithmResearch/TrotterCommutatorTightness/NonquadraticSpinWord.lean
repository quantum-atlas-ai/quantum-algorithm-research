import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticSpinSplit
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.NonquadraticTensorSuzuki
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath.BornBridge

/-! Exact transport of actual matrix exponentials and recursive words under
the physical left/right spin-register split. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticResearch
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem spinSplit_exp (M K : ℕ) (A : RegisterMatrix (M+K)) :
    spinSplitAlg M K (NormedSpace.exp A) = NormedSpace.exp (spinSplitAlg M K A) := by
  have hc : Continuous (spinSplitAlg M K) := by
    apply continuous_pi
    intro x
    apply continuous_pi
    intro y
    exact (continuous_apply ((spinSplit M K).symm y)).comp
      (continuous_apply ((spinSplit M K).symm x))
  letI : NormedAlgebra ℚ (RegisterMatrix (M+K)) := NormedAlgebra.restrictScalars ℚ ℝ _
  letI : NormedAlgebra ℚ
      (Matrix ((Fin M → Fin 2) × (Fin K → Fin 2))
        ((Fin M → Fin 2) × (Fin K → Fin 2)) ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  exact NormedSpace.map_exp (spinSplitAlg M K).toRingHom hc A

theorem spinSplit_generators (M K : ℕ) (xs : List (RegisterMatrix (M+K))) (k : ℕ) :
    (recursiveSuzukiGenerators xs k).map (spinSplitAlg M K) =
      recursiveSuzukiGenerators (xs.map (spinSplitAlg M K)) k := by
  have hs (ys : List (RegisterMatrix (M+K))) (a : ℝ) :
      (ys.map (fun X => a • X)).map (spinSplitAlg M K) =
        (ys.map (spinSplitAlg M K)).map (fun X => a • X) := by
    simp only [List.map_map,Function.comp_def,map_smul]
  induction k with
  | zero => simp only [recursiveSuzukiGenerators,List.map_append,List.map_reverse,hs]
  | succ k ih => simp only [recursiveSuzukiGenerators,List.map_append,hs,ih]

theorem spinSplit_word (M K : ℕ) (xs : List (RegisterMatrix (M+K))) (t : ℝ) :
    spinSplitAlg M K (suzukiExponentialWord xs t) =
      suzukiExponentialWord (xs.map (spinSplitAlg M K)) t := by
  unfold suzukiExponentialWord
  rw [map_list_prod]
  simp only [List.map_map,Function.comp_def,spinSplit_exp,map_smul]

theorem spinSplit_execution (M K : ℕ) (xs : List (RegisterMatrix (M+K)))
    (k r : ℕ) (t : ℝ) :
    spinSplitAlg M K (recursiveSuzukiWord xs k t r).prod =
      (recursiveSuzukiWord (xs.map (spinSplitAlg M K)) k t r).prod := by
  have h := spinSplit_word M K (recursiveSuzukiGenerators xs k) (t/r)
  rw [spinSplit_generators] at h
  simpa only [recursiveSuzukiWord,List.prod_flatten,List.map_replicate,
    List.prod_replicate,suzukiExponentialWord,map_pow] using congrArg (fun A => A^r) h

theorem spinSplit_relative_execution (M K : ℕ) (xs : List (RegisterMatrix (M+K)))
    (k r : ℕ) (t : ℝ) :
    spinSplitAlg M K (NormedSpace.exp ((-t) • xs.sum)*
      (recursiveSuzukiWord xs k t r).prod) =
      NormedSpace.exp ((-t) • (xs.map (spinSplitAlg M K)).sum)*
        (recursiveSuzukiWord (xs.map (spinSplitAlg M K)) k t r).prod := by
  rw [map_mul,spinSplit_exp,map_smul,spinSplit_execution,map_list_sum]

#print axioms spinSplit_exp
#print axioms spinSplit_generators
#print axioms spinSplit_word
#print axioms spinSplit_execution
#print axioms spinSplit_relative_execution
end TrotterNonquadraticResearch
