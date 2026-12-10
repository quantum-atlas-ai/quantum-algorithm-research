import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticDefectSeries
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticConjugationJets
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticLeadingCommutator
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.GeneralOrder.ConjugationWordRemainders Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace TrotterNonquadraticResearch
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- The finite index transport preserves every original stage position.
Degree zero includes the actual Hamiltonian subtraction explicitly. -/
theorem originalDefectCoefficient_eval (N k n : ℕ) (ε g : ℝ) :
    jointEval ε g (originalDefectCoefficient N k n) =
      prefixCoefficient (recursiveSuzukiGenerators (input N ε g) k) n-
        (if n=0 then hamiltonian N ε g else 0) := by
  have hlen : (taggedStages N k).length =
      (recursiveSuzukiGenerators (input N ε g) k).length := by
    have h := congrArg List.length (taggedStages_map_actual N k ε g)
    simpa only [List.length_map] using h
  have hsum :
      (∑ j : Fin (taggedStages N k).length,
        pfConjCoeff ((recursiveSuzukiGenerators (input N ε g) k).take j.val)
          ((recursiveSuzukiGenerators (input N ε g) k).getD j.val 0) n) =
      prefixCoefficient (recursiveSuzukiGenerators (input N ε g) k) n := by
    unfold prefixCoefficient
    apply Fintype.sum_equiv (finCongr hlen)
    intro j
    rfl
  simp only [originalDefectCoefficient, originalDefectSeries, map_sub, map_sum]
  simp_rw [sourceSeriesConjList_coeff_eval, originalPrefix_eval_list,
    originalPrefix_eval_target, matrixConjSeries_coefficient_eq_pfConjCoeff]
  rw [hsum]
  by_cases hn : n=0
  · subst n
    rw [PowerSeries.coeff_zero_C, jointInput_sum_eval, if_pos rfl]
  · rw [PowerSeries.coeff_C_of_ne_zero hn, map_zero, if_neg hn]

private theorem prefixCoefficient_hasSum {I : Type} [Fintype I] [DecidableEq I]
    (xs : List (Matrix I I ℂ)) (t : ℝ) :
    HasSum (fun n => t^n • prefixCoefficient xs n) (pfLeftGenerator xs t) := by
  have hj (j : Fin xs.length) :
      HasSum (fun n => t^n • pfConjCoeff (xs.take j.val) (xs.getD j.val 0) n)
        (pfConjWord (xs.take j.val) (xs.getD j.val 0) t) := by
    simpa only [matrixConjSeries_coefficient_eq_pfConjCoeff] using
      matrixConjSeries_hasSum (xs.take j.val) (xs.getD j.val 0) t
  have hs := hasSum_sum (s := (Finset.univ : Finset (Fin xs.length))) (fun j _ => hj j)
  simpa only [← Finset.smul_sum, prefixCoefficient, ← pfLeftGenerator_prefix_sum] using hs

private theorem prefixCoefficient_norm_summable {I : Type} [Fintype I] [DecidableEq I]
    (xs : List (Matrix I I ℂ)) (t : ℝ) :
    Summable (fun n => ‖t^n • prefixCoefficient xs n‖) := by
  have hj (j : Fin xs.length) :
      Summable (fun n => ‖t^n • pfConjCoeff (xs.take j.val) (xs.getD j.val 0) n‖) := by
    simpa only [matrixConjSeries_coefficient_eq_pfConjCoeff] using
      matrixConjSeries_norm_summable (xs.take j.val) (xs.getD j.val 0) t
  have hs := summable_sum (s := (Finset.univ : Finset (Fin xs.length))) (fun j _ => hj j)
  apply hs.of_nonneg_of_le (fun n => norm_nonneg _)
  intro n
  rw [prefixCoefficient, Finset.smul_sum]
  exact norm_sum_le _ _

private theorem scaled_constant_coefficient {I : Type} [Fintype I]
    (H : Matrix I I ℂ) (t : ℝ) (n : ℕ) :
    t^n • (if n=0 then H else 0) = if n=0 then H else 0 := by
  by_cases hn : n=0
  · subst n; simp only [pow_zero, one_smul]
  · simp only [if_neg hn, smul_zero]

/-- The evaluated normalized coefficients sum to the actual left-generator
defect at every real time and every real pair of source parameters. -/
theorem originalDefectCoefficient_hasSum (N k : ℕ) (ε g t : ℝ) :
    HasSum (fun n => t^n • jointEval ε g (originalDefectCoefficient N k n))
      (pfLeftGenerator (recursiveSuzukiGenerators (input N ε g) k) t-hamiltonian N ε g) := by
  simp_rw [originalDefectCoefficient_eval, smul_sub, scaled_constant_coefficient]
  exact (prefixCoefficient_hasSum (recursiveSuzukiGenerators (input N ε g) k) t).sub
    (hasSum_ite_eq (0 : ℕ) (hamiltonian N ε g))

theorem originalDefectCoefficient_norm_summable (N k : ℕ) (ε g t : ℝ) :
    Summable (fun n => ‖t^n • jointEval ε g (originalDefectCoefficient N k n)‖) := by
  have hc : Summable (fun n : ℕ => ‖if n=0 then hamiltonian N ε g else 0‖) := by
    simpa only [apply_ite, norm_zero] using
      (hasSum_ite_eq (0 : ℕ) ‖hamiltonian N ε g‖).summable
  have hs := (prefixCoefficient_norm_summable
    (recursiveSuzukiGenerators (input N ε g) k) t).add hc
  apply hs.of_nonneg_of_le (fun n => norm_nonneg _)
  intro n
  rw [originalDefectCoefficient_eval, smul_sub, scaled_constant_coefficient]
  exact norm_sub_le _ _

#print axioms originalDefectCoefficient_eval
#print axioms originalDefectCoefficient_hasSum
#print axioms originalDefectCoefficient_norm_summable
end TrotterNonquadraticResearch
