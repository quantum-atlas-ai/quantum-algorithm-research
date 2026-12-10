import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticDefectActual
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Automatic low-order matching and the actual first defect coefficient.
No matching hypothesis is supplied by the consumer. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticResearch
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators Matrix.Norms.L2Operator ContDiff Topology

/-- All actual defect jets are the factorial multiples of the evaluated
formal coefficients, including the cancelled zero coefficient. -/
theorem originalDefectCoefficient_jet (N k n : ℕ) (ε g : ℝ) :
    iteratedDeriv n
      (fun t : ℝ => pfLeftGenerator (recursiveSuzukiGenerators (input N ε g) k) t -
        hamiltonian N ε g) 0 =
      (n.factorial : ℝ) • jointEval ε g (originalDefectCoefficient N k n) := by
  rw [iteratedDeriv_fun_sub
    ((pfLeftGenerator_contDiff _).contDiffAt.of_le
      (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))
    ((contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => hamiltonian N ε g)).contDiffAt.of_le
      (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))),
    prefix_normalized_jet,iteratedDeriv_const,originalDefectCoefficient_eval]
  by_cases hn : n=0
  · subst n
    simp
  · simp only [hn,if_false,sub_zero]

/-- The original recursive Suzuki word supplies its low-order cancellation
at every level and for every real physical parameter. -/
theorem originalDefectCoefficient_eval_low_zero (N k n : ℕ) (ε g : ℝ)
    (hn : n < 2*(k+1)) :
    jointEval ε g (originalDefectCoefficient N k n) = 0 := by
  have hc : ∀ m ≤ 2*(k+1),
      suzukiSeries (recursiveSuzukiGenerators (input N ε g) k) m =
        ((m.factorial : ℝ)⁻¹) • (hamiltonian N ε g)^m := by
    intro m hm
    simpa only [input_sum] using
      recursive_suzuki_all_even_order_coefficients (Fin N → Fin 2) (input N ε g) k m hm
  have hz := pfLeftGenerator_defect_jets
    (recursiveSuzukiGenerators (input N ε g) k) (hamiltonian N ε g) (2*(k+1)) hc n hn
  rw [originalDefectCoefficient_jet] at hz
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  exact (smul_eq_zero.mp hz).resolve_left hf

/-- The first unmatched actual left-generator coefficient is d times the
original normalized leading coefficient of the original word. -/
theorem originalDefectCoefficient_eval_leading (N k : ℕ) (ε g : ℝ) :
    jointEval ε g (originalDefectCoefficient N k (2*(k+1))) =
      ((2*k+3 : ℕ) : ℝ) • originalLeading N k ε g := by
  rw [originalDefectCoefficient_eval,if_neg (by omega : 2*(k+1) ≠ 0),sub_zero,
    originalLeading_eq_prefix,smul_smul]
  have he : 2*(k+1)+1=2*k+3 := by omega
  rw [he,mul_inv_cancel₀ (by positivity : ((2*k+3 : ℕ) : ℝ) ≠ 0),one_smul]

/-- The literal truncation before degree d has precisely one surviving
term. This identifies the centre of the analytic Taylor tail. -/
theorem originalDefectCoefficient_truncation (N k : ℕ) (ε g t : ℝ) :
    (∑ n ∈ Finset.range (2*k+3),
      t^n • jointEval ε g (originalDefectCoefficient N k n)) =
      t^(2*(k+1)) • (((2*k+3 : ℕ) : ℝ) • originalLeading N k ε g) := by
  rw [Finset.sum_eq_single (2*(k+1))]
  · rw [originalDefectCoefficient_eval_leading]
  · intro n hn hne
    have hlt : n < 2*(k+1) := by have := Finset.mem_range.mp hn; omega
    rw [originalDefectCoefficient_eval_low_zero N k n ε g hlt,smul_zero]
  · intro hn
    exact False.elim (hn (Finset.mem_range.mpr (by omega)))

#print axioms originalDefectCoefficient_jet
#print axioms originalDefectCoefficient_eval_low_zero
#print axioms originalDefectCoefficient_eval_leading
#print axioms originalDefectCoefficient_truncation
end TrotterNonquadraticResearch
