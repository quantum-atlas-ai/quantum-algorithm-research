import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticLeadingCoefficient
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

noncomputable section
namespace TrotterNonquadraticResearch
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators Matrix.Norms.L2Operator

private theorem commutator_antiHermitian {I : Type} [Fintype I]
    (X B : Matrix I I ℂ) (hX : Xᴴ = -X) (hB : Bᴴ = -B) :
    (pfComm X B)ᴴ = -pfComm X B := by
  simp only [pfComm, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hX, hB,
    neg_mul_neg]
  abel

private theorem adPower_antiHermitian {I : Type} [Fintype I]
    (X B : Matrix I I ℂ) (n : ℕ) (hX : Xᴴ = -X) (hB : Bᴴ = -B) :
    (pfAdPower X B n)ᴴ = -pfAdPower X B n := by
  induction n with
  | zero => exact hB
  | succ n ih =>
    rw [pfAdPower_succ]
    exact commutator_antiHermitian X _ hX ih

/-- All normalized conjugation coefficients preserve skewness under the
actual skew source list; the real factorial coefficients are retained. -/
theorem pfConjCoeff_antiHermitian {I : Type} [Fintype I]
    (xs : List (Matrix I I ℂ)) (B : Matrix I I ℂ) (n : ℕ)
    (hxs : ∀ X ∈ xs, Xᴴ = -X) (hB : Bᴴ = -B) :
    (pfConjCoeff xs B n)ᴴ = -pfConjCoeff xs B n := by
  induction xs generalizing n with
  | nil => cases n <;> simp [pfConjCoeff, hB]
  | cons X xs ih =>
    rw [pfConjCoeff, Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.conjTranspose_smul, star_trivial,
      adPower_antiHermitian X _ j.val (hxs X (List.mem_cons_self))
        (ih (n-j.val) (fun Y hY => hxs Y (List.mem_cons_of_mem _ hY))), smul_neg]

private theorem adPower_trace_pos {I : Type} [Fintype I]
    (X B : Matrix I I ℂ) (n : ℕ) (hn : 0 < n) :
    Matrix.trace (pfAdPower X B n) = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [pfAdPower_succ]
    simp only [pfComm, Matrix.trace_sub, Matrix.trace_mul_comm X, sub_self]

/-- Positive-degree conjugation coefficients are traceless even when the
source generators and the inner matrix have nonzero trace. -/
theorem pfConjCoeff_trace_pos {I : Type} [Fintype I]
    (xs : List (Matrix I I ℂ)) (B : Matrix I I ℂ) (n : ℕ) (hn : 0 < n) :
    Matrix.trace (pfConjCoeff xs B n) = 0 := by
  induction xs generalizing n with
  | nil => cases n <;> simp_all [pfConjCoeff]
  | cons X xs ih =>
    rw [pfConjCoeff, Matrix.trace_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [Matrix.trace_smul]
    by_cases hj : j.val = 0
    · rw [hj, Nat.sub_zero, pfAdPower_zero, ih n hn, smul_zero]
    · rw [adPower_trace_pos X _ j.val (Nat.pos_of_ne_zero hj), smul_zero]

/-- The original source supplies skewness and matching automatically, for
all real parameters and every recursive level and register size. -/
theorem originalLeading_antiHermitian (N k : ℕ) (ε g : ℝ) :
    (originalLeading N k ε g)ᴴ = -originalLeading N k ε g := by
  let xs := recursiveSuzukiGenerators (input N ε g) k
  have hxs : ∀ X ∈ xs, Xᴴ = -X :=
    recursiveSuzukiGenerators_antiHermitian (input N ε g) k (input_antiHermitian N ε g)
  have hp : (prefixCoefficient xs (2*(k+1)))ᴴ = -prefixCoefficient xs (2*(k+1)) := by
    unfold prefixCoefficient
    rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    apply pfConjCoeff_antiHermitian
    · intro X hX
      exact hxs X (List.mem_of_mem_take hX)
    · rw [List.getD_eq_getElem _ _ j.isLt]
      simpa only [List.get_eq_getElem] using hxs (xs.get j) (List.get_mem xs j)
  rw [originalLeading_eq_prefix]
  change ((((2*(k+1)+1 : ℕ) : ℝ)⁻¹) • prefixCoefficient xs (2*(k+1)))ᴴ =
    -((((2*(k+1)+1 : ℕ) : ℝ)⁻¹) • prefixCoefficient xs (2*(k+1)))
  rw [Matrix.conjTranspose_smul, star_trivial, hp, smul_neg]

/-- No trace-zero hypothesis on the physical letters is used: the positive
adjoint degree forces each actual prefix coefficient to have zero trace. -/
theorem originalLeading_trace_zero (N k : ℕ) (ε g : ℝ) :
    Matrix.trace (originalLeading N k ε g) = 0 := by
  rw [originalLeading_eq_prefix, Matrix.trace_smul]
  have hp : Matrix.trace (prefixCoefficient
      (recursiveSuzukiGenerators (input N ε g) k) (2*(k+1))) = 0 := by
    unfold prefixCoefficient
    rw [Matrix.trace_sum]
    apply Finset.sum_eq_zero
    intro j _
    exact pfConjCoeff_trace_pos _ _ _ (by omega)
  rw [hp, smul_zero]

#print axioms pfConjCoeff_antiHermitian
#print axioms pfConjCoeff_trace_pos
#print axioms originalLeading_antiHermitian
#print axioms originalLeading_trace_zero
end TrotterNonquadraticResearch
