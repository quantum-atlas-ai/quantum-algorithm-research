import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticCoupledLeading
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Boundary and literal normalized-coefficient consumers for the coupled
leading theorem. These are coefficient statements, not finite-time bounds. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticLeadingTests
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization TrotterNonquadraticResearch
open TrotterNearOppositeResearch
open scoped Classical BigOperators Matrix.Norms.L2Operator

private abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ
private def literalIZ : Qubit := !![Complex.I,0;0,-Complex.I]
private def literalA : Qubit := !![Complex.I,Complex.I/2;Complex.I/2,-Complex.I]
private def literalB : Qubit := !![0,Complex.I/2;Complex.I/2,0]

/-- Order zero is a genuine negative control for the positive-order bridge. -/
theorem positive_order_is_necessary :
    leadingCoefficient [literalIZ] literalIZ 0 = 0 ∧
      prefixCoefficient [literalIZ] 0 = literalIZ ∧ literalIZ ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [leadingCoefficient]
  · simp [prefixCoefficient, pfConjCoeff]
  · intro h
    have he := congrArg (fun A : Qubit => A 0 0) h
    norm_num [literalIZ] at he

/-- The matrix statement uses the actual normalized coefficient and the
same physical Hamiltonian at every register size. -/
theorem literal_original_two_sided (N k : ℕ) (ε g : ℝ)
    (hε : |ε| ≤ perturbationWindow k) (hg : |g| ≤ couplingLeadingWindow k) :
    let D := suzukiSeries (recursiveSuzukiGenerators (input N ε g) k) (2*k+3) -
      (((2*k+3).factorial : ℝ)⁻¹) • (hamiltonian N ε g)^(2*k+3)
    (N : ℝ)*|ε| *leadingConstant k/4 ≤ ‖D‖ ∧
      ‖D‖ ≤ (N : ℝ)*|ε| *nonquadraticBudgetConstant k/(2*k+3 : ℝ) := by
  simpa only [originalLeading, leadingCoefficient,
    show 2*(k+1)+1=2*k+3 by omega] using! coupled_leading_two_sided N k ε g hε hg

/-- Coupling subtraction includes both actual ideal coefficients. -/
theorem literal_coupling_difference (N k : ℕ) (ε g : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    ‖(suzukiSeries (recursiveSuzukiGenerators (input N ε g) k) (2*k+3) -
        (((2*k+3).factorial : ℝ)⁻¹) • (hamiltonian N ε g)^(2*k+3)) -
      (suzukiSeries (recursiveSuzukiGenerators (input N ε 0) k) (2*k+3) -
        (((2*k+3).factorial : ℝ)⁻¹) • (hamiltonian N ε 0)^(2*k+3))‖ ≤
      (N : ℝ)*|ε*g| *nonquadraticBudgetConstant k/(2*k+3 : ℝ) := by
  simpa only [originalLeading, leadingCoefficient,
    show 2*(k+1)+1=2*k+3 by omega] using!
      originalLeading_coupling_bound N k ε g hε hg

/-- The base-order windows are rational and include the positive denominator buffer. -/
theorem base_order_constants :
    perturbationWindow 0 = 1/72 ∧ nonquadraticBudgetConstant 0 = 210 ∧
      couplingLeadingWindow 0 = 1/6752 := by
  refine ⟨perturbationWindow_zero, nonquadraticBudgetConstant_zero, ?_⟩
  norm_num [couplingLeadingWindow, leadingConstant_zero, nonquadraticBudgetConstant_zero]

/-- Four signed fixed parameter pairs work uniformly in N. In particular
the coupling is not chosen as a function of the register size. -/
theorem fixed_signed_base_family (N : ℕ) (s t : Bool) :
    (N : ℝ)/13824 ≤ ‖originalLeading N 0
      (if s then (-1/144 : ℝ) else 1/144)
      (if t then (-1/13504 : ℝ) else 1/13504)‖ := by
  have hε : |if s then (-1/144 : ℝ) else 1/144| ≤ perturbationWindow 0 := by
    cases s <;> norm_num [perturbationWindow_zero]
  have hg : |if t then (-1/13504 : ℝ) else 1/13504| ≤ couplingLeadingWindow 0 := by
    rw [base_order_constants.2.2]
    cases t <;> norm_num
  have h := coupled_leading_lower N 0 _ _ hε hg
  rw [leadingConstant_zero] at h
  cases s <;> norm_num at h ⊢ <;> convert h using 1 <;> ring

private theorem recursive_empty (k : ℕ) :
    recursiveSuzukiGenerators ([] : List (RegisterMatrix 0)) k = [] := by
  induction k with
  | zero => simp [recursiveSuzukiGenerators]
  | succ k ih => simp [recursiveSuzukiGenerators, ih]

/-- The empty register is exact for arbitrary real parameters, outside every window too. -/
theorem empty_register_exact (k : ℕ) (ε g : ℝ) : originalLeading 0 k ε g = 0 := by
  have hi : input 0 ε g = [] := List.eq_nil_iff_length_eq_zero.mpr (by
    simpa only [Nat.mul_zero, Nat.zero_mul, Nat.zero_sub] using! input_length 0 ε g)
  have hH : hamiltonian 0 ε g = 0 := by simp [hamiltonian]
  simp only [originalLeading, leadingCoefficient, hi, recursive_empty, hH,
    suzukiSeries_nil_succ, zero_pow (by omega : 2*(k+1)+1 ≠ 0), smul_zero, sub_zero]

/-- Every real longitudinal coupling is allowed on the exactly commuting epsilon-zero line. -/
theorem zero_transverse_exact (N k : ℕ) (g : ℝ) : originalLeading N k 0 g = 0 := by
  rw [originalLeading_eq_epsilonCore, zero_smul]

/-- This is the literal one-site physical A/B block at epsilon=g=1.
It checks the normalized cubic coefficient, without invoking a lower-bound window. -/
theorem literal_local_normalized_cubic :
    localA 1 1 = literalA ∧ localB 1 1 = literalB ∧
      leadingCoefficient (recursiveSuzukiGenerators [localA 1 1,localB 1 1] 0)
        (localA 1 1+localB 1 1) 2 =
          (!![-Complex.I/8,Complex.I/12;Complex.I/12,Complex.I/8] : Qubit) := by
  have hA : localA 1 1 = literalA := by
    rw [localA_formula]
    ext i j : 2
    fin_cases i <;> fin_cases j <;>
      norm_num [literalA, axisX, axisY, TrotterPauliResearch.iZ, TrotterPauliResearch.iX] <;> ring
  have hB : localB 1 1 = literalB := by
    rw [localB_formula]
    ext i j : 2
    fin_cases i <;> fin_cases j <;>
      norm_num [literalB, axisX, axisY, TrotterPauliResearch.iZ, TrotterPauliResearch.iX] <;> ring
  refine ⟨hA, hB, ?_⟩
  rw [hA, hB]
  change leadingCoefficient
    [(1/2 : ℝ) • literalA, (1/2 : ℝ) • literalB,
      (1/2 : ℝ) • literalB, (1/2 : ℝ) • literalA] (literalA+literalB) 2 = _
  simp only [leadingCoefficient]
  norm_num only [Nat.factorial]
  ext i j : 2
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [literalA, literalB, Matrix.mul_apply, Fin.sum_univ_two,
      pow_succ, Complex.mul_re, Complex.mul_im]

#print axioms positive_order_is_necessary
#print axioms literal_original_two_sided
#print axioms literal_coupling_difference
#print axioms base_order_constants
#print axioms fixed_signed_base_family
#print axioms empty_register_exact
#print axioms zero_transverse_exact
#print axioms literal_local_normalized_cubic
end TrotterNonquadraticLeadingTests
