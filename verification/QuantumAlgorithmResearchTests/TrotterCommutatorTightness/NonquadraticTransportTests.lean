import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticLeadingTransport
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Literal normalized leading coefficients and signed inverse-time
transport for the actual input and full register Hamiltonian. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticTransportTests
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization TrotterNonquadraticResearch
open scoped Classical BigOperators Matrix.Norms.L2Operator

private def D (N k : ℕ) (ε g : ℝ) : RegisterMatrix N :=
  suzukiSeries (recursiveSuzukiGenerators (input N ε g) k) (2*k+3) -
    (((2*k+3).factorial : ℝ)⁻¹) • (hamiltonian N ε g)^(2*k+3)

private theorem D_eq_original (N k : ℕ) (ε g : ℝ) : D N k ε g = originalLeading N k ε g := by
  unfold D originalLeading leadingCoefficient
  rw [show 2*(k+1)+1=2*k+3 by omega]

private theorem recursive_empty (k : ℕ) :
    recursiveSuzukiGenerators ([] : List (RegisterMatrix 0)) k = [] := by
  induction k with
  | zero => simp [recursiveSuzukiGenerators]
  | succ k ih => simp [recursiveSuzukiGenerators, ih]

/-- The commutator uses the actual first unmatched normalized coefficient. -/
theorem literal_leading_commutator (N k : ℕ) (ε g : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    let H := hamiltonian N ε g
    let D := suzukiSeries (recursiveSuzukiGenerators (input N ε g) k) (2*k+3) -
      (((2*k+3).factorial : ℝ)⁻¹) • H^(2*k+3)
    ‖H*D-D*H‖ ≤ (N : ℝ)*|ε| * leadingCommutatorConstant k := by
  simpa only [originalLeading, leadingCoefficient,
    show 2*(k+1)+1=2*k+3 by omega] using!
      originalLeading_hamiltonian_commutator N k ε g hε hg

/-- The inverse-time direction is stated with both actual exponentials. -/
theorem literal_inverse_time_transport (N k : ℕ) (ε g t : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    let H := hamiltonian N ε g
    let D := suzukiSeries (recursiveSuzukiGenerators (input N ε g) k) (2*k+3) -
      (((2*k+3).factorial : ℝ)⁻¹) • H^(2*k+3)
    ‖NormedSpace.exp ((-t) • H)*D*NormedSpace.exp (t • H)-D‖ ≤
      (N : ℝ)*|ε| * |t| * leadingCommutatorConstant k := by
  simpa only [originalLeading, leadingCoefficient,
    show 2*(k+1)+1=2*k+3 by omega] using!
      originalLeading_ideal_transport N k ε g t hε hg

/-- The first transport constant includes the cubic normalization divisor. -/
theorem base_order_transport_constant : leadingCommutatorConstant 0 = 2100 := by
  norm_num [leadingCommutatorConstant, nonquadraticBudgetConstant, extensionConstant, rho_zero]

/-- All eight signed parameter/time corners use the unchanged actual coefficient. -/
theorem signed_unit_transport (N k : ℕ) :
    ∀ ε ∈ ([1,-1] : List ℝ), ∀ g ∈ ([1,-1] : List ℝ), ∀ t ∈ ([1,-1] : List ℝ),
      ‖NormedSpace.exp ((-t) • hamiltonian N ε g)*D N k ε g*
        NormedSpace.exp (t • hamiltonian N ε g)-D N k ε g‖ ≤
          (N : ℝ)*leadingCommutatorConstant k := by
  have hc (ε g t : ℝ) (he : |ε| = 1) (hg : |g| = 1) (ht : |t| = 1) :
      ‖NormedSpace.exp ((-t) • hamiltonian N ε g)*D N k ε g*
        NormedSpace.exp (t • hamiltonian N ε g)-D N k ε g‖ ≤
          (N : ℝ)*leadingCommutatorConstant k := by
    simpa only [D_eq_original, he, ht, mul_one] using!
      originalLeading_ideal_transport N k ε g t (le_of_eq he) (le_of_eq hg)
  intro ε he g hg t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he hg ht
  rcases he with rfl | rfl <;> rcases hg with rfl | rfl <;>
    rcases ht with rfl | rfl <;> apply hc <;> norm_num

/-- Exact boundaries allow all real couplings and times. The empty register
has zero Hamiltonian; the transverse-zero coefficient itself is zero. -/
theorem exact_transport_boundaries (N k : ℕ) (ε g t : ℝ) :
    (D N k 0 g = 0 ∧
      ‖NormedSpace.exp ((-t) • hamiltonian N 0 g)*D N k 0 g*
        NormedSpace.exp (t • hamiltonian N 0 g)-D N k 0 g‖ = 0) ∧
    (hamiltonian 0 ε g = 0 ∧ D 0 k ε g = 0 ∧
      ‖hamiltonian 0 ε g*D 0 k ε g-D 0 k ε g*hamiltonian 0 ε g‖ = 0 ∧
      ‖NormedSpace.exp ((-t) • hamiltonian 0 ε g)*D 0 k ε g*
        NormedSpace.exp (t • hamiltonian 0 ε g)-D 0 k ε g‖ = 0) ∧
    ‖NormedSpace.exp ((-(0 : ℝ)) • hamiltonian N ε g)*D N k ε g*
      NormedSpace.exp ((0 : ℝ) • hamiltonian N ε g)-D N k ε g‖ = 0 := by
  have hz : D N k 0 g = 0 := by
    rw [D_eq_original, originalLeading_eq_epsilonCore, zero_smul]
  have hH : hamiltonian 0 ε g = 0 := by simp [hamiltonian]
  have hi : input 0 ε g = [] := List.eq_nil_iff_length_eq_zero.mpr (by
    simpa only [Nat.mul_zero, Nat.zero_mul, Nat.zero_sub] using! input_length 0 ε g)
  have hD : D 0 k ε g = 0 := by
    simp only [D, hi, recursive_empty, hH, suzukiSeries_nil_succ,
      zero_pow (by omega : 2*k+3 ≠ 0), smul_zero, sub_zero]
  refine ⟨⟨hz, ?_⟩, ⟨hH, hD, ?_, ?_⟩, ?_⟩
  · simp only [hz, mul_zero, zero_mul, sub_self, norm_zero]
  · simp only [hH, mul_zero, zero_mul, sub_self, norm_zero]
  · simp only [hH, smul_zero, NormedSpace.exp_zero, one_mul, mul_one, sub_self, norm_zero]
  · simp

#print axioms literal_leading_commutator
#print axioms literal_inverse_time_transport
#print axioms base_order_transport_constant
#print axioms signed_unit_transport
#print axioms exact_transport_boundaries
end TrotterNonquadraticTransportTests
