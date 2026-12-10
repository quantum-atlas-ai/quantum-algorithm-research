import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticCoupledLeading
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticLeadingCommutator
import Qatlib.Concepts.TrotterFormula.GeneralOrder.ConjugationCommutatorExpansion
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Conjugation by the actual chain Hamiltonian.  The generator remains
anti-Hermitian for all real parameters; no exponential in the register size
is introduced in the transport estimate. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticResearch
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem hamiltonian_antiHermitian (N : ℕ) (ε g : ℝ) :
    (hamiltonian N ε g)ᴴ = -hamiltonian N ε g := by
  rw [← input_sum]
  have hsum (xs : List (RegisterMatrix N))
      (h : ∀ X ∈ xs, Xᴴ = -X) : xs.sumᴴ = -xs.sum := by
    induction xs with
    | nil => simp
    | cons A xs ih =>
      simp only [List.sum_cons, Matrix.conjTranspose_add,
        h A (by simp), ih (by intro X hX; exact h X (by simp [hX])), neg_add]
  exact hsum _ (input_antiHermitian N ε g)

/-- A direct specialization of the source skew-conjugation remainder to
order one.  The transported matrix need not be Hermitian or local. -/
theorem hamiltonian_conjugation_bound (N : ℕ) (ε g t : ℝ)
    (Q : RegisterMatrix N) :
    ‖pfConjExp (hamiltonian N ε g) Q t-Q‖ ≤
      |t| * ‖hamiltonian N ε g*Q-Q*hamiltonian N ε g‖ := by
  have h := pf_conjugation_single_skew (hamiltonian N ε g) Q 1 t
    (hamiltonian_antiHermitian N ε g)
  simpa [pfTaylorBefore, pfConjExp, pfAdPower_succ, pfComm, mul_comm] using h

/-- The actual leading coefficient can be transported for every signed real
time with a dimension-linear loss. This does not estimate the full Suzuki
word remainder. -/
theorem originalLeading_transport (N k : ℕ) (ε g t : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    ‖pfConjExp (hamiltonian N ε g) (originalLeading N k ε g) t-
      originalLeading N k ε g‖ ≤
      (N : ℝ)*|ε| *|t| *leadingCommutatorConstant k := by
  apply (hamiltonian_conjugation_bound N ε g t (originalLeading N k ε g)).trans
  exact (mul_le_mul_of_nonneg_left
    (originalLeading_hamiltonian_commutator N k ε g hε hg) (abs_nonneg t)).trans_eq
      (by ring)

/-- The inverse-time direction used by the relative-error evolution is
stated with its literal matrix exponentials. -/
theorem originalLeading_ideal_transport (N k : ℕ) (ε g t : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    ‖NormedSpace.exp ((-t) • hamiltonian N ε g)*originalLeading N k ε g*
      NormedSpace.exp (t • hamiltonian N ε g)-originalLeading N k ε g‖ ≤
      (N : ℝ)*|ε| *|t| *leadingCommutatorConstant k := by
  simpa only [pfConjExp, neg_neg, abs_neg] using
    originalLeading_transport N k ε g (-t) hε hg

#print axioms hamiltonian_antiHermitian
#print axioms hamiltonian_conjugation_bound
#print axioms originalLeading_transport
#print axioms originalLeading_ideal_transport
end TrotterNonquadraticResearch
