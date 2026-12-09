import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticPrefixTermSum
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticHamiltonianLocality
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticLeadingMass
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! The Hamiltonian commutator is estimated before summing the leading
residues.  Locality of the individual paths, rather than a norm product of
two extensive matrices, gives a bound linear in the register size. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticResearch
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization TrotterNearOppositeResearch
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- Taking a linear image before aggregation is controlled by the original
positive composition weights and every original prefix position. -/
theorem taggedPrefixCore_linear_mass_le {N : ℕ} (xs : List (TaggedStage N))
    (p : ℕ) (L : Joint (RegisterMatrix N) →ₗ[ℝ] Joint (RegisterMatrix N)) :
    jointMass (L (taggedPrefixCore xs p)) ≤
      taggedPrefixTermSum xs p (fun ys => jointMass (L (taggedNestedResidue ys))) := by
  unfold taggedPrefixCore taggedPrefixTermSum
  rw [map_sum]
  apply (jointMass_sum _ _).trans
  apply Finset.sum_le_sum
  intro j _
  unfold taggedConjCore taggedConjTermSum
  rw [map_sum]
  apply (jointMass_sum _ _).trans
  apply Finset.sum_le_sum
  intro q _
  rw [map_smul, jointMass_smul, abs_of_nonneg]
  exact inv_nonneg.mpr (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))

/-- This controls the sum of the masses of the unsummed terms, not only
the mass of their aggregate. -/
theorem taggedPrefixTermSum_mass_le {N : ℕ} (xs : List (TaggedStage N))
    (p : ℕ) (hp : 0 < p) :
    taggedPrefixTermSum xs p (fun ys => jointMass (taggedNestedResidue ys)) ≤
      taggedNestedMass xs (p-1) := by
  apply (taggedPrefixTermSum_le_tuples xs p _ (fun _ => jointMass_nonneg _)).trans_eq
  cases p with
  | zero => omega
  | succ m => exact taggedNestedResidue_tuple_sum xs m

def jointHamiltonianComm (N : ℕ) :
    Joint (RegisterMatrix N) →ₗ[ℝ] Joint (RegisterMatrix N) where
  toFun q := (jointInput N).sum*q-q*(jointInput N).sum
  map_add' q r := by
    simp only [mul_add, add_mul]
    abel
  map_smul' a q := by
    simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc]
    exact (smul_sub a ((jointInput N).sum*q) (q*(jointInput N).sum)).symm

theorem taggedPrefixCore_hamiltonian_mass_le {N : ℕ} (xs : List (TaggedStage N))
    (p : ℕ) (hp : 0 < p) :
    jointMass ((jointInput N).sum*taggedPrefixCore xs p-
      taggedPrefixCore xs p*(jointInput N).sum) ≤
      (3*(3*((p+1 : ℕ) : ℝ)+1))*taggedNestedMass xs (p-1) := by
  let F := fun ys : List (TaggedStage N) =>
    jointMass ((jointInput N).sum*taggedNestedResidue ys-
      taggedNestedResidue ys*(jointInput N).sum)
  have hL := taggedPrefixCore_linear_mass_le xs p (jointHamiltonianComm N)
  change jointMass ((jointInput N).sum*taggedPrefixCore xs p-
    taggedPrefixCore xs p*(jointInput N).sum) ≤ taggedPrefixTermSum xs p F at hL
  calc
    _ ≤ taggedPrefixTermSum xs p F := hL
    _ ≤ ∑ v : Fin (p+1) → Fin xs.length,
        F (List.ofFn (fun i => xs.get (v i))) :=
      taggedPrefixTermSum_le_tuples xs p F (fun _ => jointMass_nonneg _)
    _ ≤ ∑ v : Fin (p+1) → Fin xs.length,
        (3*(3*((p+1 : ℕ) : ℝ)+1))*
          jointMass (taggedNestedResidue (List.ofFn (fun i => xs.get (v i)))) := by
      apply Finset.sum_le_sum
      intro v _
      simpa only [F, List.length_ofFn] using
        taggedNestedResidue_hamiltonian_mass_le (List.ofFn (fun i => xs.get (v i)))
    _ = (3*(3*((p+1 : ℕ) : ℝ)+1))*taggedNestedMass xs (p-1) := by
      rw [← Finset.mul_sum]
      congr 1
      cases p with
      | zero => omega
      | succ m => exact taggedNestedResidue_tuple_sum xs m

def leadingCommutatorConstant (k : ℕ) : ℝ :=
  3*(3*(2*k+3)+1)*nonquadraticBudgetConstant k/(2*k+3)

theorem leadingCommutatorConstant_nonneg (k : ℕ) :
    0 ≤ leadingCommutatorConstant k := by
  unfold leadingCommutatorConstant
  exact div_nonneg (mul_nonneg (by positivity) (nonquadraticBudgetConstant_nonneg k))
    (by positivity)

theorem originalLeadingCore_hamiltonian_mass (N k : ℕ) :
    jointMass ((jointInput N).sum*originalLeadingCore N k-
      originalLeadingCore N k*(jointInput N).sum) ≤
      (N : ℝ)*leadingCommutatorConstant k := by
  have hd : (0 : ℝ) < ((2*k+3 : ℕ) : ℝ) := by positivity
  have hc : (0 : ℝ) ≤ 3*(3*((2*(k+1)+1 : ℕ) : ℝ)+1) := by positivity
  change jointMass (jointHamiltonianComm N (originalLeadingCore N k)) ≤ _
  rw [originalLeadingCore, map_smul, jointMass_smul,
    abs_of_pos (inv_pos.mpr hd)]
  calc
    _ ≤ (((2*k+3 : ℕ) : ℝ)⁻¹)*
        ((3*(3*((2*(k+1)+1 : ℕ) : ℝ)+1))*
          taggedNestedMass (taggedStages N k) (2*(k+1)-1)) :=
      mul_le_mul_of_nonneg_left (taggedPrefixCore_hamiltonian_mass_le _ _ (by omega))
        (le_of_lt (inv_pos.mpr hd))
    _ ≤ (((2*k+3 : ℕ) : ℝ)⁻¹)*
        ((3*(3*((2*(k+1)+1 : ℕ) : ℝ)+1))*
          (10*(N : ℝ)*(7/3 : ℝ)^(2*k)*extensionConstant k 0 (2*k+1))) := by
      rw [show 2*(k+1)-1=2*k+1 by omega]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (taggedNestedMass_linear N k (2*k+1)) hc)
        (le_of_lt (inv_pos.mpr hd))
    _ = _ := by
      unfold leadingCommutatorConstant nonquadraticBudgetConstant
      push_cast
      ring

theorem jointInput_sum_eval (N : ℕ) (ε g : ℝ) :
    jointEval ε g (jointInput N).sum = hamiltonian N ε g := by
  rw [map_list_sum, jointInput_eval, input_sum]

/-- The commutator of the actual full Hamiltonian and the actual normalized
leading coefficient retains the perturbation factor and is linear in N. -/
theorem originalLeading_hamiltonian_commutator (N k : ℕ) (ε g : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    ‖hamiltonian N ε g*originalLeading N k ε g-
      originalLeading N k ε g*hamiltonian N ε g‖ ≤
      (N : ℝ)*|ε| *leadingCommutatorConstant k := by
  let q := (jointInput N).sum*originalLeadingCore N k-
    originalLeadingCore N k*(jointInput N).sum
  have he : hamiltonian N ε g*originalLeading N k ε g-
      originalLeading N k ε g*hamiltonian N ε g = ε • jointEval ε g q := by
    rw [originalLeading_eq_epsilonCore, mul_smul_comm, smul_mul_assoc, ← smul_sub]
    congr 1
    simp only [q, map_sub, map_mul, jointInput_sum_eval]
  have hb : ‖jointEval ε g q‖ ≤ jointMass q := by
    have h := polynomialEval_order_bound (jointAtCoupling g q) 0 ε hε
      (by intro n hn; omega)
    have h' : ‖jointEval ε g q‖ ≤ polynomialMass (jointAtCoupling g q) := by
      simpa only [jointEval_apply, pow_zero, one_mul] using h
    exact h'.trans (jointAtCoupling_mass_le q g hg)
  rw [he, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |ε| *jointMass q := mul_le_mul_of_nonneg_left hb (abs_nonneg ε)
    _ ≤ |ε| *((N : ℝ)*leadingCommutatorConstant k) :=
      mul_le_mul_of_nonneg_left (originalLeadingCore_hamiltonian_mass N k) (abs_nonneg ε)
    _ = _ := by ring

#print axioms taggedPrefixCore_linear_mass_le
#print axioms taggedPrefixTermSum_mass_le
#print axioms jointHamiltonianComm
#print axioms taggedPrefixCore_hamiltonian_mass_le
#print axioms leadingCommutatorConstant_nonneg
#print axioms originalLeadingCore_hamiltonian_mass
#print axioms jointInput_sum_eval
#print axioms originalLeading_hamiltonian_commutator
end TrotterNonquadraticResearch
