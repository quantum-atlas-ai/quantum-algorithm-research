import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedZeroReflection
import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedProjectorError
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # The actual sandwich reflects about its actual prepared subspace

The identity keeps all physical output rows. Its input restriction fixes
only fresh bits outside the prepared block, not preparation auxiliary bits.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Matrix
open scoped Classical

theorem sharedReflection_preservesFresh (s r q : ℕ) (v : List ℚ) :
    PreservesWork (sharedReflectFlag s r q) (sharedFreshWork s r q)
      (finiteCodeWordMatrix (sharedWidth s r q) (sharedReflectionWord s r q v)) := by
  rw [sharedReflectionWord_matrix]
  exact preservesWork_mul _ _ _ _
    (preservesWork_mul _ _ _ _ (sharedPreparation_preservesFresh s r q v)
      (sharedZeroReflection_preservesFresh s r q))
    (sharedPreparation_adjoint_preservesFresh s r q v)

/-- The actual all-prepared reflection is identified on the fresh suffix.
No exact cleanup of the approximate preparation's internal bits is used. -/
theorem sharedReflection_actual_projector_columns (s r q : ℕ) (v : List ℚ) :
    let F := finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v) * sharedInput s r q
    workColumns (sharedReflectFlag s r q) (sharedFreshWork s r q)
      (finiteCodeWordMatrix (sharedWidth s r q) (sharedReflectionWord s r q v) -
        (1 - (2 : ℂ) • (F*Fᴴ))) = 0 := by
  let Q := finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v)
  let E := sharedInput s r q
  let F := Q*E
  let Z := sharedZeroReflectionMatrix s r q
  have hQ : Q*Qᴴ = 1 := Unitary.mul_star_self_of_mem (sharedPreparation_resources s r q v).2.1
  have ht : Q*(1-(2 : ℂ) • (E*Eᴴ))*Qᴴ = 1-(2 : ℂ) • (F*Fᴴ) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [hQ]
    congr 1
    simp only [F, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hr : finiteCodeWordMatrix (sharedWidth s r q) (sharedReflectionWord s r q v) = Q*Z*Qᴴ :=
    sharedReflectionWord_matrix s r q v
  have he : finiteCodeWordMatrix (sharedWidth s r q) (sharedReflectionWord s r q v) -
      (1-(2 : ℂ) • (F*Fᴴ)) = Q*(Z-(1-(2 : ℂ) • (E*Eᴴ)))*Qᴴ := by
    rw [hr, ← ht]
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  have hz : workColumns (sharedReflectFlag s r q) (sharedFreshWork s r q)
      (Z-(1-(2 : ℂ) • (E*Eᴴ))) = 0 := by
    ext y x
    change Z y x.val - (1-(2 : ℂ) • (E*Eᴴ) : Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ) y x.val = 0
    exact sub_eq_zero.mpr (sharedZeroReflection_projector_entry s r q x.val y x.property)
  change workColumns _ _ (_-(1-(2 : ℂ) • (F*Fᴴ))) = 0
  rw [he, workColumns_mul_right _ _ _ _ (sharedPreparation_adjoint_preservesFresh s r q v),
    workColumns_mul_left, hz]
  simp

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
