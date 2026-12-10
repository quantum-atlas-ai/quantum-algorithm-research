import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedHouseholder
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Strict actual reflection, full prepared zero test and fresh suffix.
Internal preparation auxiliaries are unrestricted inputs to this bound. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace Tests.CouplingCPSharedReflectionError
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped Classical Matrix.Norms.L2Operator Kronecker

example {R : Type*} [Fintype R] [DecidableEq R] (s r q : ℕ) (hq : 2 ≤ q)
    (v : List ℚ) (hs : v.length ≤ 2^r) (hv : ∃ x ∈ v, x ≠ 0) :
    finiteWordLegal (sharedWidth s r q) (sharedReflectionWord s r q v) = true ∧
    finiteCodeWordMatrix (sharedWidth s r q) (sharedReflectionWord s r q v) ∈
      Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    QueryCount (finiteCodeCircuit (sharedWidth s r q) (sharedReflectionWord s r q v)) = 0 ∧
    GateCount (finiteCodeCircuit (sharedWidth s r q) (sharedReflectionWord s r q v)) =
      2*sharedPreparationBill s r q v+4*sharedPreparedCount r q+2*mcxCost (sharedPreparedCount r q)+4 ∧
    PreservesWork (sharedReflectFlag s r q) (sharedFreshWork s r q)
      (finiteCodeWordMatrix (sharedWidth s r q) (sharedReflectionWord s r q v)) ∧
    sharedDirectionReflectionMatrix s r q v ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    ‖workColumns (sharedReflectFlag s r q) (sharedFreshWork s r q)
      (finiteCodeWordMatrix (sharedWidth s r q) (sharedReflectionWord s r q v) -
        sharedDirectionReflectionMatrix s r q v) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
      4*(((2^r-1 : ℕ) : ℝ)*(12/((2^q : ℕ) : ℝ))) :=
  sharedReflection_direction_endpoint s r q hq v hs hv

-- The target is the computed physical signed projector, not a supplied
-- ideal matrix or a certificate promising correct reflection output.
example (s r q : ℕ) (v : List ℚ) : sharedDirectionReflectionMatrix s r q v =
    1-(2 : ℂ) • (sharedDirectionMatrix s r q v * (sharedDirectionMatrix s r q v)ᴴ) := rfl

example (s r q : ℕ) (v : List ℚ) :
    SharedWithin (sharedPrepared s r q)
      (sharedPreparationNative v (sharedSystem s r q) (sharedLabel s r q) (sharedLocal s r q)
        (sharedPrefix s r q) (sharedExtra s r q) (sharedWork s r q)) := sharedPreparation_within s r q v

example (s r q : ℕ) (v : List ℚ) :
    PreservesWork (sharedReflectFlag s r q) (sharedFreshWork s r q)
      (finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v)) ∧
    PreservesWork (sharedReflectFlag s r q) (sharedFreshWork s r q)
      (finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v))ᴴ :=
  ⟨sharedPreparation_preservesFresh s r q v,sharedPreparation_adjoint_preservesFresh s r q v⟩

example (s r q : ℕ) (x : Reg (sharedWidth s r q)) :
    CleanWorkFrame (sharedReflectFlag s r q) (sharedFreshWork s r q) x ↔
      ∀ w, s+sharedPreparedCount r q ≤ w.val → x w = false := sharedFresh_clean_iff s r q x

example (s r q : ℕ) :
    workColumns (sharedReflectFlag s r q) (sharedFreshWork s r q) (sharedZeroReflectionMatrix s r q) =
      workColumns (sharedReflectFlag s r q) (sharedFreshWork s r q)
        (1-(2 : ℂ) • (sharedInput s r q * (sharedInput s r q)ᴴ)) := sharedZeroReflection_columns s r q

example (s r q : ℕ) (v : List ℚ) (a : Fin (2^s)) (j : Fin (2^r)) :
    ApplyGate (sharedDirectionReflectionMatrix s r q v) (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q a.val j.val)) =
      Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q a.val j.val) - (2 : ℂ) •
        ((((v[j.val]?.getD 0 : ℚ) : ℝ) / Real.sqrt (directionNormSq v : ℝ) : ℂ) •
          (∑ k ∈ Finset.range (2^r),
            (((v[k]?.getD 0 : ℚ) : ℝ) / Real.sqrt (directionNormSq v : ℝ) : ℂ) •
              Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q a.val k))) := sharedDirectionReflection_basis_action s r q v a j

-- This is the actual shifted layout's complete fresh suffix. All eleven
-- prepared wires [2,13), including its internal auxiliaries, are excluded.
example : (sharedReflectFlag 2 3 2).val = 13 ∧
    (sharedFreshWork 2 3 2).map Fin.val = [14,15,16,17,18,19,20,21,22,23,24] := by decide +kernel

-- Global minus in preparation cancels in the singleton reflection.
example {R : Type*} [Fintype R] [DecidableEq R] (s q : ℕ) (hq : 2 ≤ q) :
    ‖workColumns (sharedReflectFlag s 0 q) (sharedFreshWork s 0 q)
      (finiteCodeWordMatrix (sharedWidth s 0 q) (sharedReflectionWord s 0 q [-2]) -
        sharedDirectionReflectionMatrix s 0 q [-2]) ⊗ₖ (1 : Matrix R R ℂ)‖ = 0 := by
  have h := sharedReflection_direction_error (R := R) s 0 q hq [-2] (by norm_num)
    (by exact ⟨-2, by simp, by norm_num⟩)
  apply le_antisymm _ (norm_nonneg _)
  simpa using h

example (s r q : ℕ) (hq : 2 ≤ q) (v : List ℚ) (hs : v.length ≤ 2^r) (hv : ∃ x ∈ v, x ≠ 0) :
    ‖workColumns (sharedReflectFlag s r q) (sharedFreshWork s r q)
      (finiteCodeWordMatrix (sharedWidth s r q) (sharedReflectionWord s r q v) -
        sharedDirectionReflectionMatrix s r q v) ⊗ₖ (1 : Matrix Empty Empty ℂ)‖ ≤
      4*(((2^r-1 : ℕ) : ℝ)*(12/((2^q : ℕ) : ℝ))) := sharedReflection_direction_error s r q hq v hs hv

end Tests.CouplingCPSharedReflectionError
