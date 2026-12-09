import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedMultiReflection
import QuantumAlgorithmResearch.CouplingCPCharacterization.RationalCompletionCheck
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.RationalLDL
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Shared-register multi-reflection endpoint for compiled rational completion blocks

This module connects the multi-reflection sequence on the shared physical register
(`SharedMultiReflection`) to the classical rational Householder completion blocks
and `emittedProduct` (`RationalCompletionReference`, `RationalPlanReplay`,
`RationalCompletionCheck`):

1. Single rational direction reflection `sharedDirectionReflectionMatrix s r q (rationalBlockDirection r d)`
   acts on logical system basis kets `Ket (sharedRegister s r q a.val j.val)` with the exact
   real Householder matrix entries `referenceHouseholder (fun i => (d.get i : ℝ)) k j`.
2. Outer-flag-controlled reflection `sharedFlagControlledReflectionMatrix s r q (rationalBlockDirection r d)`
   acts as `referenceHouseholder` on the `sharedOuterFlag s r q = true` sector and fixes every
   basis ket in the `sharedOuterFlag s r q = false` sector.
3. For any safe rational direction list `dirs : List (Vector ℚ (2 ^ r))`, the ideal
   multi-reflection sequence `sharedFlagControlledReflectionSeqMatrix s r q (rationalBlockDirections r dirs)`
   fixes basis kets on `sharedOuterFlag s r q = false` and acts on `sharedOuterFlag s r q = true`
   with the exact matrix entries `emittedProduct dirs 1 k j`.
4. Combining `compileCheckedBlock_endpoint` with `sharedRationalDirections_endpoint` yields the
   complete single-state compiled shared-register block theorem `sharedCompiledBlock_endpoint`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

set_option autoImplicit false
set_option maxHeartbeats 3000000

open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator Kronecker

/-! ## Part 1: Single Rational Block Direction Helpers -/

/-- Convert a single `Vector ℚ (2 ^ r)` Householder direction from `RationalLDL`
into the `List ℚ` input consumed by `sharedDirectionReflectionMatrix` and
`sharedOuterReflectionWord`. -/
abbrev rationalBlockDirection (r : ℕ) (d : Vector ℚ (2 ^ r)) : List ℚ :=
  d.toList

@[simp] theorem rationalBlockDirection_length (r : ℕ) (d : Vector ℚ (2 ^ r)) :
    (rationalBlockDirection r d).length = 2 ^ r :=
  vector_toList_length d

theorem rationalBlockDirection_length_le (r : ℕ) (d : Vector ℚ (2 ^ r)) :
    (rationalBlockDirection r d).length ≤ 2 ^ r :=
  vector_toList_length_le d

theorem rationalBlockDirection_getElem (r : ℕ) (d : Vector ℚ (2 ^ r)) (j : Fin (2 ^ r)) :
    (rationalBlockDirection r d)[j.val]'(by rw [rationalBlockDirection_length]; exact j.isLt) =
      d.get j := by
  rcases d with ⟨⟨xs⟩, hlen⟩
  rfl

@[simp] theorem rationalBlockDirection_getElem?_getD (r : ℕ) (d : Vector ℚ (2 ^ r))
    (j : Fin (2 ^ r)) :
    ((rationalBlockDirection r d)[j.val]?.getD 0) = d.get j := by
  have hj : j.val < (rationalBlockDirection r d).length := by
    rw [rationalBlockDirection_length]
    exact j.isLt
  rw [List.getElem?_eq_getElem hj, Option.getD_some, rationalBlockDirection_getElem]

private theorem list_map_sq_sum (xs : List ℚ) :
    (xs.map (fun x => x * x)).sum = ∑ i : Fin xs.length, (xs[i.val]'i.isLt) ^ 2 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Fin.sum_univ_succ, ih]
    simp [pow_two]

/-- The squared norm `directionNormSq d.toList` of any `d : Vector ℚ m` equals
the finite coordinate sum `∑ j : Fin m, (d.get j) ^ 2`. -/
theorem directionNormSq_vector_toList {m : ℕ} (d : Vector ℚ m) :
    directionNormSq d.toList = ∑ j : Fin m, (d.get j) ^ 2 := by
  rcases d with ⟨⟨xs⟩, hlen⟩
  have hxs : xs.length = m := by simpa [Array.size] using hlen
  subst hxs
  simpa [directionNormSq, directionMass, Vector.toList, Vector.get] using list_map_sq_sum xs

@[simp] theorem directionNormSq_rationalBlockDirection (r : ℕ) (d : Vector ℚ (2 ^ r)) :
    directionNormSq (rationalBlockDirection r d) = ∑ j : Fin (2 ^ r), (d.get j) ^ 2 :=
  directionNormSq_vector_toList d

theorem directionNormSq_rationalBlockDirection_cast (r : ℕ) (d : Vector ℚ (2 ^ r)) :
    (directionNormSq (rationalBlockDirection r d) : ℝ) =
      ∑ j : Fin (2 ^ r), (d.get j : ℝ) ^ 2 := by
  rw [directionNormSq_rationalBlockDirection]
  push_cast
  rfl

/-- Every safe direction `d : Vector ℚ (2 ^ r)` with `(1 / 2 : ℚ) ≤ ∑ j, (d.get j) ^ 2`
has strictly positive `directionNormSq`. -/
theorem rationalBlockDirection_norm_pos (r : ℕ) (d : Vector ℚ (2 ^ r))
    (hd : (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2) :
    0 < directionNormSq (rationalBlockDirection r d) := by
  rw [directionNormSq_rationalBlockDirection]
  linarith

theorem rationalBlockDirection_exists_ne_zero (r : ℕ) (d : Vector ℚ (2 ^ r))
    (hd : (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2) :
    ∃ x ∈ rationalBlockDirection r d, x ≠ 0 :=
  vector_toList_exists_ne_zero d hd

/-! ## Part 2: Single Rational Direction Basis Action Matches `referenceHouseholder` -/

/-- On logical basis states `Ket (sharedRegister s r q a.val j.val)`, the ideal shared
direction reflection `sharedDirectionReflectionMatrix s r q (rationalBlockDirection r d)`
acts with the exact real Householder coefficients
`referenceHouseholder (fun i => (d.get i : ℝ)) k j`. -/
theorem sharedDirectionReflection_rationalBlockDirection_basis_eq_referenceHouseholder
    (s r q : ℕ) (d : Vector ℚ (2 ^ r))
    (hd : (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2)
    (a : Fin (2 ^ s)) (j : Fin (2 ^ r)) :
    ApplyGate (sharedDirectionReflectionMatrix s r q (rationalBlockDirection r d))
      (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q a.val j.val)) =
      ∑ k : Fin (2 ^ r),
        ((referenceHouseholder (fun i : Fin (2 ^ r) => (d.get i : ℝ)) k j : ℝ) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q a.val k.val) := by
  rw [sharedDirectionReflection_basis_action s r q (rationalBlockDirection r d) a j,
    ← Fin.sum_univ_eq_sum_range]
  have hket :
      Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q a.val j.val) =
        ∑ k : Fin (2 ^ r),
          (((1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) k j : ℝ) : ℂ) •
            Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q a.val k.val) := by
    simp [Matrix.one_apply, apply_ite]
  conv_lhs =>
    enter [1]
    rw [hket]
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_smul, smul_smul, ← sub_smul]
  congr 1
  rw [rationalBlockDirection_getElem?_getD r d j,
    rationalBlockDirection_getElem?_getD r d k]
  have hnorm_pos : (0 : ℝ) < (directionNormSq (rationalBlockDirection r d) : ℝ) := by
    exact_mod_cast rationalBlockDirection_norm_pos r d hd
  have hsqrt_sq :
      Real.sqrt (directionNormSq (rationalBlockDirection r d) : ℝ) *
        Real.sqrt (directionNormSq (rationalBlockDirection r d) : ℝ) =
        ∑ i : Fin (2 ^ r), (d.get i : ℝ) ^ 2 := by
    rw [Real.mul_self_sqrt hnorm_pos.le, directionNormSq_rationalBlockDirection_cast]
  have hreal :
      (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) k j -
        2 * ((d.get j : ℝ) / Real.sqrt (directionNormSq (rationalBlockDirection r d) : ℝ) *
          ((d.get k : ℝ) / Real.sqrt (directionNormSq (rationalBlockDirection r d) : ℝ))) =
        referenceHouseholder (fun i : Fin (2 ^ r) => (d.get i : ℝ)) k j := by
    simp only [referenceHouseholder, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    rw [div_mul_div_comm, hsqrt_sq]
    ring
  rw [← hreal]
  push_cast
  ring

/-! ## Part 3: Outer-Flag-Controlled Single and Multi-Reflection Basis Action -/

theorem sharedRegister_outerFlag_false (s r q outer value : ℕ) :
    sharedRegister s r q outer value (sharedOuterFlag s r q) = false :=
  sharedRegister_aux s r q outer value (sharedOuterFlag s r q)
    (by dsimp [sharedOuterFlag]; unfold sharedPreparedCount; omega)

private theorem ket_update_true_apply {N : ℕ} (w : Fin N) (z y : Reg N) (hz : z w = false) :
    Qatlib.Foundations.PureStateMath.Ket (Function.update z w true) y =
      Qatlib.Foundations.PureStateMath.Ket z (Function.update y w false) * (if y w = true then 1 else 0) := by
  have heq := sharedSplit_eq_iff w y z true hz
  simp only [sharedSplit, Prod.mk.injEq] at heq
  by_cases hy : y w = true
  · by_cases hz' : Function.update y w false = z
    · have h := heq.mp ⟨hz', hy⟩
      simp [Qatlib.Foundations.PureStateMath.Ket, h, hz]
    · have h : y ≠ Function.update z w true := fun he => hz' (heq.mpr he).1
      simp [Qatlib.Foundations.PureStateMath.Ket, h, hz', hy]
  · have h : y ≠ Function.update z w true := fun he => hy (heq.mpr he).2
    simp [Qatlib.Foundations.PureStateMath.Ket, h, hy]

private theorem sharedFlagControlledReflection_apply_update_true
    (s r q : ℕ) (v : List ℚ) (x y : Reg (sharedWidth s r q))
    (hx : x (sharedOuterFlag s r q) = false) :
    ApplyGate (sharedFlagControlledReflectionMatrix s r q v)
      (Qatlib.Foundations.PureStateMath.Ket (Function.update x (sharedOuterFlag s r q) true)) y =
      ApplyGate (sharedDirectionReflectionMatrix s r q v)
        (Qatlib.Foundations.PureStateMath.Ket x) (Function.update y (sharedOuterFlag s r q) false) *
        (if y (sharedOuterFlag s r q) = true then 1 else 0) := by
  rw [native_matrix_ket_entry, native_matrix_ket_entry]
  dsimp only [sharedFlagControlledReflectionMatrix]
  rw [Function.update_self, if_pos rfl, sharedFlagReflectionMatrix, sharedSectorCopy_sandwich]
  simp only [Function.update_self, Function.update_idem]
  rw [show Function.update x (sharedOuterFlag s r q) false = x by
    rw [← hx, Function.update_eq_self]]

/-- Any outer-flag-controlled reflection fixes any computational basis ket whose
`sharedOuterFlag` bit is `false`. -/
theorem sharedFlagControlledReflection_action_false
    (s r q : ℕ) (v : List ℚ) (x : Reg (sharedWidth s r q))
    (hx : x (sharedOuterFlag s r q) = false) :
    ApplyGate (sharedFlagControlledReflectionMatrix s r q v) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket x := by
  funext y
  rw [native_matrix_ket_entry]
  simp [sharedFlagControlledReflectionMatrix, hx, Matrix.one_apply, Qatlib.Foundations.PureStateMath.Ket]

/-- On `sharedOuterFlag s r q = false`, a single outer-flag-controlled reflection
fixes `Ket (Function.update (sharedRegister s r q a.val j.val) (sharedOuterFlag s r q) false)`. -/
theorem sharedFlagControlledReflection_basis_false
    (s r q : ℕ) (v : List ℚ) (a : Fin (2 ^ s)) (j : Fin (2 ^ r)) :
    ApplyGate (sharedFlagControlledReflectionMatrix s r q v)
      (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val j.val) (sharedOuterFlag s r q) false)) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val j.val) (sharedOuterFlag s r q) false) :=
  sharedFlagControlledReflection_action_false s r q v _ (Function.update_self _ _ _)

/-- On `sharedOuterFlag s r q = false`, `sharedFlagControlledReflectionMatrix` for a
rational block direction `d` fixes the basis ket. -/
theorem sharedFlagControlledReflection_rationalBlockDirection_basis_false
    (s r q : ℕ) (d : Vector ℚ (2 ^ r)) (a : Fin (2 ^ s)) (j : Fin (2 ^ r)) :
    ApplyGate (sharedFlagControlledReflectionMatrix s r q (rationalBlockDirection r d))
      (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val j.val) (sharedOuterFlag s r q) false)) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val j.val) (sharedOuterFlag s r q) false) :=
  sharedFlagControlledReflection_basis_false s r q (rationalBlockDirection r d) a j

/-- On `sharedOuterFlag s r q = true`, `sharedFlagControlledReflectionMatrix` for a safe
rational block direction `d` acts on `Ket (Function.update (sharedRegister s r q a.val j.val) (sharedOuterFlag s r q) true)`
with the exact real Householder matrix entries `referenceHouseholder (fun i => (d.get i : ℝ)) k j`. -/
theorem sharedFlagControlledReflection_rationalBlockDirection_basis_true
    (s r q : ℕ) (d : Vector ℚ (2 ^ r))
    (hd : (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2)
    (a : Fin (2 ^ s)) (j : Fin (2 ^ r)) :
    ApplyGate (sharedFlagControlledReflectionMatrix s r q (rationalBlockDirection r d))
      (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val j.val) (sharedOuterFlag s r q) true)) =
      ∑ k : Fin (2 ^ r),
        ((referenceHouseholder (fun i : Fin (2 ^ r) => (d.get i : ℝ)) k j : ℝ) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val k.val) (sharedOuterFlag s r q) true) := by
  funext y
  rw [sharedFlagControlledReflection_apply_update_true s r q (rationalBlockDirection r d)
    (sharedRegister s r q a.val j.val) y (sharedRegister_outerFlag_false s r q a.val j.val),
    sharedDirectionReflection_rationalBlockDirection_basis_eq_referenceHouseholder s r q d hd a j]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
  apply Finset.sum_congr rfl
  intro k _
  rw [← ket_update_true_apply (sharedOuterFlag s r q) (sharedRegister s r q a.val k.val) y
    (sharedRegister_outerFlag_false s r q a.val k.val)]

/-- Any multi-reflection sequence `sharedFlagControlledReflectionSeqMatrix s r q vs`
fixes `Ket (Function.update (sharedRegister s r q a.val j.val) (sharedOuterFlag s r q) false)`. -/
theorem sharedFlagControlledReflectionSeq_basis_false
    (s r q : ℕ) (vs : List (List ℚ)) (a : Fin (2 ^ s)) (j : Fin (2 ^ r)) :
    ApplyGate (sharedFlagControlledReflectionSeqMatrix s r q vs)
      (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val j.val) (sharedOuterFlag s r q) false)) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val j.val) (sharedOuterFlag s r q) false) := by
  induction vs with
  | nil => simp [sharedFlagControlledReflectionSeqMatrix, ApplyGate]
  | cons v vs ih =>
    rw [sharedFlagControlledReflectionSeqMatrix_cons, applyGate_mul,
      sharedFlagControlledReflection_basis_false, ih]

/-! ## Part 4: Multi-Reflection Sequence on `outerFlag = true` Matches `emittedProduct` -/

private theorem applyGate_sum {I : Type*} [Fintype I] [DecidableEq I]
    {α : Type*} (M : Matrix I I ℂ) (s : Finset α) (f : α → Qatlib.Foundations.PureStateMath.QState I) :
    ApplyGate M (∑ x ∈ s, f x) = ∑ x ∈ s, ApplyGate M (f x) := by
  induction s using Finset.induction_on with
  | empty => simp [ApplyGate]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, reflectionApplyGate_add, ih, Finset.sum_insert ha]

/-- Single-step linear action of `sharedFlagControlledReflectionMatrix` on a superposition
of `sharedOuterFlag = true` basis kets weighted by column `j` of a real matrix `U`. -/
theorem sharedFlagControlledReflection_rationalBlockDirection_linear_true
    (s r q : ℕ) (d : Vector ℚ (2 ^ r))
    (hd : (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2)
    (U : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ)
    (a : Fin (2 ^ s)) (j : Fin (2 ^ r)) :
    ApplyGate (sharedFlagControlledReflectionMatrix s r q (rationalBlockDirection r d))
      (∑ m : Fin (2 ^ r),
        ((U m j : ℝ) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val m.val) (sharedOuterFlag s r q) true)) =
      ∑ k : Fin (2 ^ r),
        (((referenceHouseholder (fun i : Fin (2 ^ r) => (d.get i : ℝ)) * U) k j : ℝ) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val k.val) (sharedOuterFlag s r q) true) := by
  rw [applyGate_sum]
  have hstep (m : Fin (2 ^ r)) :
      ApplyGate (sharedFlagControlledReflectionMatrix s r q (rationalBlockDirection r d))
        (((U m j : ℝ) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val m.val) (sharedOuterFlag s r q) true)) =
        ∑ k : Fin (2 ^ r),
          (((referenceHouseholder (fun i : Fin (2 ^ r) => (d.get i : ℝ)) k m * U m j : ℝ) : ℂ) •
            Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val k.val) (sharedOuterFlag s r q) true)) := by
    rw [reflectionApplyGate_smul,
      sharedFlagControlledReflection_rationalBlockDirection_basis_true s r q d hd a m,
      Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_smul]
    congr 1
    push_cast
    ring
  simp_rw [hstep]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_smul]
  congr 1
  simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Accumulator-generalized action of `sharedFlagControlledReflectionSeqMatrix` on a
superposition of `sharedOuterFlag = true` basis kets weighted by column `j` of `U`,
matching `emittedProduct dirs U`. -/
theorem sharedFlagControlledReflectionSeq_rationalBlockDirections_basis_true_aux
    (s r q : ℕ) (dirs : List (Vector ℚ (2 ^ r)))
    (hdirs : ∀ d ∈ dirs, (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2)
    (U : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ)
    (a : Fin (2 ^ s)) (j : Fin (2 ^ r)) :
    ApplyGate (sharedFlagControlledReflectionSeqMatrix s r q (rationalBlockDirections r dirs))
      (∑ k : Fin (2 ^ r),
        ((U k j : ℝ) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val k.val) (sharedOuterFlag s r q) true)) =
      ∑ k : Fin (2 ^ r),
        ((emittedProduct dirs U k j : ℝ) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val k.val) (sharedOuterFlag s r q) true) := by
  induction dirs generalizing U with
  | nil =>
    simp [rationalBlockDirections, emittedProduct, ApplyGate]
  | cons d dirs ih =>
    have hd : (1 / 2 : ℚ) ≤ ∑ i : Fin (2 ^ r), (d.get i) ^ 2 := hdirs d (by simp)
    have htail : ∀ d' ∈ dirs, (1 / 2 : ℚ) ≤ ∑ i : Fin (2 ^ r), (d'.get i) ^ 2 :=
      fun d' hd' => hdirs d' (by simp [hd'])
    rw [rationalBlockDirections_cons, sharedFlagControlledReflectionSeqMatrix_cons,
      applyGate_mul,
      sharedFlagControlledReflection_rationalBlockDirection_linear_true s r q d hd U a j,
      ih htail (referenceHouseholder (fun i : Fin (2 ^ r) => (d.get i : ℝ)) * U)]
    rfl

/-- On `sharedOuterFlag s r q = true`, the ideal multi-reflection sequence
`sharedFlagControlledReflectionSeqMatrix s r q (rationalBlockDirections r dirs)`
maps `Ket (Function.update (sharedRegister s r q a.val j.val) (sharedOuterFlag s r q) true)`
to the superposition with exact amplitudes `emittedProduct dirs 1 k j`. -/
theorem sharedFlagControlledReflectionSeq_rationalBlockDirections_basis_true
    (s r q : ℕ) (dirs : List (Vector ℚ (2 ^ r)))
    (hdirs : ∀ d ∈ dirs, (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2)
    (a : Fin (2 ^ s)) (j : Fin (2 ^ r)) :
    ApplyGate (sharedFlagControlledReflectionSeqMatrix s r q (rationalBlockDirections r dirs))
      (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val j.val) (sharedOuterFlag s r q) true)) =
      ∑ k : Fin (2 ^ r),
        ((emittedProduct dirs 1 k j : ℝ) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val k.val) (sharedOuterFlag s r q) true) := by
  have hket :
      Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val j.val) (sharedOuterFlag s r q) true) =
        ∑ k : Fin (2 ^ r),
          (((1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) k j : ℝ) : ℂ) •
            Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val k.val) (sharedOuterFlag s r q) true) := by
    simp [Matrix.one_apply, apply_ite]
  rw [hket]
  exact sharedFlagControlledReflectionSeq_rationalBlockDirections_basis_true_aux
    s r q dirs hdirs 1 a j

/-! ## Part 5: Complete Compiled Shared-Register Rational Block Endpoint -/

/-- Complete single-state compiled shared-register multi-reflection block theorem
combining `compileCheckedBlock_endpoint`, `sharedRationalDirections_endpoint`,
and the exact `outerFlag = false` / `outerFlag = true` basis actions. -/
theorem sharedCompiledBlock_endpoint
    {R : Type*} [Fintype R] [DecidableEq R]
    {n : ℕ} (S : CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (x : Fin n) (s q : ℕ) (hq : 0 < q) :
    let r := T.registerBits
    ∃ checked : CheckedCompletion (2 ^ r),
      let vs := rationalBlockDirections r checked.block.directions
      compileCheckedBlock T k x = some checked ∧
      compileBlock T x = some checked.block ∧
      replay (2 * T.classicalBits) checked.block.directions (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1) =
        some checked.highTable ∧
      checked.bound = completionCertificate T x checked.block checked.highTable ∧
      0 ≤ checked.bound ∧
      checked.bound ≤ 1 / ((2 ^ (k + 3) : ℕ) : ℚ) ∧
      checked.block.directions.length ≤ 2 * n ∧
      (∀ v, v ∈ checked.block.directions → (1 / 2 : ℚ) ≤ ∑ j, (v.get j) ^ 2) ∧
      (emittedProduct checked.block.directions 1)ᵀ *
        emittedProduct checked.block.directions 1 = 1 ∧
      (∀ a, 0 < P a x → ∀ aD : Fin (2 ^ r), aD.val = a.val → ∀ j,
        ((2 ^ r : ℕ) : ℝ) *
          |emittedProduct checked.block.directions 1 j aD -
            idealVector T.compression (P a x) (2 ^ r) (finProdFinEquiv (a, x)) j| ≤
          (checked.bound : ℝ)) ∧
      finiteWordLegal (sharedWidth s r q) (sharedOuterReflectionSeqWord s r q vs) = true ∧
      finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionSeqWord s r q vs) ∈
        Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
      sharedFlagControlledReflectionSeqMatrix s r q vs ∈
        Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
      QueryCount (finiteCodeCircuit (sharedWidth s r q)
        (sharedOuterReflectionSeqWord s r q vs)) = 0 ∧
      GateCount (finiteCodeCircuit (sharedWidth s r q)
        (sharedOuterReflectionSeqWord s r q vs)) =
        sharedOuterReflectionSeqBill s r q vs ∧
      sharedOuterReflectionSeqBill s r q vs ≤
        (2 * n) * sharedOuterReflectionMaxBill r q ∧
      ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionSeqWord s r q vs) -
          sharedFlagControlledReflectionSeqMatrix s r q vs) *
            sharedFlagFrame s r q) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
        ((2 * n : ℕ) : ℝ) * (4 * (((2 ^ r - 1 : ℕ) : ℝ) * (12 / ((2 ^ q : ℕ) : ℝ)))) ∧
      (∀ (a : Fin (2 ^ s)) (j : Fin (2 ^ r)),
        ApplyGate (sharedFlagControlledReflectionSeqMatrix s r q vs)
          (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val j.val)
            (sharedOuterFlag s r q) false)) =
          Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val j.val)
            (sharedOuterFlag s r q) false)) ∧
      (∀ (a : Fin (2 ^ s)) (j : Fin (2 ^ r)),
        ApplyGate (sharedFlagControlledReflectionSeqMatrix s r q vs)
          (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val j.val)
            (sharedOuterFlag s r q) true)) =
          ∑ m : Fin (2 ^ r),
            ((emittedProduct checked.block.directions 1 m j : ℝ) : ℂ) •
              Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q a.val m.val)
                (sharedOuterFlag s r q) true)) := by
  dsimp only
  obtain ⟨checked, hchk, hblk, hrep, hrew, hb0, hble, hlen, hsafe, horth, hcol⟩ :=
    compileCheckedBlock_endpoint S C P hC hP k T hT x
  have hshared := sharedRationalDirections_endpoint (R := R) s T.registerBits q hq
    checked.block.directions hsafe
  dsimp only at hshared
  rcases hshared with ⟨hleg, hunitW, hunitU, hqcnt, hgcnt, hbill_dir, herr_dir⟩
  have hbill_unif :
      sharedOuterReflectionSeqBill s T.registerBits q
        (rationalBlockDirections T.registerBits checked.block.directions) ≤
        (2 * n) * sharedOuterReflectionMaxBill T.registerBits q :=
    hbill_dir.trans (Nat.mul_le_mul_right _ hlen)
  have herr_unif :
      ‖((finiteCodeWordMatrix (sharedWidth s T.registerBits q)
            (sharedOuterReflectionSeqWord s T.registerBits q
              (rationalBlockDirections T.registerBits checked.block.directions)) -
          sharedFlagControlledReflectionSeqMatrix s T.registerBits q
            (rationalBlockDirections T.registerBits checked.block.directions)) *
            sharedFlagFrame s T.registerBits q) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
        ((2 * n : ℕ) : ℝ) *
          (4 * (((2 ^ T.registerBits - 1 : ℕ) : ℝ) * (12 / ((2 ^ q : ℕ) : ℝ)))) := by
    refine herr_dir.trans ?_
    apply mul_le_mul_of_nonneg_right
    · exact_mod_cast hlen
    · positivity
  refine ⟨checked, hchk, hblk, hrep, hrew, hb0, hble, hlen, hsafe, horth, hcol,
    hleg, hunitW, hunitU, hqcnt, hgcnt, hbill_unif, herr_unif,
    fun a j => sharedFlagControlledReflectionSeq_basis_false s T.registerBits q _ a j,
    fun a j => sharedFlagControlledReflectionSeq_rationalBlockDirections_basis_true
      s T.registerBits q checked.block.directions hsafe a j⟩

export QuantumAlgorithmResearch.CouplingCPCharacterization.General (
  sharedOuterReflectionSeqWord
  sharedOuterReflectionSeqWord_nil
  sharedOuterReflectionSeqWord_cons
  sharedOuterReflectionSeqWord_append
  sharedOuterReflectionSeqBill
  sharedOuterReflectionSeqBill_nil
  sharedOuterReflectionSeqBill_cons
  sharedPreparationMaxBill
  sharedReflectionMaxBill
  sharedOuterReflectionMaxBill
  sharedFlagControlledReflectionSeqMatrix
  sharedFlagControlledReflectionSeqMatrix_nil
  sharedFlagControlledReflectionSeqMatrix_cons
  sharedFlagControlledReflectionSeqMatrix_singleton
  sharedFlagControlledReflectionSeqMatrix_append
  sharedOuterReflectionSeq_legal
  sharedOuterReflectionSeq_unitary
  sharedFlagControlledReflectionSeq_unitary
  sharedOuterReflectionSeqWord_length
  sharedOuterReflectionSeq_queryCount
  sharedOuterReflectionSeqBill_eq
  sharedOuterReflectionBill_le
  sharedOuterReflectionSeqBill_le
  sharedRegister_cleanFresh
  sharedDirectionMatrix_not_clean
  sharedDirectionReflection_preservesFresh
  sharedDirectionReflection_mul_freshColumns
  sharedFlagReflection_intertwine
  sharedFlagControlledFrameMatrix
  sharedFlagControlledReflection_intertwine
  sharedFlagControlledFrameMatrix_isometry
  sharedFlagControlledFrameMatrix_reference_norm
  sharedFlagControlledReflection_error_all
  sharedFlagFrame_hybrid_step
  sharedFlagControlledReflectionSeq_error
  rationalBlockDirections
  rationalBlockDirections_nil
  rationalBlockDirections_cons
  rationalBlockDirections_length
  vector_toList_length
  vector_toList_length_le
  vector_toList_exists_ne_zero
  rationalBlockDirections_valid
  sharedRationalDirections_error
  sharedRationalDirections_error_le_two_pow
  sharedRationalDirections_endpoint
)

end QuantumAlgorithmResearch.CouplingCPCharacterization

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export QuantumAlgorithmResearch.CouplingCPCharacterization (
  rationalBlockDirection
  rationalBlockDirection_length
  rationalBlockDirection_length_le
  rationalBlockDirection_getElem
  rationalBlockDirection_getElem?_getD
  directionNormSq_vector_toList
  directionNormSq_rationalBlockDirection
  directionNormSq_rationalBlockDirection_cast
  rationalBlockDirection_norm_pos
  rationalBlockDirection_exists_ne_zero
  sharedDirectionReflection_rationalBlockDirection_basis_eq_referenceHouseholder
  sharedRegister_outerFlag_false
  sharedFlagControlledReflection_action_false
  sharedFlagControlledReflection_basis_false
  sharedFlagControlledReflection_rationalBlockDirection_basis_false
  sharedFlagControlledReflection_rationalBlockDirection_basis_true
  sharedFlagControlledReflectionSeq_basis_false
  sharedFlagControlledReflection_rationalBlockDirection_linear_true
  sharedFlagControlledReflectionSeq_rationalBlockDirections_basis_true_aux
  sharedFlagControlledReflectionSeq_rationalBlockDirections_basis_true
  sharedCompiledBlock_endpoint
)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic

export QuantumAlgorithmResearch.CouplingCPCharacterization (
  rationalBlockDirection
  rationalBlockDirection_length
  rationalBlockDirection_length_le
  rationalBlockDirection_getElem
  rationalBlockDirection_getElem?_getD
  directionNormSq_vector_toList
  directionNormSq_rationalBlockDirection
  directionNormSq_rationalBlockDirection_cast
  rationalBlockDirection_norm_pos
  rationalBlockDirection_exists_ne_zero
  sharedDirectionReflection_rationalBlockDirection_basis_eq_referenceHouseholder
  sharedRegister_outerFlag_false
  sharedFlagControlledReflection_action_false
  sharedFlagControlledReflection_basis_false
  sharedFlagControlledReflection_rationalBlockDirection_basis_false
  sharedFlagControlledReflection_rationalBlockDirection_basis_true
  sharedFlagControlledReflectionSeq_basis_false
  sharedFlagControlledReflection_rationalBlockDirection_linear_true
  sharedFlagControlledReflectionSeq_rationalBlockDirections_basis_true_aux
  sharedFlagControlledReflectionSeq_rationalBlockDirections_basis_true
  sharedCompiledBlock_endpoint
)

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
