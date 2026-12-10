import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedSigns
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Signed normalized output of the shared tree's explicit ideal comparison

Only the rotations in the emitted schedule are idealized. The suffix is
the actual paid finite word, and every physical output bit is retained.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord Matrix
open scoped Classical

noncomputable def sharedSignedIdeal (v : List ℚ) (s r q : ℕ) :
    Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ :=
  finiteCodeWordMatrix (sharedWidth s r q) (sharedLower
    (sharedSignsNative v (sharedSystem s r q) (sharedPrefix s r q) (sharedWork s r q))) *
      sharedScheduleIdeal s r q (rowPrefixSchedule (directionMass v) r)

theorem sharedSigns_frontier (v : List ℚ) (s r q outer : ℕ) (hs : v.length ≤ 2^r) :
    ApplyGate (finiteCodeWordMatrix (sharedWidth s r q) (sharedLower
      (sharedSignsNative v (sharedSystem s r q) (sharedPrefix s r q) (sharedWork s r q))))
      (sharedFrontier v s r q outer 0) =
      ∑ j ∈ Finset.range (2^r),
        (((v[j]?.getD 0 : ℚ) : ℝ) / Real.sqrt (directionNormSq v : ℝ) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer j) := by
  rw [sharedFrontier_leaf]
  simp only [ApplyGate, Matrix.mulVec_sum, Matrix.mulVec_smul]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hm : (directionMass v)[j]?.getD 0 = (v[j]?.getD 0)*(v[j]?.getD 0) := by
    cases h : v[j]? <;> simp [directionMass, List.getElem?_map, h]
  rw [show (finiteCodeWordMatrix (sharedWidth s r q) (sharedLower
      (sharedSignsNative v (sharedSystem s r q) (sharedPrefix s r q) (sharedWork s r q)))).mulVec
      (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer j)) = _ from sharedSigns_action v s r q outer j hs hj',
    hm, smul_smul]
  have hc := congrArg Complex.ofReal (direction_signed_amplitude v (v[j]?.getD 0))
  simp only [Complex.ofReal_mul] at hc
  apply congrArg (fun z : ℂ => z • Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer j))
  rw [mul_comm]
  by_cases h : v[j]?.getD 0 < 0 <;> simpa [h] using hc

/-- The literal MSB schedule's explicit ideal comparison, followed by the
actual sign suffix, prepares v/sqrt(T). No output certificate is an input. -/
theorem sharedSignedIdeal_prepares (v : List ℚ) (s r q outer : ℕ)
    (hs : v.length ≤ 2^r) (hv : ∃ x ∈ v, x ≠ 0) :
    ApplyGate (sharedSignedIdeal v s r q) (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer 0)) =
      ∑ j ∈ Finset.range (2^r),
        (((v[j]?.getD 0 : ℚ) : ℝ) / Real.sqrt (directionNormSq v : ℝ) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer j) := by
  rw [sharedSignedIdeal, applyGate_mul, sharedTreeIdeal_prepares v s r q outer hs hv,
    sharedSigns_frontier v s r q outer hs]

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
