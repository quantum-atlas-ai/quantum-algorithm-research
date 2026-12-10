import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedLevel
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # The shared tree ideal prepares its normalized physical frontier

Levels are the original source list in its original order. The root uses
the raw signed direction's squared norm; leaves retain all physical bits.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Matrix
open scoped Classical

def sharedTreeLevels (v : List ℚ) (r : ℕ) (levels : List ℕ) :
    List (ℕ × ℕ × ℚ) :=
  levels.flatMap (fun level =>
    sharedLevelRequests v (r-level-1) (List.range (2^level)))

theorem sharedTreeSchedule_levels (v : List ℚ) (r : ℕ) :
    rowPrefixSchedule (directionMass v) r = sharedTreeLevels v r (List.range r) := by
  rfl

theorem sharedScheduleIdeal_append (s r q : ℕ) (rs ts : List (ℕ × ℕ × ℚ)) :
    sharedScheduleIdeal s r q (rs++ts) = sharedScheduleIdeal s r q ts * sharedScheduleIdeal s r q rs := by
  induction rs with
  | nil => simp [sharedScheduleIdeal]
  | cons r rs ih => simp [sharedScheduleIdeal, ih, Matrix.mul_assoc]

theorem sharedTreeLevels_frontier (v : List ℚ) (s r q outer start len : ℕ) (hlen : start+len ≤ r) :
    ApplyGate (sharedScheduleIdeal s r q
      (sharedTreeLevels v r (List.range' start len))) (sharedFrontier v s r q outer (r-start)) =
      sharedFrontier v s r q outer (r-(start+len)) := by
  induction len generalizing start with
  | zero => simp [sharedTreeLevels, sharedScheduleIdeal]
  | succ len ih =>
    have hb : r-start-1 < r := by omega
    have hw : r-(r-start-1+1) = start := by omega
    have hi : r-start-1+1 = r-start := by omega
    have ho : r-start-1 = r-(start+1) := by omega
    have hstep0 := sharedLevel_frontier v s r q outer (r-start-1) hb
    rw [hw,hi] at hstep0
    have hstep : ApplyGate (sharedScheduleIdeal s r q
        (sharedLevelRequests v (r-start-1) (List.range (2^start))))
        (sharedFrontier v s r q outer (r-start)) = sharedFrontier v s r q outer (r-(start+1)) := by
      exact hstep0.trans (congrArg (sharedFrontier v s r q outer) ho)
    simp only [List.range'_succ, sharedTreeLevels, List.flatMap_cons]
    rw [sharedScheduleIdeal_append, applyGate_mul, hstep]
    have ht := ih (start+1) (by omega)
    simpa only [Nat.add_assoc, Nat.add_comm 1 len,sharedTreeLevels] using ht

theorem sharedFrontier_root (v : List ℚ) (s r q outer : ℕ)
    (hs : v.length ≤ 2^r) (hv : ∃ x ∈ v, x ≠ 0) :
    sharedFrontier v s r q outer r = Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer 0) := by
  rw [sharedFrontier, Nat.sub_self, pow_zero, Finset.sum_range_one, direction_root_amplitude v r hs hv]
  simp

theorem sharedTreeIdeal_prepares (v : List ℚ) (s r q outer : ℕ) (hs : v.length ≤ 2^r) (hv : ∃ x ∈ v, x ≠ 0) :
    ApplyGate (sharedScheduleIdeal s r q
      (rowPrefixSchedule (directionMass v) r)) (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer 0)) =
      sharedFrontier v s r q outer 0 := by
  have h := sharedTreeLevels_frontier v s r q outer 0 r (by omega)
  rw [← sharedFrontier_root v s r q outer hs hv]
  simpa [sharedTreeSchedule_levels, List.range_eq_range'] using h

theorem sharedFrontier_leaf (v : List ℚ) (s r q outer : ℕ) :
    sharedFrontier v s r q outer 0 = ∑ x ∈ Finset.range (2^r),
      ((Real.sqrt (((directionMass v)[x]?.getD 0 : ℚ) : ℝ) / Real.sqrt (directionNormSq v : ℝ) : ℝ) : ℂ) • Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer x) := by
  simp [sharedFrontier, prefixMass_leaf]

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
