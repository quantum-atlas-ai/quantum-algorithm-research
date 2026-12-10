import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedAction
import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicCompilerLevel
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # A whole actual prefix level splits the physical mass frontier

Each slot is the original `prefixRequest`, so zero-mass skips are retained.
The proof uses disjoint high-prefix selection on both physical children.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Matrix
open scoped Classical

noncomputable def sharedScheduleIdeal (s r q : ℕ) : List (ℕ × ℕ × ℚ) →
    Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ
  | [] => 1
  | (bit,pref,p)::rs => sharedScheduleIdeal s r q rs * sharedNodeIdeal s r q bit pref
      (realRotation (Real.sqrt (1-(p : ℝ))) (Real.sqrt (p : ℝ)))

def sharedLevelRequests (v : List ℚ) (bit : ℕ) (ps : List ℕ) :
    List (ℕ × ℕ × ℚ) :=
  ps.filterMap (fun pref => (prefixRequest (directionMass v) bit pref).map (fun p =>
    (bit,pref,p)))

theorem sharedLevel_cons (v : List ℚ) (s r q bit pref : ℕ) (ps : List ℕ) :
    sharedScheduleIdeal s r q
      (sharedLevelRequests v bit (pref::ps)) =
    sharedScheduleIdeal s r q
      (sharedLevelRequests v bit ps) * sharedPrefixIdeal v s r q bit pref := by
  cases h : prefixRequest (directionMass v) bit pref <;>
    simp [sharedLevelRequests, h, sharedPrefixIdeal, sharedScheduleIdeal]

theorem sharedPrefixIdeal_inactive (v : List ℚ) (s r q outer bit pref value : ℕ)
    (hb : bit < r) (hv : value < 2^r)
    (hp : pref < 2^(r-(bit+1))) (hne : value >>> (bit+1) ≠ pref) :
    ApplyGate (sharedPrefixIdeal v s r q bit pref) (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer value)) =
      Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer value) := by
  cases h : prefixRequest (directionMass v) bit pref with
  | none => simp [sharedPrefixIdeal, h]
  | some p =>
    simp only [sharedPrefixIdeal, h]
    rw [sharedNodeIdeal_action s r q bit pref outer value hb hv hp, if_neg hne]

theorem sharedLevel_inactive (v : List ℚ) (s r q outer bit value : ℕ) (ps : List ℕ)
    (hb : bit < r) (hv : value < 2^r)
    (hp : ∀ p ∈ ps, p < 2^(r-(bit+1)))
    (hne : ∀ p ∈ ps, value >>> (bit+1) ≠ p) :
    ApplyGate (sharedScheduleIdeal s r q
      (sharedLevelRequests v bit ps)) (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer value)) =
      Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer value) := by
  induction ps with
  | nil => simp [sharedLevelRequests, sharedScheduleIdeal]
  | cons p ps ih =>
    rw [sharedLevel_cons, applyGate_mul,
      sharedPrefixIdeal_inactive v s r q outer bit p value hb hv (hp p (by simp)) (hne p (by simp))]
    exact ih (fun p hm => hp p (by simp [hm])) (fun p hm => hne p (by simp [hm]))

/-- A complete duplicate-free level acts correctly on each weighted parent.
Requests before and after the matching slot fix both children. -/
theorem sharedLevel_mass (v : List ℚ) (s r q outer bit current : ℕ) (ps : List ℕ) (hb : bit < r)
    (hd : ps.Nodup) (hp : ∀ p ∈ ps, p < 2^(r-(bit+1))) (hc : current ∈ ps) :
    ApplyGate (sharedScheduleIdeal s r q
      (sharedLevelRequests v bit ps))
      (((Real.sqrt (prefixMass (directionMass v) (bit+1) current : ℝ) / Real.sqrt (directionNormSq v : ℝ) : ℝ) : ℂ) •
        Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer (current <<< (bit+1)))) =
      ((Real.sqrt (prefixMass (directionMass v) bit (2*current) : ℝ) / Real.sqrt (directionNormSq v : ℝ) : ℝ) : ℂ) •
        Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer (Nat.bit false current <<< bit)) +
      ((Real.sqrt (prefixMass (directionMass v) bit (2*current+1) : ℝ) / Real.sqrt (directionNormSq v : ℝ) : ℝ) : ℂ) •
        Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer (Nat.bit true current <<< bit)) := by
  induction ps with
  | nil => simp at hc
  | cons p ps ih =>
    have hcur := hp current hc
    rw [sharedLevel_cons, applyGate_mul]
    by_cases he : p = current
    · subst p
      rw [sharedPrefixIdeal_mass v s r q outer bit current hb hcur]
      simp only [reflectionApplyGate_add, reflectionApplyGate_smul]
      have hinactive (b : Bool) := sharedLevel_inactive v s r q outer bit
        (Nat.bit b current <<< bit) ps hb (childOutput_bound r bit current hb hcur b)
        (fun t ht => hp t (by simp [ht]))
        (by intro t ht; rw [childOutput_high]; intro he; subst t; exact hd.notMem ht)
      rw [hinactive false, hinactive true]
    · have hfix := sharedPrefixIdeal_inactive v s r q outer bit p
        (current <<< (bit+1)) hb (prefixOutput_bound r bit current hb hcur)
        (hp p (by simp)) (by
          have hs : current <<< (bit+1) >>> (bit+1) = current := by
            simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
          rw [hs]
          exact fun h => he h.symm)
      rw [reflectionApplyGate_smul, hfix]
      exact ih hd.of_cons (fun t ht => hp t (by simp [ht])) (List.mem_of_ne_of_mem (Ne.symm he) hc)

noncomputable def sharedFrontier (v : List ℚ) (s r q outer k : ℕ) :
    Qatlib.Foundations.PureStateMath.QState (Reg (sharedWidth s r q)) :=
  ∑ pref ∈ Finset.range (2^(r-k)),
    ((Real.sqrt (prefixMass (directionMass v) k pref : ℝ) / Real.sqrt (directionNormSq v : ℝ) : ℝ) : ℂ) • Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer (pref <<< k))

private theorem sum_pairs {V : Type*} [AddCommMonoid V] (f : ℕ → V) (m : ℕ) :
    (∑ i ∈ Finset.range (2*m), f i) = ∑ i ∈ Finset.range m, (f (2*i)+f (2*i+1)) := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.mul_add, Finset.sum_range_succ, ih, add_assoc]

private theorem applyGate_sum_range {I : Type*} [Fintype I] (M : Matrix I I ℂ)
    (f : ℕ → Qatlib.Foundations.PureStateMath.QState I) (m : ℕ) :
    ApplyGate M (∑ i ∈ Finset.range m, f i) = ∑ i ∈ Finset.range m, ApplyGate M (f i) := by
  simp only [ApplyGate, Matrix.mulVec_sum]

/-- One actual complete MSB-prefix level transforms the entire full physical
frontier, with no normalization or output-state certificate assumption. -/
theorem sharedLevel_frontier (v : List ℚ) (s r q outer bit : ℕ) (hb : bit < r) :
    ApplyGate (sharedScheduleIdeal s r q
      (sharedLevelRequests v bit (List.range (2^(r-(bit+1))))))
      (sharedFrontier v s r q outer (bit+1)) = sharedFrontier v s r q outer bit := by
  rw [sharedFrontier, applyGate_sum_range]
  have he : 2^(r-bit) = 2*(2^(r-(bit+1))) := by
    have hs : r-bit = (r-(bit+1))+1 := by omega
    rw [hs, pow_succ, Nat.mul_comm]
  rw [sharedFrontier, he, sum_pairs]
  apply Finset.sum_congr rfl
  intro pref hp
  simpa only [Nat.bit_false, Nat.bit_true] using
    sharedLevel_mass v s r q outer bit pref _ hb List.nodup_range
      (fun p hm => List.mem_range.mp hm) (List.mem_range.mpr (Finset.mem_range.mp hp))

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
