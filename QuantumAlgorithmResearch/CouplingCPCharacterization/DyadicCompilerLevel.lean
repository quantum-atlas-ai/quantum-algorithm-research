import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicCompilerAction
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

def compilerLevelRequests (row : List ℚ) (s q a bit : ℕ) (ps : List ℕ) :
    List (RowRotationRequest (compilerWidth s q)) :=
  ps.filterMap (fun pref => (prefixRequest row bit pref).map (fun p =>
    ⟨p, compilerOutput s q bit, compilerOld s q ++ compilerHigh s q bit,
      rowPrefixPattern a pref s⟩))

theorem compilerLevel_cons (row : List ℚ) (s q a bit pref : ℕ) (ps : List ℕ) :
    rowScheduleIdeal (compilerControl s q) (compilerWork s q)
      (compilerLevelRequests row s q a bit (pref::ps)) =
    rowScheduleIdeal (compilerControl s q) (compilerWork s q)
      (compilerLevelRequests row s q a bit ps) * compilerPrefixIdeal row s q a bit pref := by
  cases h : prefixRequest row bit pref <;>
    simp [compilerLevelRequests, h, compilerPrefixIdeal, rowScheduleIdeal]

theorem compilerPrefixIdeal_inactive (row : List ℚ) (s q a bit pref old v : ℕ)
    (hb : bit < s) (ha : a < 2^s) (ho : old < 2^s) (hv : v < 2^s)
    (hp : pref < 2^(s-(bit+1))) (hne : ¬(old = a ∧ v >>> (bit+1) = pref)) :
    ApplyGate (compilerPrefixIdeal row s q a bit pref) (Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q old v)) =
      Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q old v) := by
  cases h : prefixRequest row bit pref with
  | none => simp [compilerPrefixIdeal, h]
  | some p =>
    simp only [compilerPrefixIdeal, h]
    change ApplyGate (patternIdealMatrix _ _ _ _ _ _) _ = _
    rw [compilerPatternIdeal_action s q bit a pref old v hb ha ho hv hp, if_neg hne]

theorem compilerLevel_inactive (row : List ℚ) (s q a bit old v : ℕ) (ps : List ℕ)
    (hb : bit < s) (ha : a < 2^s) (ho : old < 2^s) (hv : v < 2^s)
    (hp : ∀ p ∈ ps, p < 2^(s-(bit+1)))
    (hne : ∀ p ∈ ps, ¬(old = a ∧ v >>> (bit+1) = p)) :
    ApplyGate (rowScheduleIdeal (compilerControl s q) (compilerWork s q)
      (compilerLevelRequests row s q a bit ps)) (Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q old v)) =
      Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q old v) := by
  induction ps with
  | nil => simp [compilerLevelRequests, rowScheduleIdeal]
  | cons p ps ih =>
    rw [compilerLevel_cons, applyGate_mul,
      compilerPrefixIdeal_inactive row s q a bit p old v hb ha ho hv (hp p (by simp)) (hne p (by simp))]
    exact ih (fun p hm => hp p (by simp [hm])) (fun p hm => hne p (by simp [hm]))

theorem childOutput_high (bit current : ℕ) (b : Bool) :
    (Nat.bit b current <<< bit) >>> (bit+1) = current := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  have he : bit+1+i-bit = i+1 := by omega
  simp [he, Nat.testBit_bit_succ, show bit+1+i ≥ bit by omega]

theorem childOutput_bound (s bit current : ℕ) (hb : bit < s)
    (hc : current < 2^(s-(bit+1))) (b : Bool) : Nat.bit b current <<< bit < 2^s := by
  have he : s-bit = (s-(bit+1))+1 := by omega
  have hbit : Nat.bit b current < 2^(s-bit) := by
    rw [he, pow_succ]
    cases b <;> simp only [Nat.bit_false, Nat.bit_true] <;> omega
  rw [Nat.shiftLeft_eq]
  calc
    _ < 2^(s-bit)*2^bit := Nat.mul_lt_mul_of_pos_right hbit (pow_pos (by decide) _)
    _ = 2^s := by rw [← pow_add]; congr 1; omega

/-- A complete duplicate-free level acts correctly on each weighted parent.
Requests before and after the matching slot fix both children. -/
theorem compilerLevel_mass (row : List ℚ) (hn : ∀ z ∈ row, 0 ≤ z)
    (s q a bit current : ℕ) (ps : List ℕ) (hb : bit < s) (ha : a < 2^s)
    (hd : ps.Nodup) (hp : ∀ p ∈ ps, p < 2^(s-(bit+1))) (hc : current ∈ ps) :
    ApplyGate (rowScheduleIdeal (compilerControl s q) (compilerWork s q)
      (compilerLevelRequests row s q a bit ps))
      ((Real.sqrt (prefixMass row (bit+1) current : ℝ) : ℂ) •
        Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q a (current <<< (bit+1)))) =
      (Real.sqrt (prefixMass row bit (2*current) : ℝ) : ℂ) •
        Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q a (Nat.bit false current <<< bit)) +
      (Real.sqrt (prefixMass row bit (2*current+1) : ℝ) : ℂ) •
        Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q a (Nat.bit true current <<< bit)) := by
  induction ps with
  | nil => simp at hc
  | cons p ps ih =>
    have hcur := hp current hc
    rw [compilerLevel_cons, applyGate_mul]
    by_cases he : p = current
    · subst p
      rw [compilerPrefixIdeal_mass row hn s q a bit current hb ha hcur]
      simp only [reflectionApplyGate_add, reflectionApplyGate_smul]
      have hinactive (b : Bool) := compilerLevel_inactive row s q a bit a
        (Nat.bit b current <<< bit) ps hb ha ha (childOutput_bound s bit current hb hcur b)
        (fun t ht => hp t (by simp [ht]))
        (by intro t ht; rw [childOutput_high]; rintro ⟨_,rfl⟩; exact hd.notMem ht)
      rw [hinactive false, hinactive true]
    · have hfix := compilerPrefixIdeal_inactive row s q a bit p a
        (current <<< (bit+1)) hb ha ha (prefixOutput_bound s bit current hb hcur)
        (hp p (by simp)) (by
          have hs : current <<< (bit+1) >>> (bit+1) = current := by
            simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
          rw [hs]
          exact fun h => he h.2.symm)
      rw [reflectionApplyGate_smul, hfix]
      exact ih hd.of_cons (fun t ht => hp t (by simp [ht])) (List.mem_of_ne_of_mem (Ne.symm he) hc)

noncomputable def compilerFrontier (row : List ℚ) (s q a k : ℕ) :
    Qatlib.Foundations.PureStateMath.QState (Reg (compilerWidth s q)) :=
  ∑ pref ∈ Finset.range (2^(s-k)),
    (Real.sqrt (prefixMass row k pref : ℝ) : ℂ) • Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q a (pref <<< k))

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
theorem compilerLevel_frontier (row : List ℚ) (hn : ∀ z ∈ row, 0 ≤ z)
    (s q a bit : ℕ) (hb : bit < s) (ha : a < 2^s) :
    ApplyGate (rowScheduleIdeal (compilerControl s q) (compilerWork s q)
      (compilerLevelRequests row s q a bit (List.range (2^(s-(bit+1))))))
      (compilerFrontier row s q a (bit+1)) = compilerFrontier row s q a bit := by
  rw [compilerFrontier, applyGate_sum_range]
  have he : 2^(s-bit) = 2*(2^(s-(bit+1))) := by
    have hs : s-bit = (s-(bit+1))+1 := by omega
    rw [hs, pow_succ, Nat.mul_comm]
  rw [compilerFrontier, he, sum_pairs]
  apply Finset.sum_congr rfl
  intro pref hp
  simpa only [Nat.bit_false, Nat.bit_true] using
    compilerLevel_mass row hn s q a bit pref _ hb ha List.nodup_range
      (fun p hm => List.mem_range.mp hm) (List.mem_range.mpr (Finset.mem_range.mp hp))

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
