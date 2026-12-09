import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicCompilerLevel
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # The actual MSB row word prepares its full physical mass frontier

Levels are the original source list in its original order. The root uses
the input row's normalization; leaves keep padding and all auxiliary bits.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Matrix
open scoped Classical

def compilerRowRequests (row : List ℚ) (s q a : ℕ) :
    List (RowRotationRequest (compilerWidth s q)) :=
  (rowPrefixSchedule row s).map (fun (bit,pref,p) =>
    ⟨p, compilerOutput s q bit, compilerOld s q ++ compilerHigh s q bit,
      rowPrefixPattern a pref s⟩)

def compilerRowLevels (row : List ℚ) (s q a : ℕ) (levels : List ℕ) :
    List (RowRotationRequest (compilerWidth s q)) :=
  levels.flatMap (fun level =>
    compilerLevelRequests row s q a (s-level-1) (List.range (2^level)))

theorem compilerRowRequests_levels (row : List ℚ) (s q a : ℕ) :
    compilerRowRequests row s q a = compilerRowLevels row s q a (List.range s) := by
  simp [compilerRowRequests, compilerRowLevels, rowPrefixSchedule, compilerLevelRequests,
    List.map_flatMap, List.map_filterMap, Option.map_map, Function.comp_def]

theorem rowScheduleIdeal_append {N : ℕ} (c : Fin N) (ws : List (Fin N))
    (rs ts : List (RowRotationRequest N)) :
    rowScheduleIdeal c ws (rs++ts) = rowScheduleIdeal c ws ts * rowScheduleIdeal c ws rs := by
  induction rs with
  | nil => simp [rowScheduleIdeal]
  | cons r rs ih => simp [rowScheduleIdeal, ih, Matrix.mul_assoc]

theorem compilerRowLevels_frontier (row : List ℚ) (hn : ∀ z ∈ row, 0 ≤ z)
    (s q a start len : ℕ) (ha : a < 2^s) (hlen : start+len ≤ s) :
    ApplyGate (rowScheduleIdeal (compilerControl s q) (compilerWork s q)
      (compilerRowLevels row s q a (List.range' start len))) (compilerFrontier row s q a (s-start)) =
      compilerFrontier row s q a (s-(start+len)) := by
  induction len generalizing start with
  | zero => simp [compilerRowLevels, rowScheduleIdeal]
  | succ len ih =>
    have hb : s-start-1 < s := by omega
    have hw : s-(s-start-1+1) = start := by omega
    have hi : s-start-1+1 = s-start := by omega
    have ho : s-start-1 = s-(start+1) := by omega
    have hstep0 := compilerLevel_frontier row hn s q a (s-start-1) hb ha
    rw [hw,hi] at hstep0
    have hstep : ApplyGate (rowScheduleIdeal (compilerControl s q) (compilerWork s q)
        (compilerLevelRequests row s q a (s-start-1) (List.range (2^start))))
        (compilerFrontier row s q a (s-start)) = compilerFrontier row s q a (s-(start+1)) := by
      exact hstep0.trans (congrArg (compilerFrontier row s q a) ho)
    simp only [List.range'_succ, compilerRowLevels, List.flatMap_cons]
    rw [rowScheduleIdeal_append, applyGate_mul, hstep]
    have ht := ih (start+1) (by omega)
    simpa only [Nat.add_assoc, Nat.add_comm 1 len,compilerRowLevels] using ht

theorem compilerFrontier_root (row : List ℚ) (s q a : ℕ)
    (hs : row.length ≤ 2^s) (hr : row.sum = 1) :
    compilerFrontier row s q a s = Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q a 0) := by
  rw [compilerFrontier, Nat.sub_self, pow_zero, Finset.sum_range_one, prefixMass_root row s hs, hr]
  simp

theorem compilerRow_prepares (row : List ℚ) (hn : ∀ z ∈ row, 0 ≤ z)
    (s q a : ℕ) (ha : a < 2^s) (hs : row.length ≤ 2^s) (hr : row.sum = 1) :
    ApplyGate (rowScheduleIdeal (compilerControl s q) (compilerWork s q)
      (compilerRowRequests row s q a)) (Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q a 0)) =
      compilerFrontier row s q a 0 := by
  have h := compilerRowLevels_frontier row hn s q a 0 s ha (by omega)
  rw [← compilerFrontier_root row s q a hs hr]
  simpa [compilerRowRequests_levels, List.range_eq_range'] using h

theorem compilerFrontier_leaf (row : List ℚ) (s q a : ℕ) :
    compilerFrontier row s q a 0 = ∑ x ∈ Finset.range (2^s),
      (Real.sqrt ((row[x]?.getD 0 : ℚ) : ℝ) : ℂ) • Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q a x) := by
  simp [compilerFrontier, prefixMass_leaf]

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
