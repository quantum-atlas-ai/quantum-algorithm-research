import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TransferShiftData
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.QueryWordCore.Circuit

/-!
# Resources and exact finite syntax for the controlled periodic decrement

Both descriptions use the same fifteen-gate Toffoli table. Legality, exact word
length and equality of the compiled instruction lists are proved separately from
the basis-state semantics of the decrement.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
set_option autoImplicit false

private theorem ts_distinct (n : ℕ) (i j : Fin n) :
    q1TransferShiftBorrowWire n i ≠ q1TransferShiftDataWire n j := by
  intro h
  have hv := congrArg Fin.val h
  have := i.isLt
  have := j.isLt
  change 2+n+i.val = 2+j.val at hv
  omega

private theorem ts_borrow_succ (n : ℕ) (i : Fin (n-1)) :
    q1TransferShiftBorrowWire n ⟨i.val, by have := i.isLt; omega⟩ ≠
      q1TransferShiftBorrowWire n ⟨i.val+1, by have := i.isLt; omega⟩ := by
  intro h
  have hv := congrArg Fin.val h
  change 2+n+i.val = 2+n+(i.val+1) at hv
  omega

private theorem ts_seed_distinct (n : ℕ) (hn : 0 < n) :
    q1TransferShiftAWire n ≠ q1TransferShiftPWire n ∧
      q1TransferShiftAWire n ≠ q1TransferShiftBorrowWire n ⟨0, hn⟩ ∧
      q1TransferShiftPWire n ≠ q1TransferShiftBorrowWire n ⟨0, hn⟩ := by
  repeat' constructor
  all_goals
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega

private theorem ts_seed_legal (n : ℕ) (hn : 0 < n) :
    reflectionLegal (q1TransferShiftSeedSteps n hn) := by
  have h := ts_seed_distinct n hn
  exact toffoliLocalSteps_legal _ _ _ h.1 h.2.1 h.2.2

private theorem ts_forward_legal (n : ℕ) (i : Fin (n-1)) :
    reflectionLegal (q1TransferShiftForwardStage n i) := by
  let j : Fin n := ⟨i.val, by have := i.isLt; omega⟩
  let k : Fin n := ⟨i.val+1, by have := i.isLt; omega⟩
  have hd := ts_distinct n j j
  have ht := toffoliLocalSteps_legal
    (q1TransferShiftBorrowWire n j) (q1TransferShiftDataWire n j)
    (q1TransferShiftBorrowWire n k) hd (ts_borrow_succ n i)
    (ts_distinct n k j).symm
  change reflectionLegal ([Sum.inl (q1TransferShiftDataWire n j, PauliX)] ++
    toffoliLocalSteps (q1TransferShiftBorrowWire n j) (q1TransferShiftDataWire n j)
      (q1TransferShiftBorrowWire n k) ++
    [Sum.inl (q1TransferShiftDataWire n j, PauliX),
      Sum.inr (q1TransferShiftBorrowWire n j, q1TransferShiftDataWire n j)])
  simp only [reflectionLegal_append]
  refine ⟨⟨?_, ht⟩, ?_⟩
  · intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact pauliX_unitary
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact pauliX_unitary
    · exact hd

private theorem ts_backward_legal (n : ℕ) (i : Fin (n-1)) :
    reflectionLegal (q1TransferShiftBackwardStage n i) := by
  let j : Fin n := ⟨i.val, by have := i.isLt; omega⟩
  let k : Fin n := ⟨i.val+1, by have := i.isLt; omega⟩
  exact toffoliLocalSteps_legal _ _ _ (ts_distinct n j j)
    (ts_borrow_succ n i) (ts_distinct n k j).symm

private theorem ts_flat_legal {α : Type*} (m : ℕ) (xs : List α)
    (f : α → List (ReflectionGate m)) (hf : ∀ a, reflectionLegal (f a)) :
    reflectionLegal (xs.flatMap f) := by
  intro g hg
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hg
  exact hf a g ha

private theorem ts_steps_legal (n : ℕ) : reflectionLegal (q1TransferShiftSteps n) := by
  by_cases hn : n = 0
  · simp [q1TransferShiftSteps, hn, reflectionLegal]
  · simp only [q1TransferShiftSteps, dif_neg hn, reflectionLegal_append]
    refine ⟨⟨⟨⟨ts_seed_legal n (by omega),
      ts_flat_legal _ _ _ (ts_forward_legal n)⟩, ?_⟩,
      ts_flat_legal _ _ _ (ts_backward_legal n)⟩, ts_seed_legal n (by omega)⟩
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact ts_distinct n _ _

private theorem ts_flat_length {α β : Type*} (xs : List α) (f : α → List β)
    (k : ℕ) (h : ∀ a, (f a).length = k) :
    (xs.flatMap f).length = xs.length*k := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, h, ih, Nat.add_mul, Nat.add_comm]

private theorem ts_steps_length (n : ℕ) :
    (q1TransferShiftSteps n).length = if n = 0 then 0 else 33*n-2 := by
  by_cases hn : n = 0
  · simp [q1TransferShiftSteps, hn]
  · have hf (i : Fin (n-1)) : (q1TransferShiftForwardStage n i).length = 18 := by
      simp [q1TransferShiftForwardStage, toffoliLocalSteps_length]
    have hb (i : Fin (n-1)) : (q1TransferShiftBackwardStage n i).length = 15 :=
      toffoliLocalSteps_length _ _ _
    simp only [q1TransferShiftSteps, dif_neg hn, if_neg hn, List.length_append,
      q1TransferShiftSeedSteps, toffoliLocalSteps_length, ts_flat_length _ _ 18 hf,
      ts_flat_length _ _ 15 hb, List.length_finRange, List.length_reverse,
      List.length_cons, List.length_nil]
    omega

/-- The frozen register layout reads each original control, data and borrow bit. -/
theorem q1_transfer_shift_layout :
  ∀ (n : ℕ) (a p : Bool) (x c : Reg n),
    q1TransferShiftBasis n a p x c (q1TransferShiftAWire n) = a ∧
    q1TransferShiftBasis n a p x c (q1TransferShiftPWire n) = p ∧
    (∀ i : Fin n, q1TransferShiftBasis n a p x c
      (q1TransferShiftDataWire n i) = x i) ∧
    (∀ i : Fin n, q1TransferShiftBasis n a p x c
      (q1TransferShiftBorrowWire n i) = c i) := by
  intro n a p x c
  refine ⟨?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · intro i
    dsimp [q1TransferShiftBasis]
    split_ifs with h0 h1 hdata
    · omega
    · omega
    · congr 1
      apply Fin.ext
      change 2+i.val-2 = i.val
      omega
    · have := i.isLt
      omega
  · intro i
    dsimp [q1TransferShiftBasis]
    split_ifs with h0 h1 hdata
    · omega
    · omega
    · omega
    · congr 1
      apply Fin.ext
      change 2+n+i.val-(2+n) = i.val
      omega

/-- Exact local-gate resources of the same time-ordered decrement word. -/
theorem q1_transfer_shift_resources :
  ∀ n : ℕ,
    reflectionLegal (q1TransferShiftSteps n) ∧
    (q1TransferShiftSteps n).length = (if n = 0 then 0 else 33*n-2) ∧
    QueryCount (reflectionCompile (q1TransferShiftSteps n)) = 0 ∧
    GateCount (reflectionCompile (q1TransferShiftSteps n)) =
      (q1TransferShiftSteps n).length ∧
    reflectionProgramMatrix (q1TransferShiftSteps n) ∈
      Matrix.unitaryGroup (Reg (q1TransferShiftWidth n)) ℂ := by
  intro n
  exact ⟨ts_steps_legal n, ts_steps_length n, queryCount_reflectionCompile _,
    gateCount_reflectionCompile _, reflectionProgramMatrix_unitary _ (ts_steps_legal n)⟩

private theorem ts_circuit_append (m : ℕ) (a b : List FiniteGateCode) :
    finiteCodeCircuit m (a++b) = finiteCodeCircuit m a ++ finiteCodeCircuit m b :=
  List.map_append

private theorem ts_codes_append {m : ℕ} {a b : List FiniteGateCode}
    {g h : List (ReflectionGate m)}
    (ha : finiteWordLegal m a = true ∧ finiteCodeCircuit m a = reflectionCompile g)
    (hb : finiteWordLegal m b = true ∧ finiteCodeCircuit m b = reflectionCompile h) :
    finiteWordLegal m (a++b) = true ∧
      finiteCodeCircuit m (a++b) = reflectionCompile (g++h) := by
  constructor
  · simpa only [finiteWordLegal, List.all_append, Bool.and_eq_true] using And.intro ha.1 hb.1
  · rw [ts_circuit_append, reflectionCompile_append, ha.2, hb.2]

private theorem ts_codes_flat {α : Type*} {m : ℕ} (xs : List α)
    (codes : α → List FiniteGateCode) (steps : α → List (ReflectionGate m))
    (h : ∀ a, finiteWordLegal m (codes a) = true ∧
      finiteCodeCircuit m (codes a) = reflectionCompile (steps a)) :
    finiteWordLegal m (xs.flatMap codes) = true ∧
      finiteCodeCircuit m (xs.flatMap codes) = reflectionCompile (xs.flatMap steps) := by
  induction xs with
  | nil => simp [finiteWordLegal, finiteCodeCircuit, reflectionCompile]
  | cons a xs ih => exact ts_codes_append (h a) ih

private theorem ts_x_code {m : ℕ} (a : Fin m) :
    finiteWordLegal m [.x a.val] = true ∧
      finiteCodeCircuit m [.x a.val] = reflectionCompile [Sum.inl (a, PauliX)] := by
  simp [finiteWordLegal, finiteCodeLegal, finiteCodeCircuit, finiteCodeMatrix, a.isLt,
    reflectionCompile, reflectionGateMatrix]

private theorem ts_cx_code {m : ℕ} (a b : Fin m) (hab : a ≠ b) :
    finiteWordLegal m [.cx a.val b.val] = true ∧
      finiteCodeCircuit m [.cx a.val b.val] = reflectionCompile [Sum.inr (a, b)] := by
  have hv : a.val ≠ b.val := fun h => hab (Fin.ext h)
  simp [finiteWordLegal, finiteCodeLegal, finiteCodeCircuit, finiteCodeMatrix, a.isLt, b.isLt,
    hv, reflectionCompile, reflectionGateMatrix]

private theorem ts_toffoli_codes {m : ℕ} (a b t : Fin m)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    finiteWordLegal m (q1TransferShiftToffoliCodes a.val b.val t.val) = true ∧
      finiteCodeCircuit m (q1TransferShiftToffoliCodes a.val b.val t.val) =
        reflectionCompile (toffoliLocalSteps a b t) := by
  have habv : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hatv : a.val ≠ t.val := fun h => hat (Fin.ext h)
  have hbtv : b.val ≠ t.val := fun h => hbt (Fin.ext h)
  simp [finiteWordLegal, finiteCodeLegal, finiteCodeCircuit, finiteCodeMatrix,
    q1TransferShiftToffoliCodes, toffoliLocalSteps, reflectionCompile, reflectionGateMatrix,
    a.isLt, b.isLt, t.isLt, habv, hatv, hbtv]

private theorem ts_forward_codes (n : ℕ) (i : Fin (n-1)) :
    finiteWordLegal (q1TransferShiftWidth n) (q1TransferShiftForwardCodes n i) = true ∧
      finiteCodeCircuit (q1TransferShiftWidth n) (q1TransferShiftForwardCodes n i) =
        reflectionCompile (q1TransferShiftForwardStage n i) := by
  let j : Fin n := ⟨i.val, by have := i.isLt; omega⟩
  let k : Fin n := ⟨i.val+1, by have := i.isLt; omega⟩
  exact ts_codes_append
    (ts_codes_append (ts_x_code (q1TransferShiftDataWire n j))
      (ts_toffoli_codes _ _ _ (ts_distinct n j j) (ts_borrow_succ n i)
        (ts_distinct n k j).symm))
    (ts_codes_append (ts_x_code (q1TransferShiftDataWire n j))
      (ts_cx_code _ _ (ts_distinct n j j)))

private theorem ts_backward_codes (n : ℕ) (i : Fin (n-1)) :
    finiteWordLegal (q1TransferShiftWidth n) (q1TransferShiftBackwardCodes n i) = true ∧
      finiteCodeCircuit (q1TransferShiftWidth n) (q1TransferShiftBackwardCodes n i) =
        reflectionCompile (q1TransferShiftBackwardStage n i) := by
  let j : Fin n := ⟨i.val, by have := i.isLt; omega⟩
  let k : Fin n := ⟨i.val+1, by have := i.isLt; omega⟩
  exact ts_toffoli_codes _ _ _ (ts_distinct n j j) (ts_borrow_succ n i)
    (ts_distinct n k j).symm

private theorem ts_complete_codes (n : ℕ) :
    finiteWordLegal (q1TransferShiftWidth n) (q1TransferShiftCodes n) = true ∧
      finiteCodeCircuit (q1TransferShiftWidth n) (q1TransferShiftCodes n) =
        reflectionCompile (q1TransferShiftSteps n) := by
  by_cases hn : n = 0
  · simp [q1TransferShiftCodes, q1TransferShiftSteps, hn,
      finiteWordLegal, finiteCodeCircuit, reflectionCompile]
  · have hd := ts_seed_distinct n (by omega)
    have hseed := ts_toffoli_codes (q1TransferShiftAWire n) (q1TransferShiftPWire n)
      (q1TransferShiftBorrowWire n ⟨0, by omega⟩) hd.1 hd.2.1 hd.2.2
    have hf := ts_codes_flat (List.finRange (n-1)) _ _ (ts_forward_codes n)
    have hb := ts_codes_flat ((List.finRange (n-1)).reverse) _ _ (ts_backward_codes n)
    have hl := ts_cx_code
      (q1TransferShiftBorrowWire n ⟨n-1, by omega⟩)
      (q1TransferShiftDataWire n ⟨n-1, by omega⟩) (ts_distinct n _ _)
    simpa only [q1TransferShiftCodes, if_neg hn, q1TransferShiftSteps, dif_neg hn,
      q1TransferShiftSeedSteps, q1TransferShiftAWire, q1TransferShiftPWire,
      q1TransferShiftBorrowWire, q1TransferShiftDataWire, Nat.add_zero] using
      ts_codes_append (ts_codes_append (ts_codes_append (ts_codes_append hseed hf) hl) hb) hseed

/-- The finite tags validate and compile to exactly the same instruction word. -/
theorem q1_transfer_shift_codes :
  ∀ n : ℕ,
    finiteWordLegal (q1TransferShiftWidth n) (q1TransferShiftCodes n) = true ∧
    finiteCodeCircuit (q1TransferShiftWidth n) (q1TransferShiftCodes n) =
      reflectionCompile (q1TransferShiftSteps n) ∧
    (q1TransferShiftCodes n).length = (if n = 0 then 0 else 33*n-2) ∧
    QueryCount (finiteCodeCircuit (q1TransferShiftWidth n) (q1TransferShiftCodes n)) = 0 ∧
    GateCount (finiteCodeCircuit (q1TransferShiftWidth n) (q1TransferShiftCodes n)) =
      (q1TransferShiftCodes n).length ∧
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Reg (q1TransferShiftWidth n)),
      finiteWordRun (q1TransferShiftWidth n) (q1TransferShiftCodes n) ψ =
        some (Run (1 : Matrix (Reg (q1TransferShiftWidth n))
          (Reg (q1TransferShiftWidth n)) ℂ)
          (reflectionCompile (q1TransferShiftSteps n)) ψ)) := by
  intro n
  have he := ts_complete_codes n
  have hc := finiteCodeCircuit_counts (q1TransferShiftWidth n) (q1TransferShiftCodes n)
  have hl : (q1TransferShiftCodes n).length = (q1TransferShiftSteps n).length := by
    rw [← hc.2, he.2, gateCount_reflectionCompile]
  refine ⟨he.1, he.2, hl.trans (ts_steps_length n), hc.1, hc.2, ?_⟩
  intro ψ
  simp only [finiteWordRun, he.1, if_true, he.2]

end QuantumAlgorithmResearch.RitzQuantumAccess
