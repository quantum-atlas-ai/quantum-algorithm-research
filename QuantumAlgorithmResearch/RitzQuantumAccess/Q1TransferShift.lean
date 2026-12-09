import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TransferShiftResources
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdder
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

/-! Exact execution and bit value of the actual controlled periodic decrement. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
open scoped Classical BigOperators
set_option autoImplicit false

@[simp] private theorem ts_at_a (n : ℕ) (a p : Bool) (x c : Reg n) :
    q1TransferShiftBasis n a p x c (q1TransferShiftAWire n) = a :=
  (q1_transfer_shift_layout n a p x c).1

@[simp] private theorem ts_at_p (n : ℕ) (a p : Bool) (x c : Reg n) :
    q1TransferShiftBasis n a p x c (q1TransferShiftPWire n) = p :=
  (q1_transfer_shift_layout n a p x c).2.1

@[simp] private theorem ts_at_data (n : ℕ) (a p : Bool) (x c : Reg n) (i : Fin n) :
    q1TransferShiftBasis n a p x c (q1TransferShiftDataWire n i) = x i :=
  (q1_transfer_shift_layout n a p x c).2.2.1 i

@[simp] private theorem ts_at_borrow (n : ℕ) (a p : Bool) (x c : Reg n) (i : Fin n) :
    q1TransferShiftBasis n a p x c (q1TransferShiftBorrowWire n i) = c i :=
  (q1_transfer_shift_layout n a p x c).2.2.2 i

private theorem ts_ext (n : ℕ) (s t : Reg (q1TransferShiftWidth n))
    (ha : s (q1TransferShiftAWire n) = t (q1TransferShiftAWire n))
    (hp : s (q1TransferShiftPWire n) = t (q1TransferShiftPWire n))
    (hx : ∀ i, s (q1TransferShiftDataWire n i) = t (q1TransferShiftDataWire n i))
    (hc : ∀ i, s (q1TransferShiftBorrowWire n i) = t (q1TransferShiftBorrowWire n i)) :
    s = t := by
  funext k
  by_cases h0 : k.val = 0
  · have hk : k = q1TransferShiftAWire n := Fin.ext h0
    simpa only [hk] using ha
  by_cases h1 : k.val = 1
  · have hk : k = q1TransferShiftPWire n := Fin.ext h1
    simpa only [hk] using hp
  by_cases hd : k.val < 2+n
  · let i : Fin n := ⟨k.val-2, by omega⟩
    have hk : k = q1TransferShiftDataWire n i := Fin.ext (by dsimp [i]; omega)
    simpa only [hk] using hx i
  · let i : Fin n := ⟨k.val-(2+n), by have := k.isLt; unfold q1TransferShiftWidth at this; omega⟩
    have hk : k = q1TransferShiftBorrowWire n i := Fin.ext (by dsimp [i]; omega)
    simpa only [hk] using hc i

private theorem ts_update_data (n : ℕ) (a p : Bool) (x c : Reg n) (i : Fin n)
    (b : Bool) :
    Function.update (q1TransferShiftBasis n a p x c) (q1TransferShiftDataWire n i) b =
      q1TransferShiftBasis n a p (Function.update x i b) c := by
  apply ts_ext n
  · simp (disch := omega) [Function.update_apply, Fin.ext_iff, q1TransferShiftDataWire]
    omega
  · simp (disch := omega) [Function.update_apply, Fin.ext_iff, q1TransferShiftDataWire]
    omega
  · intro j
    by_cases h : j = i
    · subst j; simp
    · have hn : q1TransferShiftDataWire n j ≠ q1TransferShiftDataWire n i := by
        intro he; apply h; apply Fin.ext
        have := congrArg Fin.val he
        dsimp at this
        omega
      simp [Function.update_of_ne hn, Function.update_of_ne h]
  · intro j
    have hn : q1TransferShiftBorrowWire n j ≠ q1TransferShiftDataWire n i := by
      intro he
      have := congrArg Fin.val he
      have := i.isLt
      have := j.isLt
      dsimp at *
      omega
    simp [Function.update_of_ne hn]

private theorem ts_update_borrow (n : ℕ) (a p : Bool) (x c : Reg n) (i : Fin n)
    (b : Bool) :
    Function.update (q1TransferShiftBasis n a p x c) (q1TransferShiftBorrowWire n i) b =
      q1TransferShiftBasis n a p x (Function.update c i b) := by
  apply ts_ext n
  · have hi := i.isLt
    simp (disch := omega) [Function.update_apply, Fin.ext_iff, q1TransferShiftBorrowWire]
    omega
  · have hi := i.isLt
    simp (disch := omega) [Function.update_apply, Fin.ext_iff, q1TransferShiftBorrowWire]
    omega
  · intro j
    have hn : q1TransferShiftDataWire n j ≠ q1TransferShiftBorrowWire n i := by
      intro he
      have := congrArg Fin.val he
      have := i.isLt
      have := j.isLt
      dsimp at *
      omega
    simp [Function.update_of_ne hn]
  · intro j
    by_cases h : j = i
    · subst j; simp
    · have hn : q1TransferShiftBorrowWire n j ≠ q1TransferShiftBorrowWire n i := by
        intro he; apply h; apply Fin.ext
        have := congrArg Fin.val he
        dsimp at this
        omega
      simp [Function.update_of_ne hn, Function.update_of_ne h]

private theorem ts_x_basis {L : ℕ} (t : Fin L) (x : Reg L) :
    ApplyGate (wireGate L t PauliX) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (!(x t))) := by
  rw [applyGate_wireGate_ket]
  cases ht : x t <;> simp [PauliX, permMatrix]

private theorem ts_distinct (n : ℕ) (i j : Fin n) :
    q1TransferShiftBorrowWire n i ≠ q1TransferShiftDataWire n j := by
  intro h
  have hv := congrArg Fin.val h
  have := i.isLt
  have := j.isLt
  change 2+n+i.val = 2+j.val at hv
  omega

private theorem ts_borrow_distinct (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    q1TransferShiftBorrowWire n i ≠ q1TransferShiftBorrowWire n j := by
  intro h
  apply hij
  apply Fin.ext
  have hv := congrArg Fin.val h
  change 2+n+i.val = 2+n+j.val at hv
  omega

private theorem ts_x_run_basis (n : ℕ) (a p : Bool) (x c : Reg n) (j : Fin n) :
    Run (1 : Matrix (Reg (q1TransferShiftWidth n)) (Reg (q1TransferShiftWidth n)) ℂ)
      (reflectionCompile [Sum.inl (q1TransferShiftDataWire n j, PauliX)])
      (Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftBasis n a p x c)) =
      Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftBasis n a p (Function.update x j (!(x j))) c) := by
  simp only [reflectionCompile, List.map_cons, List.map_nil, reflectionGateMatrix,
    run_gate, run_nil, ts_x_basis, ts_at_data, ts_update_data]

private theorem ts_cnot_basis (n : ℕ) (a p : Bool) (x c : Reg n) (j : Fin n) :
    Run (1 : Matrix (Reg (q1TransferShiftWidth n)) (Reg (q1TransferShiftWidth n)) ℂ)
      (reflectionCompile [Sum.inr (q1TransferShiftBorrowWire n j,
        q1TransferShiftDataWire n j)])
      (Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftBasis n a p x c)) =
      Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftBasis n a p (Function.update x j (x j ^^ c j)) c) := by
  simp only [reflectionCompile, List.map_cons, List.map_nil, reflectionGateMatrix,
    run_gate, run_nil]
  rw [applyGate_cnotGate_ket _ _ _ (ts_distinct n j j)]
  simp only [ts_at_data, ts_at_borrow, ts_update_data]

private theorem ts_toffoli_basis (n : ℕ) (a p : Bool) (x c : Reg n)
    (j k : Fin n) (hjk : j ≠ k) :
    Run (1 : Matrix (Reg (q1TransferShiftWidth n)) (Reg (q1TransferShiftWidth n)) ℂ)
      (reflectionCompile (toffoliLocalSteps (q1TransferShiftBorrowWire n j)
        (q1TransferShiftDataWire n j) (q1TransferShiftBorrowWire n k)))
      (Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftBasis n a p x c)) =
      Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftBasis n a p x
        (Function.update c k (c k ^^ (c j && x j)))) := by
  rw [(local_toffoli_fifteen_exact _ _ _ _ (ts_distinct n j j)
    (ts_borrow_distinct n j k hjk) (ts_distinct n k j).symm).2.2]
  simp only [ts_at_borrow, ts_at_data, ts_update_borrow]

private theorem ts_seed_basis (n : ℕ) (a p : Bool) (x c : Reg n) (hn : 0 < n) :
    Run (1 : Matrix (Reg (q1TransferShiftWidth n)) (Reg (q1TransferShiftWidth n)) ℂ)
      (reflectionCompile (q1TransferShiftSeedSteps n hn))
      (Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftBasis n a p x c)) =
      Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftBasis n a p x
        (Function.update c ⟨0, hn⟩ (c ⟨0, hn⟩ ^^ (a && p)))) := by
  have hap : q1TransferShiftAWire n ≠ q1TransferShiftPWire n := by
    intro h
    have hv := congrArg Fin.val h
    change 0 = 1 at hv
    omega
  have hat : q1TransferShiftAWire n ≠ q1TransferShiftBorrowWire n ⟨0, hn⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  have hpt : q1TransferShiftPWire n ≠ q1TransferShiftBorrowWire n ⟨0, hn⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  unfold q1TransferShiftSeedSteps
  rw [(local_toffoli_fifteen_exact _ _ _ _ hap hat hpt).2.2]
  simp only [ts_at_borrow, ts_at_a, ts_at_p, ts_update_borrow]

private theorem ts_backward_basis (n : ℕ) (a p : Bool) (x c : Reg n)
    (i : Fin (n-1)) :
    let j : Fin n := ⟨i.val, by have := i.isLt; omega⟩
    let k : Fin n := ⟨i.val+1, by have := i.isLt; omega⟩
    Run (1 : Matrix (Reg (q1TransferShiftWidth n)) (Reg (q1TransferShiftWidth n)) ℂ)
      (reflectionCompile (q1TransferShiftBackwardStage n i))
      (Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftBasis n a p x c)) =
      Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftBasis n a p x
        (Function.update c k (c k ^^ (c j && x j)))) := by
  dsimp only
  unfold q1TransferShiftBackwardStage
  apply ts_toffoli_basis
  intro h
  have hv := congrArg Fin.val h
  dsimp at hv
  omega

private theorem ts_forward_basis (n : ℕ) (a p : Bool) (x c : Reg n)
    (i : Fin (n-1)) :
    let j : Fin n := ⟨i.val, by have := i.isLt; omega⟩
    let k : Fin n := ⟨i.val+1, by have := i.isLt; omega⟩
    Run (1 : Matrix (Reg (q1TransferShiftWidth n)) (Reg (q1TransferShiftWidth n)) ℂ)
      (reflectionCompile (q1TransferShiftForwardStage n i))
      (Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftBasis n a p x c)) =
      Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftBasis n a p (Function.update x j (x j ^^ c j))
        (Function.update c k (c k ^^ (c j && !x j)))) := by
  let j : Fin n := ⟨i.val, by have := i.isLt; omega⟩
  let k : Fin n := ⟨i.val+1, by have := i.isLt; omega⟩
  have hjk : j ≠ k := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [j,k] at hv
    omega
  change Run _ (reflectionCompile
    (([Sum.inl (q1TransferShiftDataWire n j, PauliX)] ++
      toffoliLocalSteps (q1TransferShiftBorrowWire n j) (q1TransferShiftDataWire n j)
        (q1TransferShiftBorrowWire n k)) ++
      ([Sum.inl (q1TransferShiftDataWire n j, PauliX)] ++
       [Sum.inr (q1TransferShiftBorrowWire n j, q1TransferShiftDataWire n j)])))
      (Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftBasis n a p x c)) =
    Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftBasis n a p (Function.update x j (x j ^^ c j))
      (Function.update c k (c k ^^ (c j && !x j))))
  simp only [reflectionCompile_append, run_append]
  rw [ts_x_run_basis, ts_toffoli_basis n a p _ c j k hjk,
    ts_x_run_basis, ts_cnot_basis]
  simp [Function.update_of_ne hjk]


private def ts_borrow (n : ℕ) (a p : Bool) (x : Reg n) (k : ℕ) : Bool :=
  (a && p) && decide (∀ j : Fin n, j.val < k → x j = false)

@[simp] private theorem ts_borrow_zero (n : ℕ) (a p : Bool) (x : Reg n) :
    ts_borrow n a p x 0 = (a && p) := by
  simp [ts_borrow]

private theorem ts_borrow_step (n : ℕ) (a p : Bool) (x : Reg n) (i : Fin n) :
    ts_borrow n a p x (i.val+1) = (ts_borrow n a p x i.val && !(x i)) := by
  have hf : (∀ j : Fin n, j.val < i.val+1 → x j = false) ↔
      ((∀ j : Fin n, j.val < i.val → x j = false) ∧ x i = false) := by
    constructor
    · intro h; exact ⟨fun j hj => h j (by omega), h i (by omega)⟩
    · rintro ⟨h, hi⟩ j hj
      by_cases he : j = i
      · simpa only [he] using hi
      · exact h j (by have := j.isLt; have hv : j.val ≠ i.val := fun hv => he (Fin.ext hv); omega)
  simp only [ts_borrow, hf]
  cases h : x i <;> simp [Bool.and_assoc]

private theorem ts_output_borrow (n : ℕ) (a p : Bool) (x : Reg n) (i : Fin n) :
    q1TransferShiftOutput n a p x i = (x i ^^ ts_borrow n a p x i.val) := rfl

private theorem ts_borrow_cleanup (n : ℕ) (a p : Bool) (x : Reg n) (i : Fin n) :
    ts_borrow n a p x (i.val+1) =
      (ts_borrow n a p x i.val && q1TransferShiftOutput n a p x i) := by
  rw [ts_borrow_step, ts_output_borrow]
  cases ts_borrow n a p x i.val <;> cases x i <;> decide

private def ts_data (n : ℕ) (a p : Bool) (x : Reg n) (k : ℕ) : Reg n :=
  fun j => if j.val < k then q1TransferShiftOutput n a p x j else x j

private def ts_carries (n : ℕ) (a p : Bool) (x : Reg n) (k : ℕ) : Reg n :=
  fun j => if j.val ≤ k then ts_borrow n a p x j.val else false

private theorem ts_data_step (n : ℕ) (a p : Bool) (x : Reg n) (i : Fin n) :
    Function.update (ts_data n a p x i.val) i
      ((ts_data n a p x i.val) i ^^ (ts_carries n a p x i.val) i) =
        ts_data n a p x (i.val+1) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [ts_data, ts_carries, ts_output_borrow]
  · have hv : j.val ≠ i.val := fun hv => h (Fin.ext hv)
    by_cases hj : j.val < i.val
    · simp [Function.update_of_ne h, ts_data, hj, show j.val < i.val+1 by omega]
    · simp [Function.update_of_ne h, ts_data, hj, show ¬j.val < i.val+1 by omega]

private theorem ts_carries_forward (n : ℕ) (a p : Bool) (x : Reg n)
    (i : Fin (n-1)) :
    let j : Fin n := ⟨i.val, by have := i.isLt; omega⟩
    let k : Fin n := ⟨i.val+1, by have := i.isLt; omega⟩
    Function.update (ts_carries n a p x i.val) k
      ((ts_carries n a p x i.val) k ^^
        ((ts_carries n a p x i.val) j && !((ts_data n a p x i.val) j))) =
      ts_carries n a p x (i.val+1) := by
  dsimp only
  let j : Fin n := ⟨i.val, by have := i.isLt; omega⟩
  let k : Fin n := ⟨i.val+1, by have := i.isLt; omega⟩
  change Function.update (ts_carries n a p x i.val) k
    ((ts_carries n a p x i.val) k ^^
      ((ts_carries n a p x i.val) j && !((ts_data n a p x i.val) j))) = _
  have hs := ts_borrow_step n a p x j
  funext z
  by_cases hz : z = k
  · subst z
    simpa [ts_carries, ts_data, j, k] using hs.symm
  · have hv : z.val ≠ i.val+1 := fun hv => hz (Fin.ext hv)
    by_cases hle : z.val ≤ i.val
    · rw [Function.update_of_ne hz]
      simp [ts_carries, hle, show z.val ≤ i.val+1 by omega]
    · rw [Function.update_of_ne hz]
      simp [ts_carries, hle, show ¬z.val ≤ i.val+1 by omega]

private theorem ts_carries_backward (n : ℕ) (a p : Bool) (x : Reg n)
    (i : Fin (n-1)) :
    let j : Fin n := ⟨i.val, by have := i.isLt; omega⟩
    let k : Fin n := ⟨i.val+1, by have := i.isLt; omega⟩
    Function.update (ts_carries n a p x (i.val+1)) k
      ((ts_carries n a p x (i.val+1)) k ^^
        ((ts_carries n a p x (i.val+1)) j && q1TransferShiftOutput n a p x j)) =
      ts_carries n a p x i.val := by
  dsimp only
  let j : Fin n := ⟨i.val, by have := i.isLt; omega⟩
  let k : Fin n := ⟨i.val+1, by have := i.isLt; omega⟩
  change Function.update (ts_carries n a p x (i.val+1)) k
    ((ts_carries n a p x (i.val+1)) k ^^
      ((ts_carries n a p x (i.val+1)) j && q1TransferShiftOutput n a p x j)) = _
  have hs := ts_borrow_cleanup n a p x j
  funext z
  by_cases hz : z = k
  · subst z
    simp only [Function.update_self]
    dsimp only [j] at hs
    simp [ts_carries, j, k, show i.val ≤ i.val+1 by omega, ← hs]
  · have hv : z.val ≠ i.val+1 := fun hv => hz (Fin.ext hv)
    by_cases hle : z.val ≤ i.val
    · rw [Function.update_of_ne hz]
      simp [ts_carries, hle, show z.val ≤ i.val+1 by omega]
    · rw [Function.update_of_ne hz]
      simp [ts_carries, hle, show ¬z.val ≤ i.val+1 by omega]

private noncomputable def ts_forward_steps (n k : ℕ) (hk : k ≤ n-1) :
    List (ReflectionGate (q1TransferShiftWidth n)) :=
  (List.finRange k).flatMap fun i =>
    q1TransferShiftForwardStage n ⟨i.val, by have := i.isLt; omega⟩

private noncomputable def ts_backward_steps (n k : ℕ) (hk : k ≤ n-1) :
    List (ReflectionGate (q1TransferShiftWidth n)) :=
  (List.finRange k).reverse.flatMap fun i =>
    q1TransferShiftBackwardStage n ⟨i.val, by have := i.isLt; omega⟩

private theorem ts_forward_steps_succ (n k : ℕ) (hk : k+1 ≤ n-1) :
    ts_forward_steps n (k+1) hk = ts_forward_steps n k (by omega) ++
      q1TransferShiftForwardStage n ⟨k, by omega⟩ := by
  simp [ts_forward_steps, List.finRange_succ_last, List.flatMap_append, List.flatMap_map]

private theorem ts_backward_steps_succ (n k : ℕ) (hk : k+1 ≤ n-1) :
    ts_backward_steps n (k+1) hk =
      q1TransferShiftBackwardStage n ⟨k, by omega⟩ ++ ts_backward_steps n k (by omega) := by
  simp [ts_backward_steps, List.finRange_succ_last, List.reverse_append,
    ← List.map_reverse, List.flatMap_map]

private def shiftBit (b : Bool) : ℕ := if b then 1 else 0

private def shiftBorrowAt (n : ℕ) (a p : Bool) (x : Reg n) (i : ℕ) : Bool :=
  (a && p) && decide (∀ j : Fin n, j.val < i → x j = false)

private theorem shift_borrow_zero (n : ℕ) (a p : Bool) (x : Reg n) :
    shiftBorrowAt n a p x 0 = (a && p) := by
  simp [shiftBorrowAt]

private theorem shift_borrow_succ (n i : ℕ) (hi : i < n)
    (a p : Bool) (x : Reg n) :
    shiftBorrowAt n a p x (i+1) =
      (shiftBorrowAt n a p x i && !(x ⟨i, hi⟩)) := by
  have hiff : (∀ j : Fin n, j.val < i+1 → x j = false) ↔
      (∀ j : Fin n, j.val < i → x j = false) ∧ x ⟨i, hi⟩ = false := by
    constructor
    · intro h
      exact ⟨fun j hj => h j (by omega), h ⟨i, hi⟩ (by simp)⟩
    · rintro ⟨h, hx⟩ j hj
      by_cases hj' : j.val < i
      · exact h j hj'
      · have he : j = ⟨i, hi⟩ := Fin.ext (by change j.val = i; omega)
        simpa [he] using hx
  simp only [shiftBorrowAt, hiff]
  cases a <;> cases p <;> cases x ⟨i, hi⟩ <;> simp

private theorem shift_bit_balance (x c : Bool) :
    shiftBit (x ^^ c) + shiftBit c = shiftBit x + 2 * shiftBit (c && !x) := by
  cases x <;> cases c <;> decide

private theorem shift_partial_balance (n i : ℕ) (hi : i ≤ n)
    (a p : Bool) (x : Reg n) :
    (∑ j : Fin i, shiftBit (q1TransferShiftOutput n a p x ⟨j.val, by omega⟩)*2^j.val) +
      shiftBit (a && p) =
    (∑ j : Fin i, shiftBit (x ⟨j.val, by omega⟩)*2^j.val) +
      shiftBit (shiftBorrowAt n a p x i)*2^i := by
  induction i with
  | zero => simp [shift_borrow_zero]
  | succ i ih =>
    have hprev := ih (by omega)
    have hbit := shift_bit_balance (x ⟨i, by omega⟩) (shiftBorrowAt n a p x i)
    have hweighted := congrArg (fun z : ℕ => z * 2^i) hbit
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, pow_succ]
    rw [shift_borrow_succ n i (by omega)]
    simp only [q1TransferShiftOutput, q1TransferShiftBorrow, shiftBorrowAt] at *
    nlinarith only [hprev, hweighted]

/-- The selected physical output bits are exactly cyclic decrement modulo `2^n`. -/
theorem q1_transfer_shift_value (n : ℕ) (a p : Bool) (x : Reg n) :
    booleanWordLSBValue n (q1TransferShiftOutput n a p x) =
      if a && p then (booleanWordLSBValue n x + 2^n - 1) % 2^n
      else booleanWordLSBValue n x := by
  have h := shift_partial_balance n n (Nat.le_refl n) a p x
  simp only [shiftBit, Fin.eta] at h
  rw [← boolean_word_lsb_value, ← boolean_word_lsb_value] at h
  have hb (z : Reg n) : booleanWordLSBValue n z < 2^n :=
    (bitVecEquiv n (fun j => z (Fin.rev j))).isLt
  have hout := hb (q1TransferShiftOutput n a p x)
  cases hc : (a && p) with
  | false =>
    simpa [hc, shiftBorrowAt] using h
  | true =>
    change booleanWordLSBValue n (q1TransferShiftOutput n a p x) =
      (booleanWordLSBValue n x + 2^n - 1) % 2^n
    cases hborr : shiftBorrowAt n a p x n with
    | false =>
      have hstep : booleanWordLSBValue n (q1TransferShiftOutput n a p x) + 1 =
          booleanWordLSBValue n x := by
        simpa [hc, hborr] using h
      have ha : booleanWordLSBValue n x + 2^n - 1 =
          booleanWordLSBValue n (q1TransferShiftOutput n a p x) + 2^n := by omega
      rw [ha]
      simp [Nat.mod_eq_of_lt hout]
    | true =>
      have hstep : booleanWordLSBValue n (q1TransferShiftOutput n a p x) + 1 =
          booleanWordLSBValue n x + 2^n := by
        simpa [hc, hborr] using h
      have hz : booleanWordLSBValue n x = 0 := by omega
      have he : 2^n - 1 = booleanWordLSBValue n (q1TransferShiftOutput n a p x) := by omega
      rw [hz, Nat.zero_add, he, Nat.mod_eq_of_lt hout]


private theorem ts_seed_initialize (n : ℕ) (a p : Bool) (x : Reg n) (hn : 0 < n) :
    Function.update (fun _ : Fin n => false) ⟨0, hn⟩ (a && p) =
      ts_carries n a p x 0 := by
  funext i
  by_cases hi : i = ⟨0, hn⟩
  · subst i
    simp [ts_carries]
  · have hv : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
    simp [Function.update_of_ne hi, ts_carries, show ¬i.val ≤ 0 by omega]

private theorem ts_seed_cleanup (n : ℕ) (a p : Bool) (x : Reg n) (hn : 0 < n) :
    Function.update (ts_carries n a p x 0) ⟨0, hn⟩
      (ts_carries n a p x 0 ⟨0, hn⟩ ^^ (a && p)) = (fun _ => false) := by
  funext i
  by_cases hi : i = ⟨0, hn⟩
  · subst i
    simp [ts_carries]
  · have hv : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
    simp [Function.update_of_ne hi, ts_carries, show ¬i.val ≤ 0 by omega]

private theorem ts_forward_prefix_basis (n : ℕ) (a p : Bool) (x : Reg n)
    (k : ℕ) (hk : k ≤ n-1) :
    Run (1 : Matrix (Reg (q1TransferShiftWidth n)) (Reg (q1TransferShiftWidth n)) ℂ)
      (reflectionCompile (ts_forward_steps n k hk))
      (Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftBasis n a p x (ts_carries n a p x 0))) =
      Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftBasis n a p (ts_data n a p x k) (ts_carries n a p x k)) := by
  induction k with
  | zero =>
    have h0 : ts_data n a p x 0 = x := by
      funext i
      simp [ts_data]
    simp [ts_forward_steps, reflectionCompile, h0]
  | succ k ih =>
    rw [ts_forward_steps_succ, reflectionCompile_append, run_append, ih (by omega),
      ts_forward_basis]
    dsimp only
    rw [ts_data_step n a p x ⟨k, by omega⟩,
      ts_carries_forward n a p x ⟨k, by omega⟩]

private theorem ts_backward_prefix_basis (n : ℕ) (a p : Bool) (x : Reg n)
    (k : ℕ) (hk : k ≤ n-1) :
    Run (1 : Matrix (Reg (q1TransferShiftWidth n)) (Reg (q1TransferShiftWidth n)) ℂ)
      (reflectionCompile (ts_backward_steps n k hk))
      (Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftBasis n a p (q1TransferShiftOutput n a p x)
        (ts_carries n a p x k))) =
      Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftBasis n a p (q1TransferShiftOutput n a p x)
        (ts_carries n a p x 0)) := by
  induction k with
  | zero => simp [ts_backward_steps, reflectionCompile]
  | succ k ih =>
    rw [ts_backward_steps_succ, reflectionCompile_append, run_append, ts_backward_basis]
    dsimp only
    rw [ts_carries_backward n a p x ⟨k, by omega⟩]
    exact ih (by omega)

private theorem ts_last_data (n : ℕ) (a p : Bool) (x : Reg n) (hn : 0 < n) :
    Function.update (ts_data n a p x (n-1)) ⟨n-1, by omega⟩
      (ts_data n a p x (n-1) ⟨n-1, by omega⟩ ^^
       ts_carries n a p x (n-1) ⟨n-1, by omega⟩) =
      q1TransferShiftOutput n a p x := by
  rw [ts_data_step n a p x ⟨n-1, by omega⟩]
  funext i
  simp [ts_data, show i.val < n-1+1 by have := i.isLt; omega]

private theorem ts_forward_steps_full (n : ℕ) :
    ts_forward_steps n (n-1) (Nat.le_refl _) =
      (List.finRange (n-1)).flatMap (q1TransferShiftForwardStage n) := by
  simp [ts_forward_steps]

private theorem ts_backward_steps_full (n : ℕ) :
    ts_backward_steps n (n-1) (Nat.le_refl _) =
      ((List.finRange (n-1)).reverse).flatMap (q1TransferShiftBackwardStage n) := by
  simp [ts_backward_steps]

/-- The actual elementary word performs controlled cyclic decrement and cleans every borrow. -/
theorem q1_transfer_shift_basis (n : ℕ) (a p : Bool) (x : Reg n) :
    Run (1 : Matrix (Reg (q1TransferShiftWidth n)) (Reg (q1TransferShiftWidth n)) ℂ)
      (reflectionCompile (q1TransferShiftSteps n))
      (Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftInput n a p x)) =
      Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftInput n a p (q1TransferShiftOutput n a p x)) := by
  by_cases hn : n = 0
  · subst n
    have hx : q1TransferShiftOutput 0 a p x = x := Subsingleton.elim _ _
    simp [q1TransferShiftSteps, reflectionCompile, hx]
  · have hpos : 0 < n := by omega
    simp only [q1TransferShiftSteps, dif_neg hn, reflectionCompile_append, run_append,
      q1TransferShiftInput]
    rw [ts_seed_basis]
    simp only [Bool.false_xor]
    rw [ts_seed_initialize n a p x hpos, ← ts_forward_steps_full,
      ts_forward_prefix_basis, ts_cnot_basis, ts_last_data n a p x hpos,
      ← ts_backward_steps_full, ts_backward_prefix_basis, ts_seed_basis,
      ts_seed_cleanup n a p x hpos]


/-- Arbitrary joint control/data amplitudes follow the same exact elementary word. -/
theorem q1_transfer_shift_coherent (n : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × Bool × Reg n)) :
    Run (1 : Matrix (Reg (q1TransferShiftWidth n))
      (Reg (q1TransferShiftWidth n)) ℂ)
      (reflectionCompile (q1TransferShiftSteps n)) (q1TransferShiftEmbed n ψ) =
    ∑ z : Bool × Bool × Reg n, ψ z • Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftInput n z.1 z.2.1
      (q1TransferShiftOutput n z.1 z.2.1 z.2.2)) := by
  unfold q1TransferShiftEmbed
  rw [run_reflectionCompile_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [run_reflectionCompile_smul, q1_transfer_shift_basis]

end QuantumAlgorithmResearch.RitzQuantumAccess
