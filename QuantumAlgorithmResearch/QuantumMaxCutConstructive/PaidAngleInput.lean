import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Split the original angle parameters by actual canonical-field reads.

The sole input has q, r, t and d in their original order. The first three
fields are read and re-emitted, with each retained binary value drained.
The original precision suffix is transferred without generating a new word.
Only the three specified reverse output banks remain after halting.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidAngleInput

set_option backward.isDefEq.respectTransparency false in
inductive Slot where
  | raw | reader | markers | payload | value | temporary | q | index | precision
  deriving DecidableEq, Fintype
inductive Label where
  | start (l : Fin 1) | read (i : Fin 3) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label)
  | drain (i : Fin 3) (l : Fin 1) | transfer (l : Fin 1) | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local × Symbol
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev qSlot : Slot := .q
abbrev indexSlot : Slot := .index
abbrev precisionSlot : Slot := .precision
def getRead (v : Local) := v.1
def putRead (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local := (w, v.2)
def getIO (v : Local) := v.2
def putIO (v : Local) (w : Symbol) : Local := (v.1, w)
def startCode : Fin 2 → Slot | 0 => .raw | _ => .reader
def readCode (i : Fin 3) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Slot
  | .reader => .reader | .markers => .markers | .payload => .payload | .value => .value
  | .temporary => .temporary | .output => if i = 0 then .q else .index
def transferCode : Fin 2 → Slot | 0 => .reader | _ => .precision
def afterDrain (i : Fin 3) : Label :=
  if h : i.val + 1 < 3 then .read ⟨i.val + 1, h⟩ (.read .unary) else .transfer 0
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .start l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.read 0 (.read .unary))
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .read i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (readCode i) (Label.read i) (.drain i 0)
      getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
  | .drain i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => .value) (Label.drain i) (afterDrain i)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .transfer l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer .done
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .done => .load (fun _ => default) .halt
def state (raw reader value q index precision : Bits) : Slot → Bits
  | .raw => raw | .reader => reader | .value => value | .q => q | .index => index
  | .precision => precision | _ => []
def input (q r t d : ℕ) : Bits := natBits q ++ (natBits r ++ (natBits t ++ natBits d))
def initial (q r t d : ℕ) : Config := TM2.init .raw (input q r t d).reverse
def finalState (q r t d : ℕ) : Slot → Bits :=
  state [] [] [] (natBits q).reverse (natBits r ++ natBits t).reverse (natBits d).reverse
def drainBudget (n : ℕ) : ℕ := n.bits.length ^ 2 + 3 * n.bits.length + 3
def budget (q r t d : ℕ) : ℕ :=
  1540 * (1 + (input q r t d).length) ^ 2 + drainBudget q + drainBudget r + drainBudget t + 1

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases hj : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
    exact (ho j (by simpa using hj)).symm

private theorem lift {K Λ σ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label) (ret : Label)
    (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v w, get (put v w) = w) (hp : ∀ v w z, put (put v w) z = put v z)
    (hs : ∀ v, put v (get v) = v)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (v : Local) (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ) (allowance : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l, get v, s⟩ ⟨none, last, t⟩ allowance)
    (hS : ∀ k, S (code k) = s k) (hT : ∀ k, T (code k) = t k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), v, S⟩ ⟨some ret, put v last, T⟩ allowance := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S) (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bit => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bit)
    hg hp M program hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hs, hi, hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi] using hC.trans_le hc

private theorem startCode_inj : Function.Injective startCode := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [startCode]
private theorem readCode_inj (i : Fin 3) : Function.Injective (readCode i) := by
  intro a b h
  by_cases hi : i = 0 <;> cases a <;> cases b <;> simp_all [readCode]
private theorem transferCode_inj : Function.Injective transferCode := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [transferCode]
def readLast (n : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local := ((true, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none), none)

theorem start_call (bits : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init .raw bits.reverse)
      ⟨some (.read 0 (.read .unary)), default, state [] bits [] [] [] []⟩
      (20 * (1 + bits.length) ^ 2) := by
  have hi : (TM2.init .raw bits.reverse : Config) =
      ⟨some (.start 0), default, state bits.reverse [] [] [] [] []⟩ := by
    change (⟨some (.start 0), default, Function.update (fun _ => []) .raw bits.reverse⟩ : Config) = _
    congr 1
    funext k; cases k <;> simp [state]
  rw [hi]
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] (getIO default)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] (getIO default)
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, List.length_nil, Nat.add_zero] at hr hc
  refine lift startCode startCode_inj Label.start (.read 0 (.read .unary)) getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl)
    default _ _ _ _ _ _ _ ⟨bits.length + 1, hr, hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj; cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim

theorem read_call (i : Fin 3) (n : ℕ) (tail q index : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read i (.read .unary)), v, state [] (natBits n ++ tail) [] q index []⟩
      ⟨some (.drain i 0), putRead v (readLast n), state [] tail n.bits
        (if i = 0 then (natBits n).reverse ++ q else q)
        (if i = 0 then index else (natBits n).reverse ++ index) []⟩
      (500 * (1 + (natBits n ++ tail).length + (if i = 0 then q else index).length) ^ 2) := by
  obtain ⟨ticks, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete n tail (if i = 0 then q else index) (getRead v)
  refine lift (readCode i) (readCode_inj i) (Label.read i) (.drain i 0)
    getRead putRead (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _ => rfl) v _ _ _ _ _ _ _ ⟨ticks, hr, hc⟩ ?_ ?_ ?_
  · intro k; by_cases hi : i = 0 <;> cases k <;> simp [readCode, state, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store, hi]
  · intro k; by_cases hi : i = 0 <;> cases k <;> simp [readCode, state, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store, hi]
  · intro j hj
    cases j with
    | reader => exact (hj .reader rfl).elim
    | value => exact (hj .value rfl).elim
    | q =>
      by_cases hi : i = 0
      · exact (hj .output (by simp [readCode, hi])).elim
      · simp [state, hi]
    | index =>
      by_cases hi : i = 0
      · simp [state, hi]
      · exact (hj .output (by simp [readCode, hi])).elim
    | _ => rfl

theorem drain_call (i : Fin 3) (n : ℕ) (reader q index : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.drain i 0), v, state [] reader n.bits q index []⟩
      ⟨some (afterDrain i), putIO v none, state [] reader [] q index []⟩ (drainBudget n) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run n.bits (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock n.bits (getIO v)
  refine lift (fun _ : Fin 1 => .value) (fun _ _ _ => Subsingleton.elim _ _)
    (Label.drain i) (afterDrain i) getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _ => rfl)
    v _ _ _ _ _ _ _ ⟨n.bits.length + 1, hr, hc.le⟩ ?_ ?_ ?_
  · intro k; fin_cases k; rfl
  · intro k; fin_cases k; rfl
  · intro j hj; cases j <;> first | rfl | exact (hj 0 rfl).elim

theorem transfer_call (tail q index : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.transfer 0), v, state [] tail [] q index []⟩
      ⟨some .done, putIO v none, state [] [] [] q index tail.reverse⟩
      (20 * (1 + tail.length) ^ 2) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run tail [] (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock tail [] (getIO v)
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at hr hc
  refine lift transferCode transferCode_inj Label.transfer .done getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl)
    v _ _ _ _ _ _ _ ⟨tail.length + 1, hr, hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj; cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim

theorem source_exec (q r t d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial q r t d) ⟨none, default, finalState q r t d⟩ (budget q r t d) := by
  let P := (1 + (input q r t d).length) ^ 2
  let R := natBits r ++ (natBits t ++ natBits d)
  let T := natBits t ++ natBits d
  let v1 := putRead default (readLast q)
  let v2 := putRead v1 (readLast r)
  let v3 := putRead v2 (readLast t)
  have hR : 1 + R.length ≤ 1 + (input q r t d).length := by
    simp only [R, input, List.length_append]; omega
  have hT : 1 + T.length + (natBits r).reverse.length ≤ 1 + (input q r t d).length := by
    simp only [T, input, List.length_append, List.length_reverse]; omega
  have hD : 1 + (natBits d).length ≤ 1 + (input q r t d).length := by
    simp only [input, List.length_append]; omega
  have e0 := start_call (input q r t d)
  have e1 := read_call 0 q R [] [] default
  have e2 := drain_call 0 q R (natBits q).reverse [] v1
  have e3 := (read_call 1 r T (natBits q).reverse [] v1).mono
    (by
      change 500 * (1 + R.length) ^ 2 ≤ 500 * P
      exact Nat.mul_le_mul_left 500 (Nat.pow_le_pow_left hR 2))
  have e4 := drain_call 1 r T (natBits q).reverse (natBits r).reverse v2
  have e5 := (read_call 2 t (natBits d) (natBits q).reverse (natBits r).reverse v2).mono
    (Nat.mul_le_mul_left 500 (Nat.pow_le_pow_left hT 2))
  have e6 := drain_call 2 t (natBits d) (natBits q).reverse
    ((natBits t).reverse ++ (natBits r).reverse) v3
  have e7 := (transfer_call (natBits d) (natBits q).reverse
    ((natBits t).reverse ++ (natBits r).reverse) v3).mono
    (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hD 2))
  have e8 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .done, v3, finalState q r t d⟩ ⟨none, default, finalState q r t d⟩ 1 := ⟨1, rfl, le_rfl⟩
  have e01 := e0.trans e1
  have e02 := e01.trans (by simpa [v1, putRead, putIO] using e2)
  have e03 := e02.trans e3
  have e04 := e03.trans (by simpa [v2, putRead, putIO] using e4)
  have e05 := e04.trans e5
  have e06 := e05.trans e6
  have e07 := e06.trans e7
  have ee := e07.trans (by simpa [finalState, List.reverse_append, v1, v2, v3,
    putRead, putIO] using! e8)
  have hf : finalState q r t d = state [] [] [] (natBits q).reverse
      ((natBits t).reverse ++ (natBits r).reverse) (natBits d).reverse := by
    simp only [finalState, List.reverse_append]
  rw [hf]
  apply ee.mono
  change 20 * P + 500 * P + drainBudget q + 500 * P + drainBudget r +
    500 * P + drainBudget t + 20 * P + 1 ≤ 1540 * P + drainBudget q + drainBudget r + drainBudget t + 1
  omega

theorem finalState_eq_updates (q r t d : ℕ) : finalState q r t d =
    Function.update (Function.update (Function.update (fun _ => []) qSlot (natBits q).reverse)
      indexSlot (natBits r ++ natBits t).reverse) precisionSlot (natBits d).reverse := by
  funext k; cases k <;> simp [finalState, state, qSlot, indexSlot, precisionSlot]

def budgetCoefficient : ℕ := 2000
theorem budget_bound (q r t d : ℕ) :
    budget q r t d ≤ budgetCoefficient * (1 + (input q r t d).length) ^ 2 := by
  let N := (input q r t d).length
  have hq : q.bits.length ≤ N := by simp only [N, input, List.length_append, natBits_length]; omega
  have hr : r.bits.length ≤ N := by simp only [N, input, List.length_append, natBits_length]; omega
  have ht : t.bits.length ≤ N := by simp only [N, input, List.length_append, natBits_length]; omega
  have hq2 := Nat.pow_le_pow_left hq 2
  have hr2 := Nat.pow_le_pow_left hr 2
  have ht2 := Nat.pow_le_pow_left ht 2
  change 1540 * (1 + N) ^ 2 + (q.bits.length ^ 2 + 3 * q.bits.length + 3) +
    (r.bits.length ^ 2 + 3 * r.bits.length + 3) + (t.bits.length ^ 2 + 3 * t.bits.length + 3) + 1 ≤
      2000 * (1 + N) ^ 2
  nlinarith only [hq, hr, ht, hq2, hr2, ht2, Nat.zero_le N]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidAngleInput
