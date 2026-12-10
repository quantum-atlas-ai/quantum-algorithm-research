import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionFieldsProgram
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! A paid reader for the six canonical fields emitted by the product machine.

The reader consumes one variable-length tape of consecutive `natBits` fields,
keeps the six parsed value stacks, and then calls the already verified
six-field numerator/denominator consumer.  The product producer's output ABI
is supplied by `PaidFractionAdditionFieldsProgram.product_output_eq_input`;
this file proves the physical reader and consumer execution separately from
that representation equality.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionTapeReader
open PaidFractionAdditionFieldsProgram
open PaidFractionAdditionAddBridge
open PaidFourFieldPairAdditionProgram PaidFourFieldPairRouting

inductive Slot where
  | raw | reader | markers | payload | encoded | temp
  | arg (i : Fin 6)
  | consumer (k : PaidFractionAdditionFieldsProgram.Slot)
  deriving DecidableEq, Fintype

inductive Label where
  | start (l : Fin 1)
  | read (i : Fin 6) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label)
  | drain (i : Fin 6) (l : Fin 1)
  | consumer (l : PaidFractionAdditionFieldsProgram.Label)
  | done
  deriving DecidableEq, Fintype

instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local × PaidFractionAdditionFieldsProgram.Local
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local

def operands (a b c d e f : Bits) : Fin 6 → Bits
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

def input (a b c d e f : ℕ) : Bits :=
  natBits a ++ (natBits b ++ (natBits c ++
    (natBits d ++ (natBits e ++ natBits f))))

def state (raw reader encoded temp : Bits) (args : Fin 6 → Bits)
    (child : PaidFractionAdditionFieldsProgram.Slot → Bits) : Slot → Bits
  | .raw => raw | .reader => reader | .markers | .payload => []
  | .temp => temp | .encoded => encoded
  | .arg i => args i
  | .consumer (.arg _) => []
  | .consumer (.child k) => child (.child k)

def readLast (n : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local :=
  ((true, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none), none)

def getRead (v : Local) := v.1
def putRead (v : Local) (x : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local := (x, v.2)
def getIO (v : Local) : Symbol := v.1.2
def putIO (v : Local) (x : Symbol) : Local := ((v.1.1, x), v.2)
def getConsumer (v : Local) := v.2
def putConsumer (v : Local) (x : PaidFractionAdditionFieldsProgram.Local) : Local := (v.1, x)

def consumerCode : PaidFractionAdditionFieldsProgram.Slot → Slot
  | .arg i => .arg i
  | .child k => .consumer (.child k)

def startCode : Fin 2 → Slot
  | 0 => .raw | _ => .reader

def argCode (i : Fin 6) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Slot
  | .reader => .reader | .markers => .markers | .payload => .payload
  | .value => .arg i | .temporary => .temp | .output => .encoded

def drainCode (_i : Fin 6) : Fin 1 → Slot := fun _ => .encoded

def afterRead (i : Fin 6) : Label :=
  .drain i 0

def afterDrain (i : Fin 6) : Label :=
  if h : i.val + 1 < 6 then .read ⟨i.val + 1, h⟩ (.read .unary)
  else .consumer (.child (.route (.emit 0 .count)))

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .start l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.read 0 (.read .unary))
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .read i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (argCode i) (Label.read i) (afterRead i)
      getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
  | .drain i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (drainCode i) (Label.drain i) (afterDrain i)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .consumer l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt consumerCode Label.consumer .done
      getConsumer putConsumer (PaidFractionAdditionFieldsProgram.program l)
  | .done => .load (fun _ => default) .halt

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases h : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := h
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using h)]
    exact (ho j (by simpa using h)).symm

private theorem lift {K Λ σ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label)
    (ret : Label) (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v x, get (put v x) = x) (hp : ∀ v x y, put (put v x) y = put v y)
    (hs : ∀ v, put v (get v) = v)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (v : Local) (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ)
    (budget : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l, get v, s⟩ ⟨none, last, t⟩ budget)
    (hS : ∀ k, S (code k) = s k) (hT : ∀ k, T (code k) = t k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), v, S⟩
      ⟨some ret, put v last, T⟩ budget := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hn, hnc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k b => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k b)
    hg hp M program hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hs, hi, hf] using hn
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi]
      using hnc.trans_le hc

private theorem startCode_inj : Function.Injective startCode := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all [startCode]

private theorem argCode_inj (i : Fin 6) : Function.Injective (argCode i) := by
  intro x y h
  cases x <;> cases y <;> simp_all [argCode]

private theorem consumerCode_inj : Function.Injective consumerCode := by
  intro x y h
  cases x with
  | arg i =>
    cases y with
    | arg j => cases h; rfl
    | child k => cases h
  | child k =>
    cases y with
    | arg i => cases h
    | child l => cases h; rfl

private theorem start_call (bits : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.start 0), v, state bits.reverse [] [] [] (fun _ => []) (fun _ => [])⟩
      ⟨some (.read 0 (.read .unary)), putIO v none,
        state [] bits [] [] (fun _ => []) (fun _ => [])⟩
      (20 * (1 + bits.length) ^ 2) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] (getIO v)
  simp only [List.length_reverse, List.length_nil, Nat.add_zero, List.reverse_reverse,
    List.append_nil] at hr hc
  refine lift startCode startCode_inj Label.start (.read 0 (.read .unary))
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) v _ _ _ _ _ _ _
    ⟨bits.length + 1, hr, hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj
    cases j with
    | raw => exact (hj 0 rfl).elim
    | reader => exact (hj 1 rfl).elim
    | markers | payload | encoded | temp | arg _ => rfl
    | consumer k => cases k <;> rfl

private theorem read_call (i : Fin 6) (n : ℕ) (tail : Bits)
    (args : Fin 6 → Bits) (child : PaidFractionAdditionFieldsProgram.Slot → Bits)
    (v : Local) (harg : args i = []) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read i (.read .unary)), v,
        state [] (natBits n ++ tail) [] [] args child⟩
      ⟨some (afterRead i), putRead v (readLast n),
        state [] tail (natBits n).reverse [] (Function.update args i n.bits) child⟩
      (500 * (1 + (natBits n ++ tail).length) ^ 2) := by
  obtain ⟨ticks, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete n tail [] (getRead v)
  refine lift (argCode i) (argCode_inj i) (Label.read i) (afterRead i)
    getRead putRead (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _ => rfl) v _ _ _ _ _ _ _ ⟨ticks, hr, hc⟩ ?_ ?_ ?_
  · intro k; cases k <;> simp [argCode, state, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store, harg]
  · intro k; cases k <;> simp [argCode, state, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store]
  · intro j hj
    cases j with
    | raw => rfl
    | reader => exact (hj .reader rfl).elim
    | markers => exact (hj .markers rfl).elim
    | payload => exact (hj .payload rfl).elim
    | encoded => exact (hj .output rfl).elim
    | temp => exact (hj .temporary rfl).elim
    | arg k =>
      by_cases hki : k = i
      · exact (hj .value (by simp [argCode, hki])).elim
      · change Function.update args i n.bits k = args k
        simp [Function.update, hki]
    | consumer k => cases k with
      | arg _ => rfl
      | child _ => rfl

private theorem drain_call (i : Fin 6) (reader encoded : Bits)
    (args : Fin 6 → Bits) (child : PaidFractionAdditionFieldsProgram.Slot → Bits)
    (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.drain i 0), v, state [] reader encoded [] args child⟩
      ⟨some (afterDrain i), putIO v none, state [] reader [] [] args child⟩
      (encoded.length ^ 2 + 3 * encoded.length + 3) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run encoded (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock encoded (getIO v)
  refine lift (drainCode i) (fun _ _ _ => Subsingleton.elim _ _)
    (Label.drain i) (afterDrain i) getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _ => rfl) v _ _ _ _ _ _ _
    ⟨encoded.length + 1, hr, hc.le⟩ ?_ ?_ ?_
  · intro k; fin_cases k; rfl
  · intro k; fin_cases k; rfl
  · intro j hj
    cases j with
    | raw | reader | markers | payload | temp => rfl
    | encoded => exact (hj 0 rfl).elim
    | arg i => rfl
    | consumer k => cases k <;> rfl

private theorem consumer_call (args args' : Fin 6 → Bits)
    (physical physical' : PaidFractionAdditionFieldsProgram.Slot → Bits)
    (s t : PaidFractionAdditionFieldsProgram.Slot → Bits) (v : Local)
    (hs : ∀ i, s (.arg i) = args i) (ht : ∀ i, t (.arg i) = args' i)
    (hsChild : ∀ k, physical (.child k) = s (.child k))
    (htChild : ∀ k, physical' (.child k) = t (.child k))
    (budget : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionAdditionFieldsProgram.program
      ⟨some (.child (.route (.emit 0 .count))), getConsumer v,
        s⟩ ⟨none, default, t⟩ budget) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.consumer (.child (.route (.emit 0 .count)))), v,
        state [] [] [] [] args physical⟩
      ⟨some .done, putConsumer v default, state [] [] [] [] args' physical'⟩ budget := by
  refine lift consumerCode consumerCode_inj Label.consumer .done
    getConsumer putConsumer (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidFractionAdditionFieldsProgram.program (fun _ => rfl) v _ _ _ _ _ _ _ e ?_ ?_ ?_
  · intro k
    cases k with
    | arg i => exact (hs i).symm
    | child k =>
      change physical (.child k) = s (.child k)
      exact hsChild k
  · intro k
    cases k with
    | arg i => exact (ht i).symm
    | child k =>
      change physical' (.child k) = t (.child k)
      exact htChild k
  · intro j hj
    cases j with
    | raw | reader | markers | payload | encoded | temp => rfl
    | arg i => exact (hj (.arg i) rfl).elim
    | consumer k =>
      cases k with
      | arg i => rfl
      | child k => exact (hj (.child k) rfl).elim

private theorem done_step (S : Slot → Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, v, S⟩
      ⟨none, default, S⟩ 1 := ⟨1, rfl, le_rfl⟩

private theorem sq_cube {m L : ℕ} (h : m ≤ L) :
    (1 + m) ^ 2 ≤ (1 + L) ^ 3 :=
  (Nat.pow_le_pow_left (Nat.add_le_add_left h 1) 2).trans
    (Nat.pow_le_pow_right (by omega : 0 < 1 + L) (by decide : 2 ≤ 3))

private theorem read_fee {m L : ℕ} (h : m ≤ L) :
    500 * (1 + m) ^ 2 ≤ 500 * (1 + L) ^ 3 := by
  exact Nat.mul_le_mul_left 500 (sq_cube h)

private theorem drain_fee {m L : ℕ} (h : m ≤ L) :
    m ^ 2 + 3 * m + 3 ≤ 10 * (1 + L) ^ 3 := by
  have hs := sq_cube h
  have hp : 0 < (1 + L) ^ 3 := by positivity
  nlinarith only [hs, hp]

def fieldsEmptyChild : PaidFourFieldPairAdditionProgram.Slot → Bits :=
  PaidFourFieldPairAdditionProgram.state
    (PaidFourFieldPairRouting.operands [] [] [] []) [] [] [] []

def fieldsEmptyInput (a b c d e f : ℕ) :
    PaidFractionAdditionFieldsProgram.Slot → Bits :=
  PaidFractionAdditionFieldsProgram.state
    (PaidFractionAdditionFieldsProgram.operands
      a.bits b.bits c.bits d.bits e.bits f.bits)
    fieldsEmptyChild

def fieldsOutput (a b c d e f : ℕ) :
    PaidFractionAdditionFieldsProgram.Slot → Bits :=
  PaidFractionAdditionFieldsProgram.state
    (PaidFractionAdditionFieldsProgram.operands [] [] [] [] e.bits f.bits)
    (PaidFractionAdditionFieldsProgram.finalChildState
      fieldsEmptyChild
      (PaidFourFieldPairAdditionProgram.state
        (PaidFourFieldPairRouting.operands [] [] [] []) [] []
        (natBits (a + c)).reverse (natBits (b + d)).reverse))

theorem source_exec (a b c d e f : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      (TM2.init Slot.raw (input a b c d e f).reverse)
      ⟨none, default,
        state [] [] [] [] (operands [] [] [] [] e.bits f.bits)
          (fieldsOutput a b c d e f)⟩
      (1003080 * (1 + (input a b c d e f).length) ^ 3 + 2) := by
  let bits := input a b c d e f
  let args0 : Fin 6 → Bits := fun _ => []
  let args1 := Function.update args0 0 a.bits
  let args2 := Function.update args1 1 b.bits
  let args3 := Function.update args2 2 c.bits
  let args4 := Function.update args3 3 d.bits
  let args5 := Function.update args4 4 e.bits
  let args6 := Function.update args5 5 f.bits
  let argsE := operands [] [] [] [] e.bits f.bits
  let child0 : PaidFractionAdditionFieldsProgram.Slot → Bits := fun _ => []
  let childT := fieldsOutput a b c d e f
  let v0 : Local := default
  let u0 := putIO v0 none
  let v1 := putRead u0 (readLast a)
  let u1 := putIO v1 none
  let v2 := putRead u1 (readLast b)
  let u2 := putIO v2 none
  let v3 := putRead u2 (readLast c)
  let u3 := putIO v3 none
  let v4 := putRead u3 (readLast d)
  let u4 := putIO v4 none
  let v5 := putRead u4 (readLast e)
  let u5 := putIO v5 none
  let v6 := putRead u5 (readLast f)
  let u6 := putIO v6 none
  have e0 := start_call bits v0
  simp [bits] at e0
  have e1 := read_call 0 a
    (natBits b ++ (natBits c ++ (natBits d ++ (natBits e ++ (natBits f)))))
    args0 child0 u0 (by rfl)
  have e2 := read_call 1 b
    (natBits c ++ (natBits d ++ (natBits e ++ natBits f)))
    args1 child0 u1 (by rfl)
  have e3 := read_call 2 c
    (natBits d ++ (natBits e ++ natBits f))
    args2 child0 u2 (by rfl)
  have e4 := read_call 3 d
    (natBits e ++ natBits f) args3 child0 u3 (by rfl)
  have e5 := read_call 4 e (natBits f) args4 child0 u4 (by rfl)
  have e6 := read_call 5 f [] args5 child0 u5 (by rfl)
  have d0 := drain_call 0
    (natBits b ++ (natBits c ++ (natBits d ++ (natBits e ++ (natBits f)))))
    (natBits a).reverse args1 child0 v1
  have d1 := drain_call 1
    (natBits c ++ (natBits d ++ (natBits e ++ natBits f)))
    (natBits b).reverse args2 child0 v2
  have d2 := drain_call 2
    (natBits d ++ (natBits e ++ natBits f))
    (natBits c).reverse args3 child0 v3
  have d3 := drain_call 3 (natBits e ++ natBits f)
    (natBits d).reverse args4 child0 v4
  have d4 := drain_call 4 (natBits f) (natBits e).reverse args5 child0 v5
  have d5 := drain_call 5 [] (natBits f).reverse args6 child0 v6
  simp [afterDrain, args0, args1, args2, args3, args4, args5, args6,
    u0, u1, u2, u3, u4, u5, v1, v2, v3, v4, v5, v6, readLast] at e1 e2 e3 e4 e5 e6 d0 d1 d2 d3 d4 d5
  let L := (input a b c d e f).length
  have e1' := e1.mono (read_fee (L := L) (by
    dsimp [L, input]
    simp only [List.length_append]
    omega))
  have e2' := e2.mono (read_fee (L := L) (by
    dsimp [L, input]
    simp only [List.length_append]
    omega))
  have e3' := e3.mono (read_fee (L := L) (by
    dsimp [L, input]
    simp only [List.length_append]
    omega))
  have e4' := e4.mono (read_fee (L := L) (by
    dsimp [L, input]
    simp only [List.length_append]
    omega))
  have e5' := e5.mono (read_fee (L := L) (by
    dsimp [L, input]
    simp only [List.length_append]
    omega))
  have e6' := e6.mono (read_fee (L := L) (by
    dsimp [L, input]
    simp only [List.length_append]
    omega))
  have d0' := d0.mono (drain_fee (L := L) (by
    dsimp [L, input]
    simp only [List.length_append, List.length_reverse, natBits_length]
    omega))
  have d1' := d1.mono (drain_fee (L := L) (by
    dsimp [L, input]
    simp only [List.length_append, List.length_reverse, natBits_length]
    omega))
  have d2' := d2.mono (drain_fee (L := L) (by
    dsimp [L, input]
    simp only [List.length_append, List.length_reverse, natBits_length]
    omega))
  have d3' := d3.mono (drain_fee (L := L) (by
    dsimp [L, input]
    simp only [List.length_append, List.length_reverse, natBits_length]
    omega))
  have d4' := d4.mono (drain_fee (L := L) (by
    dsimp [L, input]
    simp only [List.length_append, List.length_reverse, natBits_length]
    omega))
  have d5' := d5.mono (drain_fee (L := L) (by
    dsimp [L, input]
    simp only [List.length_append, List.length_reverse, natBits_length]
    omega))
  have e0' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.start 0), v0,
        state (input a b c d e f).reverse [] [] []
          (fun _ => []) (fun _ => [])⟩
      ⟨some (.read 0 (.read .unary)), putIO v0 none,
        state [] (input a b c d e f) [] [] args0 child0⟩
      (20 * (1 + (input a b c d e f).length) ^ 2) := by
    simpa [args0, child0, bits, input, state, operands] using e0
  have e01 := e0'.trans e1'
  have e02 := e01.trans d0'
  have e03 := e02.trans e2'
  have e04 := e03.trans d1'
  have e05 := e04.trans e3'
  have e06 := e05.trans d2'
  have e07 := e06.trans e4'
  have e08 := e07.trans d3'
  have e09 := e08.trans e5'
  have e10 := e09.trans d4'
  have e11 := e10.trans e6'
  have e12 := e11.trans d5'
  let cbudget :=
    1000000 * (1 +
      (a.bits ++ b.bits ++ c.bits ++ d.bits ++ e.bits ++ f.bits).length) ^ 2 + 1
  have ce' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionAdditionFieldsProgram.program
      ⟨some (.child (.route (.emit 0 .count))), default,
        fieldsEmptyInput a b c d e f⟩
      ⟨none, default, fieldsOutput a b c d e f⟩ cbudget := by
    simpa [cbudget, fieldsEmptyInput, fieldsOutput, fieldsEmptyChild, childT,
      List.length_append,
      PaidFractionAdditionFieldsProgram.state,
      PaidFourFieldPairAdditionProgram.state,
      PaidFourFieldPairRouting.state] using
      (PaidFractionAdditionFieldsProgram.source_exec_empty_child a b c d e f)
  have ec := consumer_call args6 argsE child0 childT
    (fieldsEmptyInput a b c d e f) childT u6
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;> rfl)
    (by
      intro k
      cases k with
      | route k =>
        cases k with
        | arg i => fin_cases i <;> simp [child0, fieldsEmptyInput, fieldsEmptyChild,
            PaidFractionAdditionFieldsProgram.state,
            PaidFourFieldPairAdditionProgram.state,
            PaidFourFieldPairRouting.state,
            PaidFourFieldPairRouting.operands]
        | temp | left | right => rfl
      | leftWork k => cases k <;> rfl
      | rightWork k => cases k <;> rfl)
    (by intro k; rfl)
    cbudget ce'
  have er := e12.trans ec
  have ed := er.trans (done_step
    (state [] [] [] [] argsE childT) (putConsumer u6 default))
  have hi : (TM2.init Slot.raw bits.reverse : Config) =
      ⟨some (.start 0), default,
        state bits.reverse [] [] [] args0 child0⟩ := by
    change (⟨some (.start 0), default,
      Function.update (fun _ => []) Slot.raw bits.reverse⟩ : Config) = _
    congr 1
    funext j
    cases j with
    | raw => rfl
    | reader | markers | payload | encoded | temp => rfl
    | arg i => fin_cases i <;> rfl
    | consumer k => cases k with
      | arg i => rfl
      | child k => cases k <;> rfl
  rw [hi]
  have hstart : 20 * (1 + L) ^ 2 ≤ 20 * (1 + L) ^ 3 := by
    exact Nat.mul_le_mul_left 20 (sq_cube (m := L) (L := L) (le_refl L))
  have hstart' :
      20 * (1 + (input a b c d e f).length) ^ 2 ≤
        20 * (1 + (input a b c d e f).length) ^ 3 := by
    simpa [L] using hstart
  have hconsumer :
      1000000 * (1 +
        (a.bits ++ b.bits ++ c.bits ++ d.bits ++ e.bits ++ f.bits).length) ^ 2 + 1 ≤
      1000000 * (1 + L) ^ 3 + 1 := by
    have hlen :
        (a.bits ++ b.bits ++ c.bits ++ d.bits ++ e.bits ++ f.bits).length ≤ L := by
      dsimp [L, input]
      simp only [List.length_append, natBits_length]
      omega
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left 1000000
    exact sq_cube hlen
  apply ed.mono
  dsimp [L] at *
  omega

theorem product_source_exec (a b c d e f g h : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      (TM2.init Slot.raw
        (PaidFractionAdditionFieldsProgram.productInput a b c d e f g h).reverse)
      ⟨none, default,
        state [] [] [] []
          (operands [] [] [] [] (c * g + d * h).bits (c * h + d * g).bits)
          (fieldsOutput
            (leftFirst a b c d e f g h)
            (leftSecond a b c d e f g h)
            (rightFirst a b c d e f g h)
            (rightSecond a b c d e f g h)
            (c * g + d * h) (c * h + d * g))⟩
      (1003080 * (1 +
        (PaidFractionAdditionFieldsProgram.productInput a b c d e f g h).length) ^ 3 + 2) := by
  simpa [PaidFractionAdditionFieldsProgram.productInput,
    PaidFractionAdditionFieldsProgram.input, input,
    List.reverse_append, List.append_assoc] using
    (source_exec
      (leftFirst a b c d e f g h)
      (leftSecond a b c d e f g h)
      (rightFirst a b c d e f g h)
      (rightSecond a b c d e f g h)
      (c * g + d * h) (c * h + d * g))

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionTapeReader
