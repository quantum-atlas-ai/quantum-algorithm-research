import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Physical routing of four already parsed Nat fields into two Pair inputs.

The four source fields are held in separate physical stacks.  A single finite
program emits them in the order `a,c,b,d`, drains each source stack, and leaves
two raw Pair-addition inputs.  This contract deliberately stops before either
Pair addition and before the raw front-end parser.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFourFieldPairRouting

inductive Slot where
  | arg (i : Fin 4)
  | temp
  | left
  | right
  deriving DecidableEq, Fintype

inductive Label where
  | emit (i : Fin 4) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label)
  | drain (i : Fin 4) (l : Fin 1)
  | done
  deriving DecidableEq, Fintype

instance : Inhabited Label := ⟨.emit 0 .count⟩
abbrev Local := Symbol
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local

def operands (a b c d : Bits) : Fin 4 → Bits
  | 0 => a | 1 => b | 2 => c | _ => d

def state (args : Fin 4 → Bits) (left right : Bits) : Slot → Bits
  | .arg i => args i
  | .temp => []
  | .left => left
  | .right => right

def leftTarget (i : Fin 4) : Bool := (i == 0) || (i == 2)
def target (i : Fin 4) : Slot := if leftTarget i then .left else .right
def emitCode (i : Fin 4) : Fin 3 → Slot
  | 0 => .arg i
  | 1 => .temp
  | _ => target i
def drainCode (i : Fin 4) : Fin 1 → Slot := fun _ => .arg i

def getIO (v : Local) : Symbol := v
def putIO (_v : Local) (x : Symbol) : Local := x

def afterEmit (i : Fin 4) : Label := .drain i 0
def afterDrain (i : Fin 4) : Label :=
  if i = 0 then .emit 2 .count
  else if i = 2 then .emit 1 .count
  else if i = 1 then .emit 3 .count
  else .done

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .emit i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (emitCode i) (Label.emit i) (afterEmit i)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l)
  | .drain i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (drainCode i) (Label.drain i) (afterDrain i)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .done => .halt

private theorem emitCode_inj (i : Fin 4) : Function.Injective (emitCode i) := by
  intro x y h
  fin_cases i <;> fin_cases x <;> fin_cases y <;> simp_all [emitCode, target, leftTarget]

private theorem drainCode_inj (i : Fin 4) : Function.Injective (drainCode i) := by
  intro x y h
  exact Subsingleton.elim _ _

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

private theorem emit_lift (i : Fin 4) (v : Local) (S T : Slot → Bits)
    (s t : Fin 3 → Bits) (last : Local) (budget : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program ⟨some .count, v, s⟩ ⟨none, last, t⟩ budget)
    (hS : ∀ k, S (emitCode i k) = s k)
    (hT : ∀ k, T (emitCode i k) = t k)
    (ho : ∀ j, (∀ k, emitCode i k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.emit i .count), v, S⟩
      ⟨some (afterEmit i), last, T⟩ budget := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hn, hnc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution (emitCode i) (Label.emit i)
    (afterEmit i) getIO putIO
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (emitCode i) S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at (emitCode i) S data (emitCode_inj i) k)
    (fun data k b => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update (emitCode i) S data (emitCode_inj i) k b)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program program (fun _ => rfl) v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same (emitCode i) S s (emitCode_inj i) hS
  have hf := frame_eq (emitCode i) (emitCode_inj i) S T t hT ho
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hi, hf, getIO, putIO] using hn
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hi, getIO, putIO]
      using hnc.trans_le hc

private theorem emit_call (i : Fin 4) (n : ℕ) (args : Fin 4 → Bits)
    (left right : Bits) (v : Local) (harg : args i = n.bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.emit i .count), v, state args left right⟩
      ⟨some (.drain i 0), putIO v none,
        state args (if leftTarget i then (natBits n).reverse ++ left else left)
          (if leftTarget i then right else (natBits n).reverse ++ right)⟩
      (100 * (1 + n.bits.length + left.length + right.length) ^ 2) := by
  have hr := (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.complete n (if leftTarget i then left else right) (getIO v)).1
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.clock_bound n (if leftTarget i then left else right) (getIO v)
  have hlen : (if leftTarget i then left else right).length ≤ left.length + right.length := by
    split_ifs <;> omega
  have hfee :
      100 * (1 + n.bits.length + (if leftTarget i then left else right).length) ^ 2 ≤
        100 * (1 + n.bits.length + left.length + right.length) ^ 2 := by
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    omega
  refine emit_lift i v (state args left right)
    (state args (if leftTarget i then (natBits n).reverse ++ left else left)
      (if leftTarget i then right else (natBits n).reverse ++ right))
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple n.bits [] (if leftTarget i then left else right))
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple n.bits []
      (List.reverse (natBits n) ++ if leftTarget i then left else right)) none
    (100 * (1 + n.bits.length + left.length + right.length) ^ 2)
    ⟨4 * n.bits.length + 5, hr, hc.trans hfee⟩ ?_ ?_ ?_
  · intro k
    fin_cases k
    · simpa [emitCode, state] using harg
    · rfl
    · by_cases hi : leftTarget i <;> simp [emitCode, target, state, hi]
  · intro k
    fin_cases k
    · simpa [emitCode, state] using harg
    · rfl
    · by_cases hi : leftTarget i <;> simp [emitCode, target, state, hi]
  · intro j hj
    cases j with
    | arg j => rfl
    | temp => rfl
    | left =>
      by_cases hi : leftTarget i
      · exact (hj 2 (by simp [emitCode, target, hi])).elim
      · simp [state, hi]
    | right =>
      by_cases hi : leftTarget i
      · simp [state, hi]
      · exact (hj 2 (by simp [emitCode, target, hi])).elim

private theorem drain_call (i : Fin 4) (args : Fin 4 → Bits)
    (left right : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.drain i 0), v, state args left right⟩
      ⟨some (afterDrain i), putIO v none,
        state (Function.update args i []) left right⟩
      ((args i).length ^ 2 + 3 * (args i).length + 3) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run (args i) (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock (args i) (getIO v)
  let code' : Fin 1 → Slot := fun _ => .arg i
  have hi : Function.Injective code' := by
    intro x y h
    exact Subsingleton.elim _ _
  have hS : ∀ k, state args left right (code' k) =
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack (args i) k := by
    intro k
    fin_cases k
    simp [code', state, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack]
  have hT : ∀ k, state (Function.update args i []) left right (code' k) =
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack [] k := by
    intro k
    fin_cases k
    simp [code', state, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack]
  obtain ⟨hn, hnc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code' (Label.drain i) (afterDrain i)
    getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code' (state args left right))
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code' (state args left right) data hi k)
    (fun data k b => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code' (state args left right) data hi k b)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram program (fun _ => rfl) v ((args i).length + 1) _ _ hr
  have hframe := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code' (state args left right)
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack (args i)) hi hS
  have hout := frame_eq code' hi (state args left right)
    (state (Function.update args i []) left right) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack []) hT
    (by
      intro j hj
      cases j with
      | arg j =>
        have hne : i ≠ j := fun h => hj 0 (by simp [code', h])
        simp [state, Function.update_of_ne (Ne.symm hne)]
      | temp => rfl
      | left => rfl
      | right => rfl)
  refine ⟨(args i).length + 1, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hframe, hout, getIO, putIO] using hn
  · have hclock :
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ((args i).length + 1)
          ⟨some (.drain i 0), v, state args left right⟩ =
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram ((args i).length + 1)
          ⟨some 0, getIO v, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack (args i)⟩ := by
      simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,
        Option.map_some, Option.getD_some, hframe, getIO, putIO] using hnc
    rw [hclock]
    exact hc.le

private theorem emit_fee {m r L : ℕ} (hm : m ≤ L) (hr : r ≤ 3 * (1 + L)) :
    100 * (1 + m + r) ^ 2 ≤ 10000 * (1 + L) ^ 2 := by
  have h : 1 + m + r ≤ 4 * (1 + L) := by omega
  have hp := Nat.pow_le_pow_left h 2
  nlinarith

private theorem drain_fee {m L : ℕ} (h : m ≤ L) :
    m ^ 2 + 3 * m + 3 ≤ 10 * (1 + L) ^ 2 := by
  have hp := Nat.pow_le_pow_left (Nat.add_le_add_left h 1) 2
  nlinarith

def output (a b c d : ℕ) : Bits × Bits :=
  ((natBits a ++ natBits c).reverse, (natBits b ++ natBits d).reverse)

set_option maxHeartbeats 5000000 in
theorem source_exec (a b c d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.emit 0 .count), default,
        state (operands a.bits b.bits c.bits d.bits) [] []⟩
      ⟨none, none,
        state (operands [] [] [] []) (output a b c d).1 (output a b c d).2⟩
      (100000 * (1 + (a.bits ++ b.bits ++ c.bits ++ d.bits).length) ^ 2) := by
  let args0 := operands a.bits b.bits c.bits d.bits
  let args1 := Function.update args0 0 []
  let args2 := Function.update args1 2 []
  let args3 := Function.update args2 1 []
  let args4 := Function.update args3 3 []
  let L := (a.bits ++ b.bits ++ c.bits ++ d.bits).length
  have hlen : L = a.bits.length + b.bits.length + c.bits.length + d.bits.length := by
    simp [L, List.length_append, Nat.add_assoc]
  have ha : a.bits.length ≤ L := by dsimp [L]; simp only [List.length_append]; omega
  have hb : b.bits.length ≤ L := by dsimp [L]; simp only [List.length_append]; omega
  have hc : c.bits.length ≤ L := by dsimp [L]; simp only [List.length_append]; omega
  have hd : d.bits.length ≤ L := by dsimp [L]; simp only [List.length_append]; omega
  have e0 := emit_call 0 a args0 [] [] default (by simp [args0, operands])
  have e0' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.emit 0 .count), default, state args0 [] []⟩
      ⟨some (.drain 0 0), none, state args0 (natBits a).reverse []⟩
      (100 * (1 + a.bits.length) ^ 2) := by
    simpa [state, leftTarget, putIO] using e0
  have d0 := drain_call 0 args0 (natBits a).reverse [] none
  have e1 := emit_call 2 c args1 (natBits a).reverse [] none
    (by simp [args1, args0, operands])
  have d1 := drain_call 2 args1 ((natBits c).reverse ++ (natBits a).reverse) [] none
  have e2 := emit_call 1 b args2 ((natBits c).reverse ++ (natBits a).reverse) [] none
    (by simp [args2, args1, args0, operands])
  have d2 := drain_call 1 args2 ((natBits c).reverse ++ (natBits a).reverse) (natBits b).reverse none
  have e3 := emit_call 3 d args3 ((natBits c).reverse ++ (natBits a).reverse) (natBits b).reverse none
    (by simp [args3, args2, args1, args0, operands])
  have d3 := drain_call 3 args3 ((natBits c).reverse ++ (natBits a).reverse)
    ((natBits d).reverse ++ (natBits b).reverse) none
  simp [leftTarget, afterDrain] at e1 e2 e3 d0 d1 d2 d3
  have ef : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .done, none, state args4 ((natBits c).reverse ++ (natBits a).reverse)
        ((natBits d).reverse ++ (natBits b).reverse)⟩
      ⟨none, none, state args4 ((natBits c).reverse ++ (natBits a).reverse)
        ((natBits d).reverse ++ (natBits b).reverse)⟩ 1 := ⟨1, rfl, le_rfl⟩
  have er01 := e0'.trans d0
  have er02 := er01.trans e1
  have er03 := er02.trans d1
  have er04 := er03.trans e2
  have er05 := er04.trans d2
  have er06 := er05.trans e3
  have er07 := er06.trans d3
  have er := er07.trans ef
  have hargs : args4 = operands [] [] [] [] := by
    funext i
    fin_cases i <;> simp [args4, args3, args2, args1, args0, operands]
  have hleft : (natBits c).reverse ++ (natBits a).reverse =
      (natBits a ++ natBits c).reverse := by simp [List.reverse_append]
  have hright : (natBits d).reverse ++ (natBits b).reverse =
      (natBits b ++ natBits d).reverse := by simp [List.reverse_append]
  have ha0 : (args0 0).length = a.bits.length := by simp [args0, operands]
  have ha1 : (args1 2).length = c.bits.length := by simp [args1, args0, operands]
  have ha2 : (args2 1).length = b.bits.length := by simp [args2, args1, args0, operands]
  have ha3 : (args3 3).length = d.bits.length := by simp [args3, args2, args1, args0, operands]
  simp only [ha0, ha1, ha2, ha3] at er
  have hbudget :
      4 * (10000 * (1 + L) ^ 2) + 4 * (10 * (1 + L) ^ 2) + 1 ≤
        100000 * (1 + L) ^ 2 := by nlinarith [show 0 ≤ (1 + L)^2 by positivity]
  rw [hargs, hleft, hright] at er
  apply er.mono
  have h0 := emit_fee ha (by omega : 0 ≤ 3 * (1 + L))
  have h1raw : (natBits a).length ≤ 3 * (1 + L) := by
    simpa only [natBits_length] using (show 2 * a.bits.length + 1 ≤ 3 * (1 + L) by omega)
  have h1 := emit_fee hc h1raw
  have h2 := emit_fee hb (by omega : 0 ≤ 3 * (1 + L))
  have h3raw : (natBits b).length ≤ 3 * (1 + L) := by
    simpa only [natBits_length] using (show 2 * b.bits.length + 1 ≤ 3 * (1 + L) by omega)
  have h3 := emit_fee hd h3raw
  have hAC : (natBits c).length + (natBits a).length ≤ 3 * (1 + L) := by
    simp only [natBits_length]
    omega
  have hABC : (natBits c).length + (natBits a).length + (natBits b).length ≤
      3 * (1 + L) := by
    simp only [natBits_length]
    omega
  have h2' := emit_fee hb hAC
  have h3' := emit_fee hd hABC
  have q0 := drain_fee ha
  have q1 := drain_fee hb
  have q2 := drain_fee hc
  have q3 := drain_fee hd
  dsimp [L] at h0 h1 h2 h3 q0 q1 q2 q3 hbudget ⊢
  nlinarith only [h0, h1, h2', h3', q0, q1, q2, q3, hbudget]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFourFieldPairRouting
