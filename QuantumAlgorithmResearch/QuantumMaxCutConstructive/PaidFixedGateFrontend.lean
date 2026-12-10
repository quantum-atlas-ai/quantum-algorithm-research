import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedGateRecordLoop
import Qatlib.Concepts.UniformBqp.FiniteGateWord.QmaCompleteness
open Qatlib.Concepts.UniformBqp.FiniteGateWord
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.LengthCounter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Preparation
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ValidatorInput

/-! # Paid width, count and character-fuel preparation

One finite source program converts unary width, preserves the original word,
constructs fuel, checks the count header and reverses its binary payload.
Its output banks are the supplied data required by PaidFixedGateRecordLoop.
Whole-decoder output/cleanup and the final uniform TM0 composition are separate.
-/

set_option autoImplicit false
open Turing

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedGateFrontend
open FiniteAlgorithmContract

inductive Slot where
  | reader | unary | width | binary | temp | markers | payload | count | original | fuel
  deriving DecidableEq, Fintype
structure Banks where
  reader : Bits := []
  unary : Bits := []
  width : Bits := []
  binary : Bits := []
  temp : Bits := []
  markers : Bits := []
  payload : Bits := []
  count : Bits := []
  original : Bits := []
  fuel : Bits := []
  deriving DecidableEq

def store (d : Banks) : Slot → Bits
  | .reader => d.reader | .unary => d.unary | .width => d.width | .binary => d.binary | .temp => d.temp
  | .markers => d.markers | .payload => d.payload | .count => d.count | .original => d.original | .fuel => d.fuel


structure Local where
  checked : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.Local
  io : Symbol
  deriving DecidableEq, Fintype, Inhabited
inductive Move where | input | width | reader | count deriving DecidableEq, Fintype
inductive Label where
  | width | length (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.LengthCounter.Label) | widthDrain (l : Fin 1)
  | move (which : Move) (l : Fin 1) | copy (l : Fin 1)
  | parse (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.Label) | markerDrain (l : Fin 1) | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.move .input 0⟩
def getIO (v : Local) := v.io
def putIO (v : Local) (io : Symbol) : Local := {v with io := io}
def getNat (v : Local) := v.checked
def putNat (v : Local) (p : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.Local) : Local := {v with checked := p}

def lengthCode : Fin 4 → Slot := ![.binary, .temp, .markers, .unary]
def lengthFrame (d : Banks) (S : Fin 4 → Bits) : Slot → Bits :=
  store {d with binary := S 0, temp := S 1, markers := S 2, unary := S 3}
theorem lengthFrame_at (d : Banks) (S : Fin 4 → Bits) (k : Fin 4) :
    lengthFrame d S (lengthCode k) = S k := by fin_cases k <;> rfl
theorem lengthFrame_update (d : Banks) (S : Fin 4 → Bits) (k : Fin 4) (bits : Bits) :
    lengthFrame d (Function.update S k bits) = Function.update (lengthFrame d S) (lengthCode k) bits := by
  funext j
  fin_cases k <;> cases j <;> simp [lengthFrame, lengthCode, store]

def moveCode : Move → Fin 2 → Slot
  | .width => ![.binary, .width]
  | .input | .reader => ![.binary, .reader]
  | .count => ![.payload, .count]
def moveBanks (which : Move) (d : Banks) (S : Fin 2 → Bits) : Banks := match which with
  | .width => {d with binary := S 0, width := S 1}
  | .input | .reader => {d with binary := S 0, reader := S 1}
  | .count => {d with payload := S 0, count := S 1}
def moveFrame (which : Move) (d : Banks) (S : Fin 2 → Bits) := store (moveBanks which d S)
theorem moveFrame_at (which : Move) (d : Banks) (S : Fin 2 → Bits) (k : Fin 2) :
    moveFrame which d S (moveCode which k) = S k := by cases which <;> fin_cases k <;> rfl
theorem moveFrame_update (which : Move) (d : Banks) (S : Fin 2 → Bits) (k : Fin 2) (bits : Bits) :
    moveFrame which d (Function.update S k bits) = Function.update (moveFrame which d S) (moveCode which k) bits := by
  funext j
  cases which <;> fin_cases k <;> cases j <;> simp [moveFrame, moveBanks, moveCode, store]
def moveNext : Move → Label
  | .input => .width | .width => .copy 0 | .reader => .parse .unary | .count => .done

def copyCode : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ValidatorInput.Slot → Slot
  | .input => .reader | .reader => .binary | .original => .original | .fuel => .fuel
def copyFrame (d : Banks) (S : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ValidatorInput.Slot → Bits) :=
  store {d with reader := S .input, binary := S .reader, original := S .original, fuel := S .fuel}
theorem copyFrame_at (d : Banks) (S : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ValidatorInput.Slot → Bits) (k : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ValidatorInput.Slot) :
    copyFrame d S (copyCode k) = S k := by cases k <;> rfl
theorem copyFrame_update (d : Banks) (S : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ValidatorInput.Slot → Bits) (k : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ValidatorInput.Slot) (bits : Bits) :
    copyFrame d (Function.update S k bits) = Function.update (copyFrame d S) (copyCode k) bits := by
  funext j
  cases k <;> cases j <;> simp [copyFrame, copyCode, store]

def parseCode : Fin 3 → Slot := ![.reader, .markers, .payload]
def parseFrame (d : Banks) (S : Fin 3 → Bits) := store {d with reader := S 0, markers := S 1, payload := S 2}
theorem parseFrame_at (d : Banks) (S : Fin 3 → Bits) (k : Fin 3) :
    parseFrame d S (parseCode k) = S k := by fin_cases k <;> rfl
theorem parseFrame_update (d : Banks) (S : Fin 3 → Bits) (k : Fin 3) (bits : Bits) :
    parseFrame d (Function.update S k bits) = Function.update (parseFrame d S) (parseCode k) bits := by
  funext j
  fin_cases k <;> cases j <;> simp [parseFrame, parseCode, store]

def drainFrame (d : Banks) (S : Fin 1 → Bits) := store {d with markers := S 0}
theorem drainFrame_at (d : Banks) (S : Fin 1 → Bits) (k : Fin 1) :
    drainFrame d S .markers = S k := by fin_cases k; rfl
theorem drainFrame_update (d : Banks) (S : Fin 1 → Bits) (k : Fin 1) (bits : Bits) :
    drainFrame d (Function.update S k bits) = Function.update (drainFrame d S) .markers bits := by
  funext j
  fin_cases k
  cases j <;> simp [drainFrame, store]

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .width => .pop .reader putIO (.branch (fun v => v.io.isSome)
      (.branch (fun v => v.io.getD false)
        (.push .unary (fun _ => true) (.goto (fun _ => .width)))
        (.goto (fun _ => .length .count)))
      (.load (fun v => {v with checked := (false, none)}) .halt))
  | .length l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt lengthCode Label.length (.widthDrain 0) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.LengthCounter.program l)
  | .widthDrain l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => .markers) Label.widthDrain (.move .width 0)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .move which l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (moveCode which) (Label.move which) (moveNext which) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .copy l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt copyCode Label.copy (.move .reader 0) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ValidatorInput.program l)
  | .parse l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt parseCode Label.parse (.markerDrain 0) getNat putNat (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.program l)
  | .markerDrain l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => .markers) Label.markerDrain (.move .count 0)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .done => .halt

theorem width_step (d : Banks) (v : Local) (rest : Bits) (hd : d.reader = true :: rest) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some .width, v, store d⟩ =
      some ⟨some .width, putIO v (some true), store {d with reader := rest, unary := true :: d.unary}⟩ := by
  simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux, store, hd, putIO]
  funext j
  cases j <;> simp [store]

theorem width_stop (d : Banks) (v : Local) (rest : Bits) (hd : d.reader = false :: rest) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some .width, v, store d⟩ =
      some ⟨some (.length .count), putIO v (some false), store {d with reader := rest}⟩ := by
  simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux, store, hd, putIO]
  funext j
  cases j <;> simp [store]

theorem width_run (n : ℕ) (input : Bits) (d : Banks) (v : Local)
    (hd : d.reader = List.replicate n true ++ false :: input) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (n + 1) ⟨some .width, v, store d⟩ =
      some ⟨some (.length .count), putIO v (some false),
        store {d with reader := input, unary := List.replicate n true ++ d.unary}⟩ := by
  induction n generalizing d v with
  | zero => simpa using width_stop d v input hd
  | succ n ih =>
    let next := {d with reader := List.replicate n true ++ false :: input, unary := true :: d.unary}
    have hs := width_step d v (List.replicate n true ++ false :: input)
      (by simpa only [List.replicate_succ, List.cons_append] using hd)
    have hr := ih next (putIO v (some true)) rfl
    rw [show n + 1 + 1 = 1 + (n + 1) by omega, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add, hs, Option.bind_some]
    simpa only [next, putIO, List.replicate_succ, List.cons_append, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.marker_cons] using hr

theorem width_clock (n : ℕ) (input : Bits) (d : Banks) (v : Local)
    (hd : d.reader = List.replicate n true ++ false :: input) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program (n + 1) ⟨some .width, v, store d⟩ =
      n * (2 * (n + input.length + d.unary.length) + 7) + 2 * input.length + 4 := by
  induction n generalizing d v with
  | zero => simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, store, hd, putIO]; omega
  | succ n ih =>
    let next := {d with reader := List.replicate n true ++ false :: input, unary := true :: d.unary}
    have hs := width_step d v (List.replicate n true ++ false :: input)
      (by simpa only [List.replicate_succ, List.cons_append] using hd)
    rw [show n + 1 + 1 = 1 + (n + 1) by omega, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.clock_add program 1 (n + 1) _ _ hs, ih next _ rfl]
    simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, store, hd, next, putIO, List.replicate_succ]
    ring

theorem length_call (d : Banks) (v : Local) (hb : d.binary = []) (ht : d.temp = []) (hm : d.markers = []) :
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.length .count), v, store d⟩ =
        some ⟨some (.widthDrain 0), putIO v none,
          store {d with binary := d.unary.length.bits, temp := [], markers := List.replicate d.unary.length true, unary := []}⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.length .count), v, store d⟩ ≤
        100 * (d.unary.length + 1) * (1 + 2 * d.unary.length) ^ 2 := by
  obtain ⟨ticks, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.LengthCounter.complete 0 d.unary [] (getIO v)
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution lengthCode Label.length (.widthDrain 0) getIO putIO
    (lengthFrame d) (lengthFrame_at d) (lengthFrame_update d) (fun _ _ => rfl) (fun _ _ _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.LengthCounter.program program (fun _ => rfl) v ticks _ _ hr
  have hf : lengthFrame d (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Preparation.quad [] [] [] d.unary) = store d := by
    funext j
    cases j <;> simp [lengthFrame, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Preparation.quad, store, hb, ht, hm]
  have hp : putIO v (getIO v) = v := by cases v; rfl
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
    lengthFrame, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Preparation.quad_zero, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Preparation.quad_one, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Preparation.quad_two, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Preparation.quad_three,
    Nat.zero_add, List.append_nil, List.length_nil, Nat.add_zero, hp] at hR hC hc
  simp only [show Nat.bits 0 = [] from rfl] at hR hC
  rw [show store {d with binary := [], temp := [], markers := [], unary := d.unary} = store d from hf] at hR hC
  exact ⟨ticks, hR, hC.trans_le hc⟩

def moveResult (which : Move) (d : Banks) : Banks :=
  moveBanks which d (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] ((store d (moveCode which 0)).reverse ++ store d (moveCode which 1)))
theorem move_call (which : Move) (d : Banks) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ((store d (moveCode which 0)).length + 1)
      ⟨some (.move which 0), v, store d⟩ =
        some ⟨some (moveNext which), putIO v none, store (moveResult which d)⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ((store d (moveCode which 0)).length + 1)
      ⟨some (.move which 0), v, store d⟩ =
        (store d (moveCode which 0)).length *
          (2 * ((store d (moveCode which 0)).length + (store d (moveCode which 1)).length) + 5) + 3 := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run (store d (moveCode which 0)) (store d (moveCode which 1)) (getIO v)
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution (moveCode which) (Label.move which) (moveNext which) getIO putIO
    (moveFrame which d) (moveFrame_at which d) (moveFrame_update which d)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram program (fun _ => rfl)
    v ((store d (moveCode which 0)).length + 1) _ _ hr
  have hf : moveFrame which d (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair (store d (moveCode which 0)) (store d (moveCode which 1))) = store d := by
    cases which <;> rfl
  have hp : putIO v (getIO v) = v := by cases v; rfl
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, hf, hp] at hR hC
  exact ⟨hR, hC.trans (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock _ _ _)⟩

def drainLabel (afterParse : Bool) : Fin 1 → Label := if afterParse then Label.markerDrain else Label.widthDrain
def drainNext (afterParse : Bool) : Label := if afterParse then .move .count 0 else .move .width 0
theorem drain_call (afterParse : Bool) (d : Banks) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (d.markers.length + 1) ⟨some (drainLabel afterParse 0), v, store d⟩ =
      some ⟨some (drainNext afterParse), putIO v none, store {d with markers := []}⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program (d.markers.length + 1) ⟨some (drainLabel afterParse 0), v, store d⟩ =
      d.markers.length ^ 2 + 3 * d.markers.length + 3 := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run d.markers (getIO v)
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution (fun _ : Fin 1 => Slot.markers) (drainLabel afterParse) (drainNext afterParse)
    getIO putIO (drainFrame d) (drainFrame_at d) (drainFrame_update d)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram program
    (fun _ => by cases afterParse <;> rfl) v (d.markers.length + 1) _ _ hr
  have hf : drainFrame d (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack d.markers) = store d := rfl
  have hp : putIO v (getIO v) = v := by cases v; rfl
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, hf, hp] at hR hC
  exact ⟨hR, hC.trans (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock _ _)⟩

theorem copy_call (d : Banks) (v : Local) (hb : d.binary = []) (ho : d.original = []) (hf : d.fuel = []) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (d.reader.length + 1) ⟨some (.copy 0), v, store d⟩ =
      some ⟨some (.move .reader 0), putIO v none,
        store {d with reader := [], binary := d.reader.reverse, original := d.reader.reverse, fuel := List.replicate d.reader.length true}⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program (d.reader.length + 1) ⟨some (.copy 0), v, store d⟩ =
      d.reader.length * (4 * d.reader.length + 9) + 3 := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ValidatorInput.complete d.reader [] [] [] (getIO v)
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution copyCode Label.copy (.move .reader 0) getIO putIO
    (copyFrame d) (copyFrame_at d) (copyFrame_update d) (fun _ _ => rfl) (fun _ _ _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ValidatorInput.program program (fun _ => rfl) v (d.reader.length + 1) _ _ hr
  have hframe : copyFrame d (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ValidatorInput.store d.reader [] [] []) = store d := by
    funext j
    cases j <;> simp [copyFrame, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ValidatorInput.store, store, hb, ho, hf]
  have hp : putIO v (getIO v) = v := by cases v; rfl
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
    copyFrame, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ValidatorInput.store_input, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ValidatorInput.store_reader, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ValidatorInput.store_original,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ValidatorInput.store_fuel, List.append_nil, hp] at hR hC
  rw [show store {d with reader := d.reader, binary := [], original := [], fuel := []} = store d from hframe] at hR hC
  exact ⟨hR, hC.trans (by simpa using Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ValidatorInput.clock d.reader [] [] [] (getIO v))⟩

theorem parse_call (d : Banks) (v : Local) (hm : d.markers = []) (hp : d.payload = []) :
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.parse .unary), v, store d⟩ =
        some ⟨some (.markerDrain 0), putNat v (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult d.reader []).var,
          store {d with reader := (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult d.reader []).stk 0, markers := (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult d.reader []).stk 1, payload := (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult d.reader []).stk 2}⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.parse .unary), v, store d⟩ ≤ 50 * (1 + d.reader.length) ^ 2 := by
  obtain ⟨ticks, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.complete d.reader [] (getNat v)
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution parseCode Label.parse (.markerDrain 0) getNat putNat
    (parseFrame d) (parseFrame_at d) (parseFrame_update d) (fun _ _ => rfl) (fun _ _ _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.program program (fun _ => rfl) v ticks _ _ hr
  have hframe : parseFrame d (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple d.reader [] []) = store d := by
    funext j
    cases j <;> simp [parseFrame, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple, store, hm, hp]
  have hput : putNat v (getNat v) = v := by cases v; rfl
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
    show (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult d.reader []).l = none from rfl, hput,
    List.length_nil, Nat.add_zero] at hR hC hc
  rw [hframe] at hR hC
  exact ⟨ticks, hR, hC.trans_le hc⟩

def initial (n : ℕ) (input : Bits) : Banks := {binary := (decoderInput n input).reverse}
def prepared (n : ℕ) (input : Bits) : Banks :=
  let r := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []
  {reader := r.stk 0, width := n.bits.reverse, count := (r.stk 2).reverse,
    original := input.reverse, fuel := List.replicate input.length true}

theorem transfer_budget (a B : ℕ) (ha : a ≤ B) (hB : 1 ≤ B) : a * (2 * a + 5) + 3 ≤ 10 * B ^ 2 := by
  have ha2 := Nat.pow_le_pow_left ha 2
  have hB2 : B ≤ B ^ 2 := Nat.le_pow (by decide)
  nlinarith

theorem drain_budget (a B : ℕ) (ha : a ≤ B) (hB : 1 ≤ B) : a ^ 2 + 3 * a + 3 ≤ 10 * B ^ 2 := by
  have ha2 := Nat.pow_le_pow_left ha 2
  have hB2 : B ≤ B ^ 2 := Nat.le_pow (by decide)
  nlinarith

set_option maxHeartbeats 1000000 in
/-- The same uniform finite source program prepares real loop data from the
raw compiler's reversed input bank. Count-header failures are included. -/
theorem complete (n : ℕ) (input : Bits) (v : Local) :
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.move .input 0), v, store (initial n input)⟩ =
        some ⟨none, ⟨(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []).var, none⟩, store (prepared n input)⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.move .input 0), v, store (initial n input)⟩ ≤
        2000 * (1 + n + input.length) ^ 3 := by
  let B := 1 + n + input.length
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hB2 : B ≤ B ^ 2 := Nat.le_pow (by decide)
  have h23 : B ^ 2 ≤ B ^ 3 := Nat.pow_le_pow_right hB (by decide)
  have hn : n ≤ B := by dsimp [B]; omega
  have hi : input.length ≤ B := by dsimp [B]; omega
  have hbits := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le n
  let d0 := initial n input
  let d1 : Banks := {reader := decoderInput n input}
  let d2 : Banks := {reader := input, unary := List.replicate n true}
  let d3 : Banks := {reader := input, binary := n.bits, markers := List.replicate n true}
  let d4 : Banks := {reader := input, binary := n.bits}
  let d5 : Banks := {reader := input, width := n.bits.reverse}
  let d6 : Banks := {width := n.bits.reverse, binary := input.reverse, original := input.reverse, fuel := List.replicate input.length true}
  let d7 : Banks := {reader := input, width := n.bits.reverse, original := input.reverse, fuel := List.replicate input.length true}
  let r := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []
  let d8 : Banks := {d7 with reader := r.stk 0, markers := r.stk 1, payload := r.stk 2}
  let d9 : Banks := {d8 with markers := []}
  let v1 := putIO v none
  let v2 := putIO v (some false)
  let vp := putNat v1 r.var
  let vf := putIO vp none
  have hraw : (decoderInput n input).length = B := by simp [decoderInput, B]; omega
  have hb := move_call .input d0 v
  have e0 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.move .input 0), v, store d0⟩ ⟨some .width, v1, store d1⟩ (10 * B ^ 2) := by
    refine ⟨_, ?_, hb.2.le.trans ?_⟩
    · simpa [d0, initial, d1, v1, moveResult, moveBanks, moveCode, store, moveNext] using hb.1
    · change (decoderInput n input).reverse.length * (2 * ((decoderInput n input).reverse.length + 0) + 5) + 3 ≤ _
      rw [List.length_reverse, hraw, Nat.add_zero]
      exact transfer_budget B B (le_refl _) hB
  have hwidth : d1.reader = List.replicate n true ++ false :: input := by simp [d1, decoderInput]
  have e1 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .width, v1, store d1⟩ ⟨some (.length .count), v2, store d2⟩ (20 * B ^ 2) := by
    refine ⟨n + 1, ?_, ?_⟩
    · simpa [d1, d2, v1, v2, putIO] using width_run n input d1 v1 hwidth
    · rw [width_clock n input d1 v1 hwidth]
      dsimp [d1, B]
      nlinarith
  obtain ⟨tl, hL, hLC⟩ := length_call d2 v2 rfl rfl rfl
  have e2 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.length .count), v2, store d2⟩ ⟨some (.widthDrain 0), v1, store d3⟩ (400 * B ^ 3) := by
    refine ⟨tl, ?_, hLC.trans ?_⟩
    · simpa [d2, d3, v1, v2, putIO] using hL
    · simp only [d2, List.length_replicate]
      calc
        _ ≤ 100 * B * (2 * B) ^ 2 := by
          apply Nat.mul_le_mul
          · exact Nat.mul_le_mul_left _ (by dsimp [B]; omega)
          · exact Nat.pow_le_pow_left (by dsimp [B]; omega) 2
        _ = _ := by ring
  have hd := drain_call false d3 v1
  have e3 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.widthDrain 0), v1, store d3⟩ ⟨some (.move .width 0), v1, store d4⟩ (10 * B ^ 2) := by
    refine ⟨_, ?_, hd.2.le.trans ?_⟩
    · simpa [d3, d4, v1, putIO, drainLabel, drainNext] using hd.1
    · simpa only [d3, List.length_replicate] using drain_budget n B hn hB
  have hm := move_call .width d4 v1
  have e4 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.move .width 0), v1, store d4⟩ ⟨some (.copy 0), v1, store d5⟩ (10 * B ^ 2) := by
    refine ⟨_, ?_, hm.2.le.trans ?_⟩
    · simpa [d4, d5, v1, putIO, moveResult, moveBanks, moveCode, store, moveNext] using hm.1
    · simpa [d4, moveCode, store] using transfer_budget n.bits.length B (by omega) hB
  have hcopy := copy_call d5 v1 rfl rfl rfl
  have e5 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.copy 0), v1, store d5⟩ ⟨some (.move .reader 0), v1, store d6⟩ (20 * B ^ 2) := by
    refine ⟨_, ?_, hcopy.2.le.trans ?_⟩
    · simpa [d5, d6, v1, putIO] using hcopy.1
    · have hi2 := Nat.pow_le_pow_left hi 2
      dsimp [d5]
      nlinarith
  have hrestore := move_call .reader d6 v1
  have e6 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.move .reader 0), v1, store d6⟩ ⟨some (.parse .unary), v1, store d7⟩ (10 * B ^ 2) := by
    refine ⟨_, ?_, hrestore.2.le.trans ?_⟩
    · simpa [d6, d7, v1, putIO, moveResult, moveBanks, moveCode, store, moveNext] using hrestore.1
    · change input.reverse.length * (2 * (input.reverse.length + 0) + 5) + 3 ≤ _
      simpa only [List.length_reverse, Nat.add_zero] using transfer_budget input.length B hi hB
  obtain ⟨tp, hparse, hPC⟩ := parse_call d7 v1 rfl rfl
  have e7 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.parse .unary), v1, store d7⟩ ⟨some (.markerDrain 0), vp, store d8⟩ (50 * B ^ 2) := by
    refine ⟨tp, hparse, hPC.trans ?_⟩
    have h : 1 + input.length ≤ B := by dsimp [B]; omega
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
  have hsize := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.result_size input []
  have hs1 : (r.stk 1).length ≤ B := by
    change (r.stk 0).length + (r.stk 1).length + (r.stk 2).length ≤ input.length + 0 at hsize
    omega
  have hs2 : (r.stk 2).length ≤ B := by
    change (r.stk 0).length + (r.stk 1).length + (r.stk 2).length ≤ input.length + 0 at hsize
    omega
  have hclean := drain_call true d8 vp
  have e8 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.markerDrain 0), vp, store d8⟩ ⟨some (.move .count 0), vf, store d9⟩ (10 * B ^ 2) := by
    refine ⟨_, hclean.1, hclean.2.le.trans ?_⟩
    exact drain_budget _ B hs1 hB
  have hcount := move_call .count d9 vf
  have e9 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.move .count 0), vf, store d9⟩ ⟨some .done, vf, store (prepared n input)⟩ (10 * B ^ 2) := by
    refine ⟨_, ?_, hcount.2.le.trans ?_⟩
    · simpa [d9, d8, d7, prepared, r, vf, putIO, moveResult, moveBanks, moveCode, store, moveNext] using hcount.1
    · simpa [d9, d8, d7, moveCode, store] using transfer_budget (r.stk 2).length B hs2 hB
  have eH : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, vf, store (prepared n input)⟩ ⟨none, vf, store (prepared n input)⟩ 1 := ⟨1, rfl, le_rfl⟩
  obtain ⟨ticks, hr, hc⟩ := (((((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans e9).trans eH
  refine ⟨ticks, hr, hc.trans ?_⟩
  change _ ≤ 2000 * B ^ 3
  nlinarith

theorem prepared_success (n count : ℕ) (rest : Bits) :
    prepared n (natBits count ++ rest) =
      {reader := rest, width := n.bits.reverse, count := count.bits,
        original := (natBits count ++ rest).reverse, fuel := List.replicate (natBits count ++ rest).length true} := by
  simp [prepared, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.halted_valid]

/-- Every actual output reader fits in the fuel physically constructed above. -/
theorem prepared_reader_fuel (n : ℕ) (input : Bits) :
    (prepared n input).reader.length ≤ (prepared n input).fuel.length := by
  have h := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.result_size input []
  dsimp [prepared, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.size] at *
  simp only [List.length_replicate] at *
  omega

theorem init_eq (n : ℕ) (input : Bits) :
    (TM2.init Slot.binary (decoderInput n input).reverse : TM2.Cfg (fun _ : Slot => Bool) Label Local) =
      ⟨some (.move .input 0), default, store (initial n input)⟩ := by
  have hs : store (initial n input) = Function.update (fun _ => []) Slot.binary (decoderInput n input).reverse := by
    funext j
    cases j <;> rfl
  rw [hs]
  rfl

/-- Literal compiler initialization, not a caller-provided width/count/fuel
representation or a preprocessing-cost certificate. -/
theorem complete_init (n : ℕ) (input : Bits) :
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks (TM2.init Slot.binary (decoderInput n input).reverse) =
        some ⟨none, ⟨(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []).var, none⟩, store (prepared n input)⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init Slot.binary (decoderInput n input).reverse) ≤
        2000 * (1 + n + input.length) ^ 3 := by
  simpa only [init_eq] using complete n input default

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedGateFrontend
