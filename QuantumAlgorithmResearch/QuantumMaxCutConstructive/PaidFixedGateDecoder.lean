import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TinyTag

/-!
# Paid parsing for the fixed finite gate alphabet

The frozen parser accepts only canonical encodings. Its soundness means a
successful paid implementation can preserve the original word bits, avoiding
any uncharged reconstruction of a list of gates. The stack programs below
store all unbounded data as actual bits and use only finite local control.
-/

set_option autoImplicit false


open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open FixedGateExecution FiniteAlgorithmContract

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedGateDecoder

theorem decodeOpcode_sound (tag : ℕ) (g : OneQubitOpcode)
    (h : decodeOpcode tag = some g) : opcodeNumber g = tag := by
  rcases tag with _ | _ | _ | _ | _ | _ | _ | tag <;>
    cases g <;> simp_all [decodeOpcode, opcodeNumber]

/-- Every accepted raw record is exactly the canonical record of its gate. -/
theorem decodeRawGate_sound (n : ℕ) (record : RawGate) (g : LocalGate n)
    (h : decodeRawGate n record = some g) : rawGate g = record := by
  rcases record with ⟨tag, first, second⟩
  by_cases hf : first < n
  · cases hd : decodeOpcode tag with
    | none =>
      by_cases ht : tag = 7
      · subst tag
        by_cases hs : second < n
        · by_cases hn : first ≠ second
          · simp only [decodeRawGate, dif_pos hf, decodeOpcode, if_true,
              dif_pos hs, dif_pos hn] at h
            cases h
            rfl
          · simp [decodeRawGate, hf, decodeOpcode, hs, hn] at h
        · simp [decodeRawGate, hf, decodeOpcode, hs] at h
      · simp [decodeRawGate, hf, hd, ht] at h
    | some op =>
      by_cases hz : second = 0
      · simp only [decodeRawGate, hf, dif_pos, hd, hz, if_true] at h
        cases h
        simp [rawGate, decodeOpcode_sound tag op hd, hz]
      · simp [decodeRawGate, hf, hd, hz] at h
  · simp [decodeRawGate, hf] at h

theorem decodeRawWord_sound (n : ℕ) (records : List RawGate)
    (word : List (LocalGate n)) (h : decodeRawWord n records = some word) :
    word.map rawGate = records := by
  induction records generalizing word with
  | nil =>
    simp only [decodeRawWord, Option.some.injEq] at h
    subst word
    rfl
  | cons record records ih =>
    cases hg : decodeRawGate n record with
    | none => simp [decodeRawWord, hg] at h
    | some gate =>
      cases hr : decodeRawWord n records with
      | none => simp [decodeRawWord, hg, hr] at h
      | some rest =>
        simp only [decodeRawWord, hg, hr, Option.bind_eq_bind, Option.bind_some,
          pure, Option.some.injEq] at h
        subst word
        simp only [List.map_cons, decodeRawGate_sound n record gate hg, ih rest hr]

/-- Full-input soundness, including the absence of any trailing data. -/
theorem decodeWord_sound (n : ℕ) (input : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (word : List (LocalGate n))
    (h : FiniteAlgorithmContract.decodeWord n input = some word) :
    input = FiniteAlgorithmContract.wordBits word := by
  cases hp : rawWordCodec.parse input with
  | none => simp [FiniteAlgorithmContract.decodeWord, hp] at h
  | some pair =>
    rcases pair with ⟨records, tail⟩
    by_cases ht : tail = []
    · subst tail
      have hd : decodeRawWord n records = some word := by
        simpa [FiniteAlgorithmContract.decodeWord, hp] using h
      have hs := rawWordCodec.sound input records [] hp
      rw [← decodeRawWord_sound n records word hd] at hs
      simpa only [List.append_nil, FiniteAlgorithmContract.wordBits] using hs
    · simp [FiniteAlgorithmContract.decodeWord, hp, ht] at h

theorem decodeWord_eq_some_iff (n : ℕ) (input : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits)
    (word : List (LocalGate n)) :
    FiniteAlgorithmContract.decodeWord n input = some word ↔
      input = FiniteAlgorithmContract.wordBits word := by
  constructor
  · exact decodeWord_sound n input word
  · rintro rfl
    exact decodeWord_wordBits word

/-- The canonical accepted output is literally the preserved input word. -/
theorem decoderOutput_eq_preserved (n : ℕ) (input : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    decoderOutput n input =
      if (FiniteAlgorithmContract.decodeWord n input).isSome then true :: input else [false] := by
  cases hd : FiniteAlgorithmContract.decodeWord n input with
  | none => simp [decoderOutput, hd]
  | some word =>
    simp only [decoderOutput, hd, Option.isSome_some, if_true]
    exact congrArg (true :: ·) (decodeWord_sound n input word hd).symm

theorem decoderOutput_length (n : ℕ) (input : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    (decoderOutput n input).length ≤ input.length + 1 := by
  rw [decoderOutput_eq_preserved]
  split <;> simp

theorem rawGateCodec_length (record : RawGate) :
    3 ≤ (rawGateCodec.encode record).length := by
  change 3 ≤ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits record.1 ++
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits record.2.1 ++ Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits record.2.2)).length
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits, List.length_append, List.length_replicate,
    List.length_singleton]
  omega

theorem rawRecords_length (records : List RawGate) :
    3 * records.length ≤ (records.flatMap rawGateCodec.encode).length := by
  induction records with
  | nil => simp
  | cons record records ih =>
    have hr := rawGateCodec_length record
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    omega

/-- Actual input characters suffice as the record-loop fuel, even though
the declared binary list count can have an arbitrarily large numeric value. -/
theorem accepted_word_length (n : ℕ) (input : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (word : List (LocalGate n))
    (h : FiniteAlgorithmContract.decodeWord n input = some word) :
    3 * word.length + 1 ≤ input.length := by
  rw [decodeWord_sound n input word h]
  have hr := rawRecords_length (word.map rawGate)
  simp only [List.length_map] at hr
  change 3 * word.length + 1 ≤
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits (word.map rawGate).length ++
      (word.map rawGate).flatMap rawGateCodec.encode).length
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits, List.length_append, List.length_replicate,
    List.length_singleton, List.length_map]
  omega

/-! ## A real finite-control width and list-header frontend

The width remains unary data on a stack. The list count is read by the Frozen
checked binary parser; no loop expands its numerical value. The theorem below
covers every word payload, including malformed or noncanonical count fields.
It does not yet validate the gate records following that count.
-/

namespace Header
open Turing

inductive Slot where
  | reader | width | markers | count
  deriving DecidableEq, Fintype

abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.Local

inductive Label where
  | width | read (label : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.Label) | done
  deriving DecidableEq, Fintype

instance : Inhabited Label := ⟨.width⟩

def store (reader width markers count : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) : Slot → Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits
  | .reader => reader
  | .width => width
  | .markers => markers
  | .count => count

def readCode : Fin 3 → Slot
  | 0 => .reader
  | 1 => .markers
  | _ => .count

def readFrame (width : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (S : Fin 3 → Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) : Slot → Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits :=
  store (S 0) width (S 1) (S 2)

theorem readFrame_at (width : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (S : Fin 3 → Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (k : Fin 3) :
    readFrame width S (readCode k) = S k := by
  fin_cases k <;> rfl

theorem readFrame_update (width : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (S : Fin 3 → Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits)
    (k : Fin 3) (bits : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    readFrame width (Function.update S k bits) =
      Function.update (readFrame width S) (readCode k) bits := by
  funext j
  fin_cases k <;> cases j <;> simp [readFrame, readCode, store]

/-- Only a popped bit and the checked parser's finite flags are local state. -/
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .width =>
    .pop .reader (fun _ bit => (false, bit))
      (.branch (fun v => v.2.isSome)
        (.branch (fun v => v.2.getD false)
          (.push .width (fun _ => true) (.goto (fun _ => .width)))
          (.goto (fun _ => .read .unary)))
        (.goto (fun _ => .done)))
  | .read label =>
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt readCode Label.read .done id (fun _ v => v) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.program label)
  | .done => .halt

theorem width_step (input width markers count : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1
      ⟨some .width, v, store (true :: input) width markers count⟩ =
      some ⟨some .width, (false, some true), store input (true :: width) markers count⟩ := by
  simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux, store]
  funext j
  cases j <;> simp [store]

theorem width_stop (input width markers count : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1
      ⟨some .width, v, store (false :: input) width markers count⟩ =
      some ⟨some (.read .unary), (false, some false), store input width markers count⟩ := by
  simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux, store]
  funext j
  cases j <;> simp [store]

theorem width_run (n : ℕ) (input width markers count : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (n + 1)
      ⟨some .width, v, store (List.replicate n true ++ false :: input) width markers count⟩ =
      some ⟨some (.read .unary), (false, some false),
        store input (List.replicate n true ++ width) markers count⟩ := by
  induction n generalizing width v with
  | zero => simpa using width_stop input width markers count v
  | succ n ih =>
    rw [show n + 1 + 1 = 1 + (n + 1) by omega, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add]
    simp only [List.replicate_succ, List.cons_append, width_step, Option.bind_some]
    simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.marker_cons] using ih (true :: width) (false, some true)

theorem width_clock (n : ℕ) (input width markers count : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program (n + 1)
      ⟨some .width, v, store (List.replicate n true ++ false :: input) width markers count⟩ =
      n * (2 * (n + input.length + width.length) + 7) + 2 * input.length + 4 := by
  induction n generalizing width v with
  | zero => simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, store]; omega
  | succ n ih =>
    have hs := width_step (List.replicate n true ++ false :: input) width markers count v
    rw [show n + 1 + 1 = 1 + (n + 1) by omega]
    simp only [List.replicate_succ, List.cons_append]
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.clock_add program 1 (n + 1) _ _ hs, ih]
    simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, store]
    ring

/-- All-input binary count parsing, with the exact return flag and suffix. -/
theorem read_all (input width : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (v : Local) :
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.read .unary), v, store input width [] []⟩ =
        some ⟨some .done, (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []).var,
          readFrame width (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []).stk⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        ⟨some (.read .unary), v, store input width [] []⟩ ≤
        50 * (1 + input.length) ^ 2 := by
  obtain ⟨ticks, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.complete input [] v
  obtain ⟨hN, hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution readCode Label.read .done id (fun _ v => v)
    (readFrame width) (readFrame_at width) (readFrame_update width)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.program program (fun _ => rfl)
    v ticks _ _ hr
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult, Option.map_none, Option.getD_none,
      readFrame, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple_zero, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple_one, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple_two, id_eq] using hN
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some,
      readFrame, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple_zero, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple_one, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple_two, id_eq,
      List.length_nil, Nat.add_zero] using hNC.trans_le hc

/-- Actual width/header execution, including rejection of every malformed
header. The count's numeric value never occurs in the polynomial budget. -/
theorem complete (n : ℕ) (input : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (v : Local) :
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some .width, v, store (decoderInput n input) [] [] []⟩ =
        some ⟨none, (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []).var,
          readFrame (List.replicate n true) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []).stk⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        ⟨some .width, v, store (decoderInput n input) [] [] []⟩ ≤
        100 * (n + input.length + 1) ^ 2 := by
  have hwidth := width_run n input [] [] [] v
  have hcwidth := width_clock n input [] [] [] v
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at hwidth hcwidth
  obtain ⟨readTicks, hr, hrc⟩ := read_all input (List.replicate n true) (false, some false)
  let last : TM2.Cfg (fun _ : Slot => Bool) Label Local :=
    ⟨some .done, (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []).var,
      readFrame (List.replicate n true) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []).stk⟩
  have hh : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 last =
      some ⟨none, last.var, last.stk⟩ := rfl
  have hhc : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1 last = 1 := rfl
  have ew : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ _ := ⟨n + 1, hwidth, hcwidth.le⟩
  have er : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ _ := ⟨readTicks, hr, hrc⟩
  have eh : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ 1 := ⟨1, hh, hhc.le⟩
  obtain ⟨ticks, hrun, hclock⟩ := (ew.trans er).trans eh
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [decoderInput, List.append_assoc, List.singleton_append, last] using hrun
  · have hb : 1 + input.length ≤ n + input.length + 1 := by omega
    have hs := Nat.pow_le_pow_left hb 2
    have hn : n ≤ n + input.length + 1 := by omega
    have hl : input.length ≤ n + input.length + 1 := by omega
    have hN : 1 ≤ n + input.length + 1 := by omega
    have hn2 := Nat.mul_le_mul hn hn
    have hnl := Nat.mul_le_mul hn hl
    have hbound : n * (2 * (n + input.length) + 7) + 2 * input.length + 4 +
        50 * (1 + input.length) ^ 2 + 1 ≤ 100 * (n + input.length + 1) ^ 2 := by
      nlinarith
    simpa only [decoderInput, List.append_assoc, List.singleton_append] using hclock.trans hbound

/-- The executed frontend's flag, rather than a separately computed answer. -/
theorem complete_flag (n : ℕ) (input : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (v : Local) :
    ∃ ticks last,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some .width, v, store (decoderInput n input) [] [] []⟩ = some last ∧
      last.l = none ∧ (last.var.1 = true ↔ readNat input ≠ none) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        ⟨some .width, v, store (decoderInput n input) [] [] []⟩ ≤
        100 * (n + input.length + 1) ^ 2 := by
  obtain ⟨ticks, hr, hc⟩ := complete n input v
  exact ⟨ticks, _, hr, rfl, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.success_flag input [], hc⟩

end Header

/-! ## A tag checker whose rejection flag cannot collide with CNOT

The Frozen emitter's small-tag reader uses seven as an overflow sentinel.
Seven is a valid CNOT here, so this source program retains an independent
success bit. At most four payload pops are performed, regardless of value.
-/

namespace GateTag
open Turing

abbrev Local := Bool × Fin 8 × Symbol

inductive Label where
  | start | read (k : Fin 4)
  deriving DecidableEq, Fintype

instance : Inhabited Label := ⟨.start⟩

def program : Label → TM2.Stmt (fun _ : Fin 1 => Bool) Label Local
  | .start => .load (fun v => (false, 0, v.2.2)) (.goto (fun _ => .read 0))
  | .read k =>
    .pop 0 (fun v bit => (v.1, v.2.1, bit))
      (if h : k.val < 3 then
        .branch (fun v => v.2.2.isSome)
          (.load (fun v => (false, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TinyTag.next v.2.1 (v.2.2.getD false), v.2.2))
            (.goto (fun _ => .read ⟨k.val + 1, by omega⟩)))
          (.load (fun v => (true, v.2)) .halt)
      else .load (fun v => (v.2.2.isNone, v.2)) .halt)

def ticks : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits → ℕ
  | [] => 2
  | [_] => 3
  | [_, _] => 4
  | _ => 5

def result (bits : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) : TM2.Cfg (fun _ : Fin 1 => Bool) Label Local :=
  ⟨none, (decide (bits.length ≤ 3), (bits.take 3).foldl Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TinyTag.next 0, bits[3]?),
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack (bits.drop 4)⟩

/-- Full-input execution and charged scans. Success here means only payload
length at most three: a noncanonical payload such as `[false]` also succeeds.
The complete decoder must run `CheckedNat` first to establish canonicality.
An arbitrarily long payload is rejected after the fourth actual pop, rather
than assigned the CNOT label. -/
theorem complete (bits : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (ticks bits)
      ⟨some .start, v, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack bits⟩ = some (result bits) ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program (ticks bits)
      ⟨some .start, v, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack bits⟩ ≤ 60 * (1 + bits.length) ^ 2 := by
  rcases bits with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  all_goals repeat' first | cases a | cases b | cases c | cases d
  all_goals
    constructor <;>
      simp [ticks, result, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,
        TM2.step, TM2.stepAux, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TinyTag.next,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack_update, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack]
  all_goals nlinarith

theorem result_success_iff (bits : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    (result bits).var.1 = true ↔ bits.length ≤ 3 := by
  simp [result]

/-- The range interpretation applies to the canonical payload supplied by
`CheckedNat`; it is not a canonicality test on arbitrary raw payloads. -/
theorem canonical_success_iff (n : ℕ) :
    (result n.bits.reverse).var.1 = true ↔ n < 8 := by
  rw [result_success_iff, List.length_reverse, Nat.size_eq_bits_len, Nat.size_le]

theorem result_canonical (n : Fin 8) :
    result n.val.bits.reverse =
      ⟨none, (true, n, none), Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack []⟩ := by
  fin_cases n <;>
    norm_num [result, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TinyTag.next, show (2 : ℕ).bits = [false, true] by rfl,
      show (3 : ℕ).bits = [true, true] by rfl,
      show (4 : ℕ).bits = [false, false, true] by rfl,
      show (5 : ℕ).bits = [true, false, true] by rfl,
      show (6 : ℕ).bits = [false, true, true] by rfl,
      show (7 : ℕ).bits = [true, true, true] by rfl]

/-- Canonical tags zero through seven are accepted with their exact value. -/
theorem canonical_execution (n : Fin 8) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (ticks n.val.bits.reverse)
      ⟨some .start, v, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack n.val.bits.reverse⟩ =
      some ⟨none, (true, n, none), Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack []⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program (ticks n.val.bits.reverse)
      ⟨some .start, v, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack n.val.bits.reverse⟩ ≤
      60 * (1 + n.val.bits.length) ^ 2 := by
  simpa only [result_canonical, List.length_reverse] using complete n.val.bits.reverse v

/-- In particular, overflow is a false flag even when the low tag is seven. -/
theorem reject_out_of_range (n : ℕ) (hn : 8 ≤ n) (v : Local) :
    ∃ last,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (ticks n.bits.reverse)
        ⟨some .start, v, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack n.bits.reverse⟩ = some last ∧
      last.l = none ∧ last.var.1 = false ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program (ticks n.bits.reverse)
        ⟨some .start, v, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack n.bits.reverse⟩ ≤
        60 * (1 + n.bits.length) ^ 2 := by
  obtain ⟨hr, hc⟩ := complete n.bits.reverse v
  refine ⟨result n.bits.reverse, hr, rfl, ?_, ?_⟩
  · have hne : (result n.bits.reverse).var.1 ≠ true := by
      intro h
      have hh := (canonical_success_iff n).mp h
      omega
    exact Bool.eq_false_iff.mpr hne
  · simpa only [List.length_reverse] using hc

end GateTag

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedGateDecoder
