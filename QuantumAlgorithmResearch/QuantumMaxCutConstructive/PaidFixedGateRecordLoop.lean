import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedGateRecordParser
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.GuardedCounter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! # An actual character-fuelled counted gate-record loop

All unbounded data lives on Bool stacks. The loop calls the existing paid
record parser and GuardedCounter programs, branches on their actual finite
flags, and clears its count/fuel banks on every exit. Header/width/fuel
construction and final output/TM0 assembly remain separate obligations.
-/

set_option autoImplicit false
open Turing

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedGateRecordLoop
open FixedGateExecution FiniteAlgorithmContract

abbrev Slot := PaidFixedGateRecordParser.Slot ⊕ Fin 3
structure Local where
  parsed : PaidFixedGateRecordParser.Local
  guarded : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.GuardedCounter.Local
  ok : Bool
  io : Symbol
  deriving DecidableEq, Fintype
inductive Label where
  | guard (label : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.GuardedCounter.Label) | afterGuard
  | record (label : PaidFixedGateRecordParser.Label) | afterRecord
  | finish (ok : Bool) | clear (fuel : Bool) (label : Fin 1) | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.guard (.counter .borrow)⟩

def ready (width reader counter fuel : Bits) : Slot → Bits :=
  Sum.elim (PaidFixedGateRecordParser.ready width reader) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple counter [] fuel)
def getRecord (v : Local) := v.parsed
def putRecord (v : Local) (p : PaidFixedGateRecordParser.Local) : Local := {v with parsed := p}
def getGuard (v : Local) := v.guarded
def putGuard (v : Local) (g : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.GuardedCounter.Local) : Local := {v with guarded := g}
def getIO (v : Local) := v.io
def putIO (v : Local) (io : Symbol) : Local := {v with io := io}
def clearKey (fuel : Bool) : Slot := .inr (if fuel then 2 else 0)
def clearNext (fuel : Bool) : Label := if fuel then .done else .clear true 0

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .guard label => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Sum.inr Label.guard .afterGuard getGuard putGuard (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.GuardedCounter.program label)
  | .afterGuard => .branch (fun v => decide (v.guarded.1 = .zero))
      (.peek (.inl .reader) putIO (.goto (fun v => .finish v.io.isNone)))
      (.branch (fun v => decide (v.guarded.1 = .next))
        (.goto (fun _ => .record (.tag (.read .unary)))) (.goto (fun _ => .finish false)))
  | .record label => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Sum.inl Label.record .afterRecord getRecord putRecord (PaidFixedGateRecordParser.program label)
  | .afterRecord => .branch (fun v => v.parsed.ok)
      (.goto (fun _ => .guard (.counter .borrow))) (.goto (fun _ => .finish false))
  | .finish ok => .load (fun v => {v with ok := ok}) (.goto (fun _ => .clear false 0))
  | .clear fuel label => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => clearKey fuel)
      (Label.clear fuel) (clearNext fuel) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram label)
  | .done => .halt

/-- Finite-fuel semantic observation; the source loop, not count's numeric
value, determines how often a record parser can be called. -/
def scan (n : ℕ) : ℕ → ℕ → Bits → Bool
  | 0, count, input => if count = 0 then decide (input = []) else false
  | fuel + 1, count, input => if count = 0 then decide (input = []) else
      match PaidFixedGateRecordParser.validatedSuffix n input with
      | none => false
      | some rest => scan n fuel (count - 1) rest

theorem guard_zero_call (width input counter fuel : Bits) (v : Local)
    (hz : binaryValue counter = 0) :
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.guard (.counter .borrow)), v, ready width input counter fuel⟩ =
        some ⟨some .afterGuard, putGuard v (.zero, (false, none), v.guarded.2.2),
          ready width input (List.replicate counter.length true) fuel⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.guard (.counter .borrow)), v, ready width input counter fuel⟩ ≤
        20 * (1 + counter.length + fuel.length) ^ 2 := by
  obtain ⟨ticks, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.GuardedCounter.zero counter fuel (getGuard v) hz
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution Sum.inr Label.guard .afterGuard getGuard putGuard
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.rightFrame (PaidFixedGateRecordParser.ready width input)) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.rightFrame_at _) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.rightFrame_update _)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.GuardedCounter.program program (fun _ => rfl) v ticks _ _ hr
  have hp : putGuard v (getGuard v) = v := by cases v; rfl
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, hp] at hR hC
  exact ⟨ticks, hR, hC.trans_le hc⟩

theorem guard_positive_call (width input counter fuel : Bits) (v : Local)
    (hp : 0 < binaryValue counter) :
    ∃ ticks output, output.length = counter.length ∧ binaryValue output + 1 = binaryValue counter ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.guard (.counter .borrow)), v, ready width input counter fuel⟩ =
        some ⟨some .afterGuard,
          putGuard v (if fuel = [] then .exhausted else .next, (true, none), fuel.head?),
          ready width input output fuel.tail⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.guard (.counter .borrow)), v, ready width input counter fuel⟩ ≤
        20 * (1 + counter.length + fuel.length) ^ 2 := by
  obtain ⟨ticks, output, hlen, hvalue, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.GuardedCounter.positive counter fuel (getGuard v) hp
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution Sum.inr Label.guard .afterGuard getGuard putGuard
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.rightFrame (PaidFixedGateRecordParser.ready width input)) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.rightFrame_at _) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.rightFrame_update _)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.GuardedCounter.program program (fun _ => rfl) v ticks _ _ hr
  have hput : putGuard v (getGuard v) = v := by cases v; rfl
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, hput] at hR hC
  exact ⟨ticks, output, hlen, hvalue, hR, hC.trans_le hc⟩

theorem record_call (width input counter fuel : Bits) (v : Local) :
    ∃ ticks last,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.record (.tag (.read .unary))), v, ready width input counter fuel⟩ =
        some ⟨some .afterRecord, putRecord v last, ready width (PaidFixedGateRecordParser.outcome width input).2 counter fuel⟩ ∧
      last.ok = (PaidFixedGateRecordParser.outcome width input).1 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.record (.tag (.read .unary))), v, ready width input counter fuel⟩ ≤
        2000 * (1 + width.length + input.length) ^ 2 := by
  obtain ⟨ticks, last, hr, hok, hc⟩ := PaidFixedGateRecordParser.outcome_execution width input (getRecord v)
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution Sum.inl Label.record .afterRecord getRecord putRecord
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.leftFrame (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple counter [] fuel)) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.leftFrame_at _) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.leftFrame_update _)
    (fun _ _ => rfl) (fun _ _ _ => rfl) PaidFixedGateRecordParser.program program (fun _ => rfl) v ticks _ _ hr
  have hp : putRecord v (getRecord v) = v := by cases v; rfl
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, hp] at hR hC
  exact ⟨ticks, last, hR, hok, hC.trans_le hc⟩

def clearFrame (fuel : Bool) (saved : Slot → Bits) (S : Fin 1 → Bits) : Slot → Bits :=
  Function.update saved (clearKey fuel) (S 0)
theorem clearFrame_at (fuel : Bool) (saved : Slot → Bits) (S : Fin 1 → Bits) (k : Fin 1) :
    clearFrame fuel saved S (clearKey fuel) = S k := by fin_cases k; simp [clearFrame]
theorem clearFrame_update (fuel : Bool) (saved : Slot → Bits) (S : Fin 1 → Bits) (k : Fin 1) (bits : Bits) :
    clearFrame fuel saved (Function.update S k bits) = Function.update (clearFrame fuel saved S) (clearKey fuel) bits := by
  fin_cases k
  simp [clearFrame]

theorem clear_call (fuel : Bool) (S : Slot → Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ((S (clearKey fuel)).length + 1) ⟨some (.clear fuel 0), v, S⟩ =
      some ⟨some (clearNext fuel), putIO v none, Function.update S (clearKey fuel) []⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ((S (clearKey fuel)).length + 1) ⟨some (.clear fuel 0), v, S⟩ =
      (S (clearKey fuel)).length ^ 2 + 3 * (S (clearKey fuel)).length + 3 := by
  have hD := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run (S (clearKey fuel)) (getIO v)
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution (fun _ : Fin 1 => clearKey fuel) (Label.clear fuel) (clearNext fuel)
    getIO putIO (clearFrame fuel S) (clearFrame_at fuel S) (clearFrame_update fuel S)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram program (fun _ => rfl)
    v ((S (clearKey fuel)).length + 1) _ _ hD
  have hf : clearFrame fuel S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack (S (clearKey fuel))) = S := by
    simp [clearFrame, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack]
  have hp : putIO v (getIO v) = v := by cases v; rfl
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, hf, hp] at hR hC
  exact ⟨hR, hC.trans (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock (S (clearKey fuel)) (getIO v))⟩

theorem ready_clear (width input counter fuel : Bits) (which : Bool) :
    Function.update (ready width input counter fuel) (clearKey which) [] =
      ready width input (if which then counter else []) (if which then [] else fuel) := by
  funext j
  cases j with
  | inl j => cases which <;> simp [ready, clearKey]
  | inr j => fin_cases j <;> cases which <;> simp [ready, clearKey, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple]

theorem finish_call (ok : Bool) (width input counter fuel : Bits) (v : Local) :
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.finish ok), v, ready width input counter fuel⟩ =
        some ⟨none, putIO {v with ok := ok} none, ready width input [] []⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.finish ok), v, ready width input counter fuel⟩ ≤
        counter.length ^ 2 + fuel.length ^ 2 + 3 * counter.length + 3 * fuel.length + 8 := by
  have hs : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.finish ok), v, ready width input counter fuel⟩
      ⟨some (.clear false 0), {v with ok := ok}, ready width input counter fuel⟩ 1 := ⟨1, rfl, le_rfl⟩
  obtain ⟨hC, hCC⟩ := clear_call false (ready width input counter fuel) {v with ok := ok}
  simp only [ready_clear, Bool.false_eq_true, if_false, clearNext] at hC
  have eC : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ _ := ⟨counter.length + 1, hC, hCC.le⟩
  obtain ⟨hF, hFC⟩ := clear_call true (ready width input [] fuel) (putIO {v with ok := ok} none)
  simp only [ready_clear, if_true, clearNext] at hF
  have eF : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ _ := ⟨fuel.length + 1, hF, hFC.le⟩
  have eH : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, putIO {v with ok := ok} none, ready width input [] []⟩
      ⟨none, putIO {v with ok := ok} none, ready width input [] []⟩ 1 := ⟨1, rfl, le_rfl⟩
  obtain ⟨ticks, hr, hc⟩ := ((hs.trans eC).trans eF).trans eH
  refine ⟨ticks, hr, hc.trans ?_⟩
  change 1 + (counter.length ^ 2 + 3 * counter.length + 3) +
    (fuel.length ^ 2 + 3 * fuel.length + 3) + 1 ≤ _
  omega

def validate (n : ℕ) : ℕ → Bits → Bool
  | 0, input => decide (input = [])
  | count + 1, input => match PaidFixedGateRecordParser.validatedSuffix n input with
      | none => false
      | some rest => validate n count rest

/-- Input-character fuel suffices for every semantically accepted list. -/
theorem scan_eq_validate (n fuel count : ℕ) (input : Bits) (hf : input.length ≤ fuel) :
    scan n fuel count input = validate n count input := by
  induction fuel generalizing count input with
  | zero =>
    have he : input = [] := by cases input with | nil => rfl | cons b bs => simp at hf
    subst input
    cases count <;> rfl
  | succ fuel ih =>
    cases count with
    | zero => rfl
    | succ count =>
      simp only [scan, Nat.succ_ne_zero, if_false, validate]
      cases hp : PaidFixedGateRecordParser.validatedSuffix n input with
      | none => rfl
      | some rest =>
        have hprogress := PaidFixedGateRecordParser.accepted_suffix_progress n input rest hp
        simpa only [Nat.add_sub_cancel] using ih count rest (by omega)

def decodedRecords (n count : ℕ) (input : Bits) : Option (List (LocalGate n)) := do
  let (records, rest) ← readMany rawGateCodec count input
  if rest = [] then decodeRawWord n records else none

theorem validate_eq_decodedRecords (n count : ℕ) (input : Bits) :
    validate n count input = (decodedRecords n count input).isSome := by
  induction count generalizing input with
  | zero =>
    by_cases h : input = [] <;> simp [validate, decodedRecords, readMany, h, decodeRawWord]
  | succ count ih =>
    cases hp : rawGateCodec.parse input with
    | none => simp [validate, PaidFixedGateRecordParser.validatedSuffix, hp, decodedRecords, readMany]
    | some pair =>
      rcases pair with ⟨record, rest⟩
      cases hg : decodeRawGate n record with
      | none =>
        cases hr : readMany rawGateCodec count rest with
        | none => simp [validate, PaidFixedGateRecordParser.validatedSuffix, hp, hg, decodedRecords, readMany, hr]
        | some pair =>
          rcases pair with ⟨records, tail⟩
          by_cases ht : tail = [] <;>
            simp [validate, PaidFixedGateRecordParser.validatedSuffix, hp, hg, decodedRecords, readMany, hr, ht, decodeRawWord]
      | some gate =>
        have hv : PaidFixedGateRecordParser.validatedSuffix n input = some rest := by
          simp [PaidFixedGateRecordParser.validatedSuffix, hp, hg]
        simp only [validate, hv]
        rw [ih]
        cases hr : readMany rawGateCodec count rest with
        | none => simp [decodedRecords, readMany, hp, hr]
        | some pair =>
          rcases pair with ⟨records, tail⟩
          by_cases ht : tail = []
          · cases hd : decodeRawWord n records <;> simp [decodedRecords, readMany, hp, hr, ht, decodeRawWord, hg, hd]
          · simp [decodedRecords, readMany, hp, hr, ht]

theorem two_square_le (a b H : ℕ) (ha : a ≤ H) (hb : b ≤ H) :
    (1 + a + b) ^ 2 ≤ 4 * (1 + H) ^ 2 := by
  have h := Nat.pow_le_pow_left (show 1 + a + b ≤ 2 * (1 + H) by omega) 2
  nlinarith

theorem finish_bound (ok : Bool) (width input counter fuel : Bits) (v : Local) (H : ℕ)
    (hc : counter.length ≤ H) (hf : fuel.length ≤ H) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.finish ok), v, ready width input counter fuel⟩
      ⟨none, putIO {v with ok := ok} none, ready width input [] []⟩ (100 * (1 + H) ^ 2) := by
  obtain ⟨ticks, hr, hclock⟩ := finish_call ok width input counter fuel v
  refine ⟨ticks, hr, hclock.trans ?_⟩
  have hc2 := Nat.pow_le_pow_left hc 2
  have hf2 := Nat.pow_le_pow_left hf 2
  nlinarith

theorem after_zero (width input counter fuel : Bits) (v : Local)
    (hz : v.guarded.1 = .zero) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .afterGuard, v, ready width input counter fuel⟩
      ⟨some (.finish (decide (input = []))), putIO v input.head?, ready width input counter fuel⟩
      (2 * input.length + 3) := by
  refine ⟨1, ?_, ?_⟩
  · cases input <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux, hz, ready, PaidFixedGateRecordParser.ready, putIO]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, program, hz, ready, PaidFixedGateRecordParser.ready]; omega

theorem after_positive (width input counter fuel : Bits) (v : Local)
    (hp : v.guarded.1 = .next) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .afterGuard, v, ready width input counter fuel⟩
      ⟨some (.record (.tag (.read .unary))), v, ready width input counter fuel⟩ 1 := by
  refine ⟨1, ?_, ?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux, hp]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, program, hp]

theorem after_exhausted (width input counter fuel : Bits) (v : Local)
    (hp : v.guarded.1 = .exhausted) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .afterGuard, v, ready width input counter fuel⟩
      ⟨some (.finish false), v, ready width input counter fuel⟩ 1 := by
  refine ⟨1, ?_, ?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux, hp]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, program, hp]

theorem after_record (width input counter fuel : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .afterRecord, v, ready width input counter fuel⟩
      ⟨some (if v.parsed.ok then .guard (.counter .borrow) else .finish false), v,
        ready width input counter fuel⟩ 1 := by
  refine ⟨1, ?_, ?_⟩
  · cases h : v.parsed.ok <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux, h]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, program]

theorem zero_execution (width input counter fuel : Bits) (v : Local) (H : ℕ)
    (hc : counter.length ≤ H) (hf : fuel.length ≤ H) (hi : input.length ≤ H)
    (hz : binaryValue counter = 0) :
    ∃ ticks last,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.guard (.counter .borrow)), v, ready width input counter fuel⟩ =
        some ⟨none, last, ready width input [] []⟩ ∧ last.ok = decide (input = []) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.guard (.counter .borrow)), v, ready width input counter fuel⟩ ≤
        1000 * (1 + H) ^ 2 := by
  obtain ⟨tg, hr, hclock⟩ := guard_zero_call width input counter fuel v hz
  let vG := putGuard v (.zero, (false, none), v.guarded.2.2)
  let output := List.replicate counter.length true
  have eG : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ ⟨some .afterGuard, vG, ready width input output fuel⟩
      (80 * (1 + H) ^ 2) :=
    ⟨tg, hr, hclock.trans (by have h := two_square_le counter.length fuel.length H hc hf; omega)⟩
  have eZ := after_zero width input output fuel vG rfl
  have eF := finish_bound (decide (input = [])) width input output fuel (putIO vG input.head?) H
    (by simpa [output] using hc) hf
  obtain ⟨ticks, hR, hC⟩ := (eG.trans eZ).trans eF
  refine ⟨ticks, _, hR, rfl, hC.trans ?_⟩
  have h : 2 * input.length + 3 ≤ 5 * (1 + H) ^ 2 := by nlinarith
  omega

/-- Actual source execution, with numeric-value counter invariants and a
budget controlled by fuel length and original bit lengths only. -/
theorem loop_execution (n H : ℕ) (hw : n.bits.length ≤ H)
    (counter fuel input : Bits) (v : Local)
    (hc : counter.length ≤ H) (hf : fuel.length ≤ H) (hi : input.length ≤ H) :
    ∃ ticks last reader,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.guard (.counter .borrow)), v, ready n.bits.reverse input counter fuel⟩ =
          some ⟨none, last, ready n.bits.reverse reader [] []⟩ ∧
      last.ok = scan n fuel.length (binaryValue counter) input ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        ⟨some (.guard (.counter .borrow)), v, ready n.bits.reverse input counter fuel⟩ ≤
          20000 * (fuel.length + 1) * (1 + H) ^ 2 := by
  have hP : 1 ≤ (1 + H) ^ 2 := by nlinarith
  induction fuel generalizing counter input v with
  | nil =>
    by_cases hz : binaryValue counter = 0
    · obtain ⟨ticks, last, hr, hok, hclock⟩ := zero_execution n.bits.reverse input counter [] v H hc hf hi hz
      refine ⟨ticks, last, input, hr, ?_, hclock.trans ?_⟩
      · simpa only [List.length_nil, scan, hz, if_true] using hok
      · simp only [List.length_nil]
        nlinarith
    · have hp : 0 < binaryValue counter := by omega
      obtain ⟨tg, output, hlen, hvalue, hr, hclock⟩ := guard_positive_call n.bits.reverse input counter [] v hp
      let vG := putGuard v (.exhausted, (true, none), none)
      have eG : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ ⟨some .afterGuard, vG, ready n.bits.reverse input output []⟩
          (80 * (1 + H) ^ 2) :=
        ⟨tg, hr, hclock.trans (by have h := two_square_le counter.length 0 H hc (by omega); nlinarith)⟩
      have eZ := after_exhausted n.bits.reverse input output [] vG rfl
      have eF := finish_bound false n.bits.reverse input output [] vG H (by omega) (by simp)
      obtain ⟨ticks, hR, hC⟩ := (eG.trans eZ).trans eF
      refine ⟨ticks, _, input, hR, ?_, hC.trans ?_⟩
      · simp only [List.length_nil, scan, ite_eq_right hz, putIO]
      · simp only [List.length_nil]
        nlinarith
  | cons bit fuel ih =>
    have hft : fuel.length ≤ H := by simp only [List.length_cons] at hf; omega
    by_cases hz : binaryValue counter = 0
    · obtain ⟨ticks, last, hr, hok, hclock⟩ := zero_execution n.bits.reverse input counter (bit :: fuel) v H hc hf hi hz
      refine ⟨ticks, last, input, hr, ?_, hclock.trans ?_⟩
      · simpa only [List.length_cons, scan, hz, if_true] using hok
      · have hmono := Nat.mul_le_mul_left (20000 * (1 + H) ^ 2)
          (show 1 ≤ (bit :: fuel).length + 1 by omega)
        nlinarith
    · have hp : 0 < binaryValue counter := by omega
      obtain ⟨tg, output, hlen, hvalue, hr, hclock⟩ := guard_positive_call n.bits.reverse input counter (bit :: fuel) v hp
      simp only [List.cons_ne_nil, if_false, List.head?_cons, List.tail_cons] at hr
      let vG := putGuard v (.next, (true, none), some bit)
      have eG : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ ⟨some .afterGuard, vG, ready n.bits.reverse input output fuel⟩
          (80 * (1 + H) ^ 2) :=
        ⟨tg, hr, hclock.trans (by have h := two_square_le counter.length (bit :: fuel).length H hc hf; omega)⟩
      have eZ := after_positive n.bits.reverse input output fuel vG rfl
      obtain ⟨tr, lastRecord, hR, hflag, hRC⟩ := record_call n.bits.reverse input output fuel vG
      let rest := (PaidFixedGateRecordParser.outcome n.bits.reverse input).2
      let vR := putRecord vG lastRecord
      have eR : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
          ⟨some (.record (.tag (.read .unary))), vG, ready n.bits.reverse input output fuel⟩
          ⟨some .afterRecord, vR, ready n.bits.reverse rest output fuel⟩
          (8000 * (1 + H) ^ 2) := by
        refine ⟨tr, hR, hRC.trans ?_⟩
        have h := two_square_le n.bits.length input.length H hw hi
        simp only [List.length_reverse]
        nlinarith
      have eA := after_record n.bits.reverse rest output fuel vR
      cases hs : (PaidFixedGateRecordParser.outcome n.bits.reverse input).1 with
      | false =>
        have hv : vR.parsed.ok = false := hflag.trans hs
        rw [hv] at eA
        simp only [Bool.false_eq_true, if_false] at eA
        have eF := finish_bound false n.bits.reverse rest output fuel vR H (by omega) hft
        obtain ⟨ticks, hrun, hcost⟩ := (((eG.trans eZ).trans eR).trans eA).trans eF
        have hobs : PaidFixedGateRecordParser.validatedSuffix n input = none := by
          rw [← PaidFixedGateRecordParser.outcome_observation n input, hs]
          rfl
        refine ⟨ticks, _, rest, hrun, ?_, hcost.trans ?_⟩
        · simp only [List.length_cons, scan, ite_eq_right hz, hobs, putIO]
        · simp only [List.length_cons]
          have hmono := Nat.mul_le_mul_left (20000 * (1 + H) ^ 2)
            (show 1 ≤ fuel.length + 1 + 1 by omega)
          nlinarith
      | true =>
        have hv : vR.parsed.ok = true := hflag.trans hs
        rw [hv] at eA
        simp only [if_true] at eA
        have hobs : PaidFixedGateRecordParser.validatedSuffix n input = some rest := by
          rw [← PaidFixedGateRecordParser.outcome_observation n input, hs]
          rfl
        have hprogress := PaidFixedGateRecordParser.accepted_suffix_progress n input rest hobs
        obtain ⟨ti, last, reader, hI, hok, hIC⟩ := ih output rest vR (by omega) hft (by omega)
        have eI : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ _ := ⟨ti, hI, hIC⟩
        obtain ⟨ticks, hrun, hcost⟩ := (((eG.trans eZ).trans eR).trans eA).trans eI
        refine ⟨ticks, last, reader, hrun, ?_, hcost.trans ?_⟩
        · have hvout : binaryValue counter - 1 = binaryValue output := by omega
          simpa only [List.length_cons, scan, if_neg hz, hobs, hvout] using hok
        · simp only [List.length_cons]
          nlinarith

theorem decodedRecords_eq_decodeWord (n count : ℕ) (input : Bits) :
    decodedRecords n count input = FiniteAlgorithmContract.decodeWord n (natBits count ++ input) := by
  simp [decodedRecords, FiniteAlgorithmContract.decodeWord, rawWordCodec, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.PrefixCodec.list, readNat_complete]

/-- Complete all-input list-language and same-run cubic clock theorem.
The supplied width, little-endian counter and character-fuel stacks are
frontend data, whose paid construction remains outside this loop theorem. -/
theorem complete (n : ℕ) (input counter fuel : Bits) (v : Local)
    (hf : input.length ≤ fuel.length) :
    ∃ ticks last reader,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.guard (.counter .borrow)), v, ready n.bits.reverse input counter fuel⟩ =
          some ⟨none, last, ready n.bits.reverse reader [] []⟩ ∧
      last.ok = (FiniteAlgorithmContract.decodeWord n (natBits (binaryValue counter) ++ input)).isSome ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        ⟨some (.guard (.counter .borrow)), v, ready n.bits.reverse input counter fuel⟩ ≤
          20000 * (1 + n.bits.length + counter.length + fuel.length + input.length) ^ 3 := by
  let H := n.bits.length + counter.length + fuel.length + input.length
  obtain ⟨ticks, last, reader, hr, hok, hc⟩ := loop_execution n H (by dsimp [H]; omega)
    counter fuel input v (by dsimp [H]; omega) (by dsimp [H]; omega) (by dsimp [H]; omega)
  refine ⟨ticks, last, reader, hr, ?_, hc.trans ?_⟩
  · rwa [scan_eq_validate n fuel.length (binaryValue counter) input hf,
      validate_eq_decodedRecords, decodedRecords_eq_decodeWord] at hok
  · have hlen : fuel.length + 1 ≤ 1 + H := by dsimp [H]; omega
    calc
      _ ≤ 20000 * (1 + H) * (1 + H) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20000 hlen)
      _ = _ := by dsimp [H]; ring

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedGateRecordLoop
