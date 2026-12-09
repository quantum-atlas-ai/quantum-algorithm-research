import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedGateDecoder
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-!
# Paid canonical tag and wire validation

These are fixed finite-control Bool-stack subroutines for the existing gate
word decoder. Canonicality and the small-tag range test run in the same
program, and the cost theorem refers to that very execution. These routines
are not yet the whole list validator or `DecoderPolynomialTime`.
-/

set_option autoImplicit false

open Turing

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedGateRecords

open PaidFixedGateDecoder

namespace CheckedTag

abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.Local × GateTag.Local

inductive Label where
  | read (label : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.Label) | parsed | tag (label : GateTag.Label) | done
  deriving DecidableEq, Fintype

instance : Inhabited Label := ⟨.read .unary⟩

def getParse (v : Local) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.Local := v.1
def putParse (v : Local) (p : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.Local) : Local := (p, v.2)
def getTag (v : Local) : GateTag.Local := v.2
def putTag (v : Local) (t : GateTag.Local) : Local := (v.1, t)
def tagCode (_ : Fin 1) : Fin 3 := 2

def tagFrame (reader markers : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (S : Fin 1 → Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    Fin 3 → Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple reader markers (S 0)

theorem tagFrame_at (reader markers : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (S : Fin 1 → Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits)
    (k : Fin 1) : tagFrame reader markers S (tagCode k) = S k := by
  fin_cases k
  rfl

theorem tagFrame_update (reader markers : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (S : Fin 1 → Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits)
    (k : Fin 1) (bits : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    tagFrame reader markers (Function.update S k bits) =
      Function.update (tagFrame reader markers S) (tagCode k) bits := by
  funext j
  fin_cases k
  fin_cases j <;> simp [tagFrame, tagCode]

/-- Canonical parsing precedes the range test. A failed parse never enters
`GateTag`, so short noncanonical payloads cannot become accepted tags. -/
def program : Label → TM2.Stmt (fun _ : Fin 3 => Bool) Label Local
  | .read label =>
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt id Label.read .parsed getParse putParse (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.program label)
  | .parsed =>
    .branch (fun v => v.1.1)
      (.goto (fun _ => .tag .start))
      (.load (fun v => (v.1, (false, 0, none))) .halt)
  | .tag label =>
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt tagCode Label.tag .done getTag putTag (GateTag.program label)
  | .done => .halt

def result (input : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) : TM2.Cfg (fun _ : Fin 3 => Bool) Label Local :=
  let p := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []
  if p.var.1 then
    let t := GateTag.result (p.stk 2)
    ⟨none, (p.var, t.var), tagFrame (p.stk 0) (p.stk 1) t.stk⟩
  else ⟨none, (p.var, (false, 0, none)), p.stk⟩

/-- All raw inputs, including truncated and noncanonical natural fields,
execute with one common polynomial scan budget. Unconsumed suffixes are kept.
The range checker may leave a rejected oversized payload on its work stack;
whole-decoder rejection still needs the final bank cleanup. -/
theorem complete (input : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (v : Local) :
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.read .unary), v, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple input [] []⟩ = some (result input) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        ⟨some (.read .unary), v, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple input [] []⟩ ≤
        120 * (1 + input.length) ^ 2 := by
  let p := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []
  obtain ⟨readTicks, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.complete input [] (getParse v)
  obtain ⟨hR, hRC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution id Label.read .parsed getParse putParse
    id (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.program program (fun _ => rfl)
    v readTicks _ _ hr
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some,
    putParse, getParse, id_eq, Prod.eta] at hR hRC
  have hPhalt : p.l = none := by
    simp [p, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult]
  rw [show (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []).l = none from hPhalt] at hR
  simp only [Option.map_none, Option.getD_none] at hR
  have eR : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read .unary), v, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple input [] []⟩
      ⟨some .parsed, (p.var, v.2), p.stk⟩ (50 * (1 + input.length) ^ 2) :=
    ⟨readTicks, hR, by simpa only [List.length_nil, Nat.add_zero] using hRC.trans_le hc⟩
  cases hp : p.var.1 with
  | false =>
    change (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []).var.1 = false at hp
    have hs : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some .parsed, (p.var, v.2), p.stk⟩ =
        some (result input) := by
      simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux, result, p, hp]
    have hsc : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1
        ⟨some .parsed, (p.var, v.2), p.stk⟩ = 1 := by
      simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, p, hp]
    obtain ⟨ticks, hrun, hclock⟩ := eR.trans ⟨1, hs, hsc.le⟩
    refine ⟨ticks, hrun, hclock.trans ?_⟩
    have hh : 1 ≤ (1 + input.length) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    omega
  | true =>
    change (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []).var.1 = true at hp
    have hs : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some .parsed, (p.var, v.2), p.stk⟩ =
        some ⟨some (.tag .start), (p.var, v.2), p.stk⟩ := by
      simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux, p, hp]
    have hsc : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1
        ⟨some .parsed, (p.var, v.2), p.stk⟩ = 1 := by
      simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, p, hp]
    obtain ⟨ht, htc⟩ := GateTag.complete (p.stk 2) (getTag (p.var, v.2))
    obtain ⟨hT, hTC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution tagCode Label.tag .done getTag putTag
      (tagFrame (p.stk 0) (p.stk 1)) (tagFrame_at _ _) (tagFrame_update _ _)
      (fun _ _ => rfl) (fun _ _ _ => rfl) GateTag.program program (fun _ => rfl)
      (p.var, v.2) (GateTag.ticks (p.stk 2)) _ _ ht
    have hframe : tagFrame (p.stk 0) (p.stk 1)
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack (p.stk 2)) = p.stk := by
      funext k
      fin_cases k <;> rfl
    simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, GateTag.result,
      Option.map_none, Option.getD_none, putTag, getTag, hframe] at hT hTC
    let last : TM2.Cfg (fun _ : Fin 3 => Bool) Label Local :=
      ⟨some .done, (p.var, (GateTag.result (p.stk 2)).var),
        tagFrame (p.stk 0) (p.stk 1) (GateTag.result (p.stk 2)).stk⟩
    have heT : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
        ⟨some (.tag .start), (p.var, v.2), p.stk⟩ last
        (60 * (1 + (p.stk 2).length) ^ 2) :=
      ⟨GateTag.ticks (p.stk 2), hT, hTC.trans_le htc⟩
    have hh : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 last = some (result input) := by
      simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux, last, result, p, hp]
    have hhc : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1 last = 1 := rfl
    obtain ⟨ticks, hrun, hclock⟩ :=
      ((eR.trans ⟨1, hs, hsc.le⟩).trans heT).trans ⟨1, hh, hhc.le⟩
    refine ⟨ticks, hrun, hclock.trans ?_⟩
    have hsize := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.result_size input []
    change (p.stk 0).length + (p.stk 1).length + (p.stk 2).length ≤ input.length + 0 at hsize
    have hlen : 1 + (p.stk 2).length ≤ 1 + input.length := by omega
    have hpow := Nat.pow_le_pow_left hlen 2
    have hone : 1 ≤ (1 + input.length) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    omega

/-- Exact all-input language of the executed canonical tag reader. -/
theorem result_success_iff (input : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    (result input).var.2.1 = true ↔
      ∃ tag rest, readNat input = some (tag, rest) ∧ tag < 8 := by
  cases hr : readNat input with
  | none =>
    have hp : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []).var.1 = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.success_flag input []).mp h hr
    simp [result, hp]
  | some pair =>
    rcases pair with ⟨tag, rest⟩
    rw [readNat_sound input tag rest hr]
    simp [result, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.halted_valid, GateTag.canonical_success_iff]

/-- Accepted tags return their precise finite value and the original suffix;
zero and CNOT tag seven are covered by the same actual execution. -/
theorem canonical_execution (tag : Fin 8) (rest : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (v : Local) :
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.read .unary), v, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits tag.val ++ rest) [] []⟩ =
        some ⟨none, ((true, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField tag.val.bits none), (true, tag, none)),
          Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple rest [] []⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        ⟨some (.read .unary), v, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits tag.val ++ rest) [] []⟩ ≤
        120 * (1 + (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits tag.val ++ rest).length) ^ 2 := by
  simpa only [result, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.halted_valid, Bool.true_eq, ↓reduceIte,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple_zero, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple_one, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple_two, List.append_nil,
    GateTag.result_canonical, tagFrame, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack] using
    complete (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits tag.val ++ rest) v

end CheckedTag

/-! ## Three paid comparisons of the actual binary address stacks -/

namespace WireCheck

inductive Slot where
  | width | first | second | temp | left | right
  deriving DecidableEq, Fintype

inductive Stage where
  | first | second | distinct
  deriving DecidableEq, Fintype

structure Local where
  valid : Bool
  tag : Fin 8
  compared : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.Local
  io : Symbol
  deriving DecidableEq, Fintype

inductive Label where
  | compare (stage : Stage) (label : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.Label)
  | after (stage : Stage)
  deriving DecidableEq, Fintype

instance : Inhabited Label := ⟨.compare .first .start⟩

def store (width first second temp left right : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) : Slot → Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits
  | .width => width
  | .first => first
  | .second => second
  | .temp => temp
  | .left => left
  | .right => right

def getCompare (v : Local) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.Local := v.compared
def putCompare (v : Local) (c : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.Local) : Local := {v with compared := c}

def compareCode (stage : Stage) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.Slot → Slot
  | .first => match stage with | .first => .first | .second => .second | .distinct => .first
  | .second => match stage with | .first => .width | .second => .width | .distinct => .second
  | .temp => .temp
  | .left => .left
  | .right => .right

def compareFrame (stage : Stage) (width first second : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits)
    (S : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.Slot → Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) : Slot → Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits :=
  match stage with
  | .first => store (S .second) (S .first) second (S .temp) (S .left) (S .right)
  | .second => store (S .second) first (S .first) (S .temp) (S .left) (S .right)
  | .distinct => store width (S .first) (S .second) (S .temp) (S .left) (S .right)

theorem compareFrame_at (stage : Stage) (width first second : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits)
    (S : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.Slot → Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (k : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.Slot) :
    compareFrame stage width first second S (compareCode stage k) = S k := by
  cases stage <;> cases k <;> rfl

theorem compareFrame_update (stage : Stage) (width first second : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits)
    (S : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.Slot → Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (k : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.Slot) (bits : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    compareFrame stage width first second (Function.update S k bits) =
      Function.update (compareFrame stage width first second S) (compareCode stage k) bits := by
  funext j
  cases stage <;> cases k <;> cases j <;> simp [compareFrame, compareCode, store]

/-- Every branch compares only finite binary strings. In particular a large
malformed binary address is not expanded to its numerical value. Canonical
zero is recognized by an empty second payload only after canonical parsing. -/
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .compare stage label =>
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (compareCode stage) (Label.compare stage) (.after stage)
      getCompare putCompare (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.program label)
  | .after .first =>
    .load (fun v => {v with valid := decide (v.compared.1.1 = .lt)})
      (.goto (fun _ => .compare .second .start))
  | .after .second =>
    .load (fun v => {v with valid := v.valid &&
      (decide (v.tag.val ≠ 7) || decide (v.compared.1.1 = .lt))})
      (.goto (fun _ => .compare .distinct .start))
  | .after .distinct =>
    .peek .second (fun v bit => {v with io := bit})
      (.load (fun v => {v with valid := v.valid &&
        (if v.tag.val = 7 then decide (v.compared.1.1 ≠ .eq) else v.io.isNone)}) .halt)

def validBits (tag : Fin 8) (width first second : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) : Bool :=
  decide (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.order first width = .lt) &&
    (decide (tag.val ≠ 7) || decide (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.order second width = .lt)) &&
    (if tag.val = 7 then decide (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.order first second ≠ .eq)
      else second.head?.isNone)

def finalLocal (v : Local) (width first second : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) : Local :=
  ⟨validBits v.tag width first second, v.tag,
    ((Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.order first second, none, none), none), second.head?⟩

/-- One embedded comparison, retaining all three original address strings. -/
theorem compare_all (stage : Stage) (width first second : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (v : Local) :
    let a := match stage with | .first => first | .second => second | .distinct => first
    let b := match stage with | .first => width | .second => width | .distinct => second
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.compare stage .start), v, store width first second [] [] []⟩ =
        some ⟨some (.after stage),
          {v with compared := ((Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.order a b, none, none), none)},
          store width first second [] [] []⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        ⟨some (.compare stage .start), v, store width first second [] [] []⟩ ≤
        100 * (1 + a.length + b.length) ^ 2 := by
  intro a b
  obtain ⟨ticks, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.complete a b (getCompare v)
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution (compareCode stage) (Label.compare stage) (.after stage)
    getCompare putCompare (compareFrame stage width first second)
    (compareFrame_at stage width first second) (compareFrame_update stage width first second)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.program program (fun _ => rfl)
    v ticks _ _ hr
  have hframe : compareFrame stage width first second (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.store a b [] [] []) =
      store width first second [] [] [] := by
    cases stage <;> rfl
  have hput : putCompare v (getCompare v) = v := by cases v; rfl
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
    Option.getD_none, hframe, hput] at hR hC
  exact ⟨ticks, hR, hC.trans_le hc⟩

/-- All binary stack inputs execute the three real comparisons and the final
reserved-zero/CNOT check, with a clock bound using bit lengths only. This
routine retains its input stacks for the enclosing record/list validator. -/
theorem complete (width first second : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (v : Local) :
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.compare .first .start), v, store width first second [] [] []⟩ =
        some ⟨none, finalLocal v width first second, store width first second [] [] []⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        ⟨some (.compare .first .start), v, store width first second [] [] []⟩ ≤
        400 * (1 + width.length + first.length + second.length) ^ 2 := by
  let cmp (a b : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.Local :=
    ((Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.order a b, none, none), none)
  let v1 : Local := {v with compared := cmp first width}
  let v2 : Local := {v1 with valid := decide (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.order first width = .lt)}
  let v3 : Local := {v2 with compared := cmp second width}
  let v4 : Local := {v3 with valid := v2.valid &&
    (decide (v.tag.val ≠ 7) || decide (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.order second width = .lt))}
  let v5 : Local := {v4 with compared := cmp first second}
  obtain ⟨t1, h1, hc1⟩ := compare_all .first width first second v
  obtain ⟨t2, h2, hc2⟩ := compare_all .second width first second v2
  obtain ⟨t3, h3, hc3⟩ := compare_all .distinct width first second v4
  have e1 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ _ := ⟨t1, h1, hc1⟩
  have e2 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ _ := ⟨t2, h2, hc2⟩
  have e3 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ _ := ⟨t3, h3, hc3⟩
  have hs1 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1
      ⟨some (.after .first), v1, store width first second [] [] []⟩ =
      some ⟨some (.compare .second .start), v2, store width first second [] [] []⟩ := rfl
  have hsc1 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1
      ⟨some (.after .first), v1, store width first second [] [] []⟩ = 1 := rfl
  have hs2 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1
      ⟨some (.after .second), v3, store width first second [] [] []⟩ =
      some ⟨some (.compare .distinct .start), v4, store width first second [] [] []⟩ := rfl
  have hsc2 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1
      ⟨some (.after .second), v3, store width first second [] [] []⟩ = 1 := rfl
  have hs3 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1
      ⟨some (.after .distinct), v5, store width first second [] [] []⟩ =
      some ⟨none, finalLocal v width first second, store width first second [] [] []⟩ := rfl
  have hsc3 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1
      ⟨some (.after .distinct), v5, store width first second [] [] []⟩ =
      2 * second.length + 3 := by
    simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, store]
    omega
  obtain ⟨ticks, hr, hc⟩ :=
    ((((e1.trans ⟨1, hs1, hsc1.le⟩).trans e2).trans ⟨1, hs2, hsc2.le⟩).trans e3).trans
      ⟨1, hs3, hsc3.le⟩
  refine ⟨ticks, hr, hc.trans ?_⟩
  let B := 1 + width.length + first.length + second.length
  have h1b := Nat.pow_le_pow_left
    (show 1 + first.length + width.length ≤ B by dsimp [B]; omega) 2
  have h2b := Nat.pow_le_pow_left
    (show 1 + second.length + width.length ≤ B by dsimp [B]; omega) 2
  have h3b := Nat.pow_le_pow_left
    (show 1 + first.length + second.length ≤ B by dsimp [B]; omega) 2
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hS : second.length ≤ B := by dsimp [B]; omega
  have hBB : B ≤ B ^ 2 := by nlinarith
  change 100 * (1 + first.length + width.length) ^ 2 + 1 +
    100 * (1 + second.length + width.length) ^ 2 + 1 +
    100 * (1 + first.length + second.length) ^ 2 + (2 * second.length + 3) ≤ 400 * B ^ 2
  omega

/-- Canonical binary address interpretation; the fixed finite tag is the
output of `CheckedTag`, not an unbounded local register. -/
theorem validBits_canonical (tag : Fin 8) (n first second : ℕ) :
    validBits tag n.bits.reverse first.bits.reverse second.bits.reverse = true ↔
      first < n ∧ (if tag.val = 7 then second < n ∧ first ≠ second else second = 0) := by
  have hempty : second.bits.reverse.head?.isNone = true ↔ second = 0 := by
    constructor
    · intro h
      have he : second.bits.reverse = [] := List.head?_eq_none_iff.mp (Option.isNone_iff_eq_none.mp h)
      have hn := congrArg (fun bits => binaryValue bits.reverse) he
      simp only [List.reverse_reverse, List.reverse_nil] at hn
      change binaryValue second.bits = 0 at hn
      rw [binaryValue_bits] at hn
      exact hn
    · rintro rfl
      rfl
  simp only [validBits, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.order, List.reverse_reverse, binaryValue_bits,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  by_cases ht : tag.val = 7
  · simp only [ht, ne_eq, not_true_eq_false, false_or, ↓reduceIte]
    split_ifs <;> simp_all <;> omega
  · simp only [ht, ↓reduceIte, hempty]
    split_ifs <;> simp_all

/-- The numerical legality statement and the paid trace refer to exactly
one run of the fixed finite wire validator. Its data arguments are the
canonical big-endian outputs of the checked natural parser. -/
theorem canonical_execution (n first second : ℕ) (v : Local) :
    ∃ ticks last,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.compare .first .start), v,
          store n.bits.reverse first.bits.reverse second.bits.reverse [] [] []⟩ = some last ∧
      last.l = none ∧
      (last.var.valid = true ↔ first < n ∧
        (if v.tag.val = 7 then second < n ∧ first ≠ second else second = 0)) ∧
      last.stk = store n.bits.reverse first.bits.reverse second.bits.reverse [] [] [] ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        ⟨some (.compare .first .start), v,
          store n.bits.reverse first.bits.reverse second.bits.reverse [] [] []⟩ ≤
        400 * (1 + n.bits.length + first.bits.length + second.bits.length) ^ 2 := by
  obtain ⟨ticks, hr, hc⟩ := complete n.bits.reverse first.bits.reverse second.bits.reverse v
  exact ⟨ticks, _, hr, rfl, validBits_canonical v.tag n first second, rfl,
    by simpa only [List.length_reverse] using hc⟩

end WireCheck

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedGateRecords
