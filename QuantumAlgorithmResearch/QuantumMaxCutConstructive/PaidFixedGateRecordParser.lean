import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedGateRecords
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-!
# One paid fixed-gate record

A fixed finite Bool-stack program reads a canonical tag and two canonical wire
fields, checks the original gate legality, and physically clears its work
banks on both acceptance and rejection. Width and unread input are data on
stacks; neither becomes an unbounded local register. This is one record, not
the counted list parser or the final TM0 decoder.
-/

set_option autoImplicit false

open Turing

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedGateRecordParser

open PaidFixedGateRecords FixedGateExecution FiniteAlgorithmContract

inductive Work where
  | markers | tagPayload | first | second | temp | left | right
  deriving DecidableEq, Fintype

/-- Two persistent banks and seven scratch banks, all with Bool alphabet. -/
inductive Slot where
  | width | reader | work (bank : Work)
  deriving DecidableEq, Fintype

structure Local where
  tagged : CheckedTag.Local
  wires : WireCheck.Local
  ok : Bool
  io : Symbol
  deriving DecidableEq, Fintype

inductive Label where
  | tag (label : CheckedTag.Label) | afterTag
  | read (second : Bool) (label : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.Label) | afterRead (second : Bool)
  | wire (label : WireCheck.Label) | afterWire
  | finish (ok : Bool) | clear (bank : Work) (label : Fin 1) | done
  deriving DecidableEq, Fintype

instance : Inhabited Label := ⟨.tag (.read .unary)⟩

def ready (width reader : Bits) : Slot → Bits
  | .width => width
  | .reader => reader
  | .work _ => []

def getTag (v : Local) : CheckedTag.Local := v.tagged
def putTag (v : Local) (t : CheckedTag.Local) : Local := {v with tagged := t}
def getNat (v : Local) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.Local := v.tagged.1
def putNat (v : Local) (p : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.Local) : Local := {v with tagged := (p, v.tagged.2)}
def getWire (v : Local) : WireCheck.Local := v.wires
def putWire (v : Local) (w : WireCheck.Local) : Local := {v with wires := w}
def getIO (v : Local) : Symbol := v.io
def putIO (v : Local) (bit : Symbol) : Local := {v with io := bit}

def fieldBank (second : Bool) : Work := if second then .second else .first

def parseCode (bank : Work) : Fin 3 → Slot
  | 0 => .reader
  | 1 => .work .markers
  | _ => .work bank

/-- This frame is used only for the three distinct payload banks. -/
def parseFrame (bank : Work) (saved : Slot → Bits) (S : Fin 3 → Bits) : Slot → Bits
  | .width => saved .width
  | .reader => S 0
  | .work w => if w = .markers then S 1 else if w = bank then S 2 else saved (.work w)

theorem parseFrame_at (bank : Work) (hb : bank ≠ .markers) (saved : Slot → Bits)
    (S : Fin 3 → Bits) (k : Fin 3) :
    parseFrame bank saved S (parseCode bank k) = S k := by
  fin_cases k <;> simp [parseFrame, parseCode, hb]

theorem parseFrame_update (bank : Work) (hb : bank ≠ .markers) (saved : Slot → Bits)
    (S : Fin 3 → Bits) (k : Fin 3) (bits : Bits) :
    parseFrame bank saved (Function.update S k bits) =
      Function.update (parseFrame bank saved S) (parseCode bank k) bits := by
  funext j
  fin_cases k <;> cases j with
  | width => simp [parseFrame, parseCode]
  | reader => simp [parseFrame, parseCode]
  | work w =>
    cases w <;> cases bank <;> simp_all [parseFrame, parseCode]

theorem parseFrame_same (bank : Work) (hb : bank ≠ .markers) (S : Slot → Bits) :
    parseFrame bank S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple (S .reader) (S (.work .markers)) (S (.work bank))) = S := by
  funext j
  cases j with
  | width => rfl
  | reader => rfl
  | work w => cases w <;> cases bank <;> simp_all [parseFrame]

def wireCode : WireCheck.Slot → Slot
  | .width => .width
  | .first => .work .first
  | .second => .work .second
  | .temp => .work .temp
  | .left => .work .left
  | .right => .work .right

def wireFrame (saved : Slot → Bits) (S : WireCheck.Slot → Bits) : Slot → Bits
  | .width => S .width
  | .reader => saved .reader
  | .work .first => S .first
  | .work .second => S .second
  | .work .temp => S .temp
  | .work .left => S .left
  | .work .right => S .right
  | .work w => saved (.work w)

theorem wireFrame_at (saved : Slot → Bits) (S : WireCheck.Slot → Bits) (k : WireCheck.Slot) :
    wireFrame saved S (wireCode k) = S k := by cases k <;> rfl

theorem wireFrame_update (saved : Slot → Bits) (S : WireCheck.Slot → Bits)
    (k : WireCheck.Slot) (bits : Bits) :
    wireFrame saved (Function.update S k bits) =
      Function.update (wireFrame saved S) (wireCode k) bits := by
  funext j
  cases k <;> cases j with
  | width => simp [wireFrame, wireCode]
  | reader => simp [wireFrame, wireCode]
  | work w => cases w <;> simp [wireFrame, wireCode]

def nextWork : Work → Option Work
  | .markers => some .tagPayload
  | .tagPayload => some .first
  | .first => some .second
  | .second => some .temp
  | .temp => some .left
  | .left => some .right
  | .right => none

def clearNext (bank : Work) : Label :=
  match nextWork bank with | some w => .clear w 0 | none => .done

def copyTag (v : Local) : Local := {v with wires := {v.wires with tag := v.tagged.2.2.1}}

/-- Every rejection enters the same physical cleanup path as acceptance. -/
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .tag label => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (parseCode .tagPayload) Label.tag .afterTag
      getTag putTag (CheckedTag.program label)
  | .afterTag => .branch (fun v => v.tagged.2.1)
      (.goto (fun _ => .read false .unary)) (.goto (fun _ => .finish false))
  | .read second label => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (parseCode (fieldBank second))
      (Label.read second) (.afterRead second) getNat putNat (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.program label)
  | .afterRead false => .branch (fun v => v.tagged.1.1)
      (.goto (fun _ => .read true .unary)) (.goto (fun _ => .finish false))
  | .afterRead true => .branch (fun v => v.tagged.1.1)
      (.load copyTag (.goto (fun _ => .wire (.compare .first .start))))
      (.goto (fun _ => .finish false))
  | .wire label => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt wireCode Label.wire .afterWire getWire putWire (WireCheck.program label)
  | .afterWire => .goto (fun v => .finish v.wires.valid)
  | .finish ok => .load (fun v => {v with ok := ok}) (.goto (fun _ => .clear .markers 0))
  | .clear bank label => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => .work bank)
      (Label.clear bank) (clearNext bank) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram label)
  | .done => .halt

/-- Only the mathematical output observation, referring to the unchanged codec. -/
def validatedSuffix (n : ℕ) (input : Bits) : Option Bits := do
  let (record, rest) ← rawGateCodec.parse input
  if (decodeRawGate n record).isSome then some rest else none

def observedSuffix (last : TM2.Cfg (fun _ : Slot => Bool) Label Local) : Option Bits :=
  if last.var.ok then some (last.stk .reader) else none

def parseStore (S : Slot → Bits) (bank : Work)
    (r : TM2.Cfg (fun _ : Fin 3 => Bool) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.Label Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.Local) : Slot → Bits :=
  parseFrame bank S r.stk

/-- All-input checked-tag call transported to the actual parent bank. -/
theorem tag_call (S : Slot → Bits) (v : Local)
    (hm : S (.work .markers) = []) (ht : S (.work .tagPayload) = []) :
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.tag (.read .unary)), v, S⟩ =
        some ⟨some .afterTag, putTag v (CheckedTag.result (S .reader)).var,
          parseFrame .tagPayload S (CheckedTag.result (S .reader)).stk⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.tag (.read .unary)), v, S⟩ ≤
        120 * (1 + (S .reader).length) ^ 2 := by
  obtain ⟨ticks, hr, hc⟩ := CheckedTag.complete (S .reader) (getTag v)
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution (parseCode .tagPayload) Label.tag .afterTag getTag putTag
    (parseFrame .tagPayload S) (parseFrame_at .tagPayload (by decide) S)
    (parseFrame_update .tagPayload (by decide) S)
    (fun _ _ => rfl) (fun _ _ _ => rfl) CheckedTag.program program (fun _ => rfl)
    v ticks _ _ hr
  have hframe : parseFrame .tagPayload S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple (S .reader) [] []) = S := by
    simpa only [hm, ht] using parseFrame_same .tagPayload (by decide) S
  have hput : putTag v (getTag v) = v := by cases v; rfl
  have hhalt : (CheckedTag.result (S .reader)).l = none := by
    cases hp : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult (S .reader) []).var.1 <;>
      simp [CheckedTag.result, hp]
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hhalt,
    Option.map_none, Option.getD_none, hframe, hput] at hR hC
  exact ⟨ticks, hR, hC.trans_le hc⟩

/-- All-input natural-field call; payload size is data, never loop count. -/
theorem nat_call (second : Bool) (S : Slot → Bits) (v : Local)
    (hm : S (.work .markers) = []) (ht : S (.work (fieldBank second)) = []) :
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.read second .unary), v, S⟩ =
        some ⟨some (.afterRead second), putNat v (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult (S .reader) []).var,
          parseStore S (fieldBank second) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult (S .reader) [])⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.read second .unary), v, S⟩ ≤
        50 * (1 + (S .reader).length) ^ 2 := by
  have hb : fieldBank second ≠ .markers := by cases second <;> decide
  obtain ⟨ticks, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.complete (S .reader) [] (getNat v)
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution (parseCode (fieldBank second))
    (Label.read second) (.afterRead second) getNat putNat
    (parseFrame (fieldBank second) S) (parseFrame_at _ hb S) (parseFrame_update _ hb S)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.program program (fun _ => rfl)
    v ticks _ _ hr
  have hframe : parseFrame (fieldBank second) S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple (S .reader) [] []) = S := by
    simpa only [hm, ht] using parseFrame_same (fieldBank second) hb S
  have hput : putNat v (getNat v) = v := by cases v; rfl
  have hhalt : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult (S .reader) []).l = none := rfl
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hhalt,
    Option.map_none, Option.getD_none, hframe, hput] at hR hC
  exact ⟨ticks, hR, by simpa only [List.length_nil, Nat.add_zero] using hC.trans_le hc⟩

/-- All-input binary wire checks retain every parent bank. -/
theorem wire_call (S : Slot → Bits) (v : Local)
    (ht : S (.work .temp) = []) (hl : S (.work .left) = []) (hr : S (.work .right) = []) :
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.wire (.compare .first .start)), v, S⟩ =
        some ⟨some .afterWire,
          putWire v (WireCheck.finalLocal v.wires (S .width) (S (.work .first)) (S (.work .second))), S⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.wire (.compare .first .start)), v, S⟩ ≤
        400 * (1 + (S .width).length + (S (.work .first)).length + (S (.work .second)).length) ^ 2 := by
  obtain ⟨ticks, hR, hC⟩ := WireCheck.complete (S .width) (S (.work .first)) (S (.work .second)) v.wires
  obtain ⟨hN, hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution wireCode Label.wire .afterWire getWire putWire
    (wireFrame S) (wireFrame_at S) (wireFrame_update S)
    (fun _ _ => rfl) (fun _ _ _ => rfl) WireCheck.program program (fun _ => rfl)
    v ticks _ _ hR
  have hframe : wireFrame S
      (WireCheck.store (S .width) (S (.work .first)) (S (.work .second)) [] [] []) = S := by
    funext j
    cases j with
    | width => rfl
    | reader => rfl
    | work w => cases w <;> simp [wireFrame, WireCheck.store, ht, hl, hr]
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
    Option.getD_none, hframe] at hN hNC
  exact ⟨ticks, hN, hNC.trans_le hC⟩

/-! Cleanup is a fixed control path, not a runtime list-valued register. -/

def clearFrame (bank : Work) (S : Slot → Bits) (T : Fin 1 → Bits) : Slot → Bits :=
  Function.update S (.work bank) (T 0)

theorem clearFrame_at (bank : Work) (S : Slot → Bits) (T : Fin 1 → Bits) (k : Fin 1) :
    clearFrame bank S T (.work bank) = T k := by fin_cases k; simp [clearFrame]

theorem clearFrame_update (bank : Work) (S : Slot → Bits) (T : Fin 1 → Bits)
    (k : Fin 1) (bits : Bits) :
    clearFrame bank S (Function.update T k bits) =
      Function.update (clearFrame bank S T) (.work bank) bits := by
  fin_cases k
  simp [clearFrame]

theorem clear_call (bank : Work) (S : Slot → Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ((S (.work bank)).length + 1) ⟨some (.clear bank 0), v, S⟩ =
      some ⟨some (clearNext bank), putIO v none, Function.update S (.work bank) []⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ((S (.work bank)).length + 1)
      ⟨some (.clear bank 0), v, S⟩ =
      (S (.work bank)).length ^ 2 + 3 * (S (.work bank)).length + 3 := by
  have hD := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run (S (.work bank)) (getIO v)
  have hDC := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock (S (.work bank)) (getIO v)
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution (fun _ : Fin 1 => .work bank)
    (Label.clear bank) (clearNext bank) getIO putIO (clearFrame bank S)
    (clearFrame_at bank S) (clearFrame_update bank S)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram program (fun _ => rfl)
    v ((S (.work bank)).length + 1) _ _ hD
  have hf : clearFrame bank S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack (S (.work bank))) = S := by
    simp [clearFrame, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack]
  have hp : putIO v (getIO v) = v := by cases v; rfl
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
    Option.getD_none, hf, hp] at hR hC
  exact ⟨hR, hC.trans hDC⟩

def clearStart : List Work → Label
  | [] => .done
  | bank :: _ => .clear bank 0

def clearRoute : List Work → Prop
  | [] => True
  | bank :: banks => clearNext bank = clearStart banks ∧ clearRoute banks

def cleared (S : Slot → Bits) : List Work → Slot → Bits
  | [] => S
  | bank :: banks => cleared (Function.update S (.work bank) []) banks

def clearVar (v : Local) : List Work → Local
  | [] => v
  | _ :: _ => putIO v none

def clearCost (S : Slot → Bits) : List Work → ℕ
  | [] => 1
  | bank :: banks => (S (.work bank)).length ^ 2 + 3 * (S (.work bank)).length + 3 +
      clearCost (Function.update S (.work bank) []) banks

theorem clear_list (banks : List Work) (hroute : clearRoute banks) (S : Slot → Bits) (v : Local) :
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (clearStart banks), v, S⟩ =
        some ⟨none, clearVar v banks, cleared S banks⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (clearStart banks), v, S⟩ ≤ clearCost S banks := by
  induction banks generalizing S v with
  | nil => exact ⟨1, rfl, le_rfl⟩
  | cons bank banks ih =>
    obtain ⟨hn, hrest⟩ := hroute
    obtain ⟨hD, hDC⟩ := clear_call bank S v
    rw [hn] at hD
    obtain ⟨ticks, hR, hRC⟩ := ih hrest (Function.update S (.work bank) []) (putIO v none)
    have eD : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ _ := ⟨(S (.work bank)).length + 1, hD, hDC.le⟩
    have eR : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ _ := ⟨ticks, hR, hRC⟩
    obtain ⟨total, hr, hc⟩ := eD.trans eR
    refine ⟨total, ?_, hc⟩
    have he : clearVar (putIO v none) banks = putIO v none := by cases banks <;> rfl
    rw [he] at hr
    simpa only [clearStart, clearVar, cleared] using hr

def workList : List Work := [.markers, .tagPayload, .first, .second, .temp, .left, .right]

theorem workList_route : clearRoute workList := by simp [clearRoute, workList, clearNext, nextWork, clearStart]

theorem cleared_workList (S : Slot → Bits) : cleared S workList = ready (S .width) (S .reader) := by
  funext j
  cases j with
  | width => simp [cleared, workList, ready]
  | reader => simp [cleared, workList, ready]
  | work w => cases w <;> simp [cleared, workList, ready]

theorem clearCost_bound (banks : List Work) (S : Slot → Bits) (H : ℕ)
    (hH : ∀ bank, (S (.work bank)).length ≤ H) :
    clearCost S banks ≤ (banks.length + 1) * (H ^ 2 + 3 * H + 4) := by
  induction banks generalizing S with
  | nil => simp [clearCost]
  | cons bank banks ih =>
    have hnew : ∀ w, ((Function.update S (.work bank) []) (.work w)).length ≤ H := by
      intro w
      by_cases hw : w = bank
      · subst w; simp
      · simpa only [Function.update_of_ne (fun h => hw (Slot.work.inj h))] using hH w
    have ht := ih _ hnew
    have hb := hH bank
    have hb2 := Nat.mul_le_mul hb hb
    simp only [clearCost, List.length_cons]
    nlinarith

/-- Paid cleanup preserves both persistent banks and the chosen acceptance bit. -/
theorem finish_call (ok : Bool) (S : Slot → Bits) (v : Local) (H : ℕ)
    (hH : ∀ bank, (S (.work bank)).length ≤ H) :
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.finish ok), v, S⟩ =
        some ⟨none, putIO {v with ok := ok} none, ready (S .width) (S .reader)⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.finish ok), v, S⟩ ≤ 100 * (1 + H) ^ 2 := by
  obtain ⟨ticks, hr, hc⟩ := clear_list workList workList_route S {v with ok := ok}
  rw [cleared_workList] at hr
  have hs : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some (.finish ok), v, S⟩ =
      some ⟨some (.clear .markers 0), {v with ok := ok}, S⟩ := rfl
  have hsc : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1 ⟨some (.finish ok), v, S⟩ = 1 := rfl
  have es : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ 1 := ⟨1, hs, hsc.le⟩
  have ec : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ _ := ⟨ticks, hr, hc⟩
  obtain ⟨total, hR, hC⟩ := es.trans ec
  refine ⟨total, hR, hC.trans ?_⟩
  have hb := clearCost_bound workList S H hH
  change clearCost S workList ≤ 8 * (H ^ 2 + 3 * H + 4) at hb
  nlinarith

/-! The following pure outcomes describe the finite source control flow;
execution theorems below connect them to the unchanged codec language. -/

def data (width reader first second : Bits) : Slot → Bits
  | .width => width
  | .reader => reader
  | .work .first => first
  | .work .second => second
  | .work _ => []

def secondOutcome (tag : Fin 8) (width first input : Bits) : Bool × Bits :=
  let p := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []
  (if p.var.1 then WireCheck.validBits tag width first (p.stk 2) else false, p.stk 0)

def firstOutcome (tag : Fin 8) (width input : Bits) : Bool × Bits :=
  let p := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []
  if p.var.1 then secondOutcome tag width (p.stk 2) (p.stk 0) else (false, p.stk 0)

def outcome (width input : Bits) : Bool × Bits :=
  let p := CheckedTag.result input
  if p.var.2.1 then firstOutcome p.var.2.2.1 width (p.stk 0) else (false, p.stk 0)

theorem nat_result_bound (input : Bits) (k : Fin 3) :
    ((Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []).stk k).length ≤ input.length := by
  have h := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.result_size input []
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.size, List.length_nil, Nat.add_zero] at h
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl <;> omega

theorem tag_result_bound (input : Bits) (k : Fin 3) :
    ((CheckedTag.result input).stk k).length ≤ input.length := by
  have h0 := nat_result_bound input 0
  have h1 := nat_result_bound input 1
  have h2 := nat_result_bound input 2
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl <;>
    cases hp : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []).var.1 <;>
    simp only [CheckedTag.result, hp, Bool.false_eq_true, ↓reduceIte,
      CheckedTag.tagFrame, PaidFixedGateDecoder.GateTag.result,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple_zero, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple_one, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple_two,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack, List.length_drop] <;> omega

theorem data_height (width reader first second : Bits) (H : ℕ)
    (hf : first.length ≤ H) (hs : second.length ≤ H) (w : Work) :
    (data width reader first second (.work w)).length ≤ H := by
  cases w <;> simp [data, hf, hs]

theorem frame_height (bank : Work) (S : Slot → Bits) (p : Fin 3 → Bits) (H : ℕ)
    (hS : ∀ w, (S (.work w)).length ≤ H) (hp : ∀ k, (p k).length ≤ H) (w : Work) :
    (parseFrame bank S p (.work w)).length ≤ H := by
  simp only [parseFrame]
  split_ifs
  · exact hp 1
  · exact hp 2
  · exact hS w

theorem nat_success_stack (input : Bits)
    (h : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []).var.1 = true) :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []).stk 1 = [] := by
  have hh := (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.success_flag input []).mp h
  cases hr : readNat input with
  | none => exact (hh hr).elim
  | some pair =>
    rcases pair with ⟨n, rest⟩
    rw [readNat_sound input n rest hr, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.halted_valid]
    rfl

theorem tag_success_stack (input : Bits)
    (h : (CheckedTag.result input).var.2.1 = true) :
    (CheckedTag.result input).stk 1 = [] ∧ (CheckedTag.result input).stk 2 = [] := by
  obtain ⟨tag, rest, hr, ht⟩ := (CheckedTag.result_success_iff input).mp h
  rw [readNat_sound input tag rest hr]
  simp only [CheckedTag.result, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.halted_valid, ↓reduceIte,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple_two, List.append_nil,
    PaidFixedGateDecoder.GateTag.result_canonical (⟨tag, ht⟩ : Fin 8),
    CheckedTag.tagFrame, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple_one, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple_zero]
  trivial

/-- Scalar budget monotonicity uses actual input lengths only. -/
private theorem input_square_le (width : Bits) {input : Bits} {H : ℕ} (h : input.length ≤ H) :
    (1 + input.length) ^ 2 ≤ (1 + width.length + H) ^ 2 :=
  Nat.pow_le_pow_left (by omega) 2

/-- The second field, actual range checks, and actual cleanup share one trace.
This intermediate statement also covers arbitrary binary width/first payloads. -/
theorem second_complete (width first input : Bits) (v : Local) (H : ℕ)
    (hf : first.length ≤ H) (hi : input.length ≤ H) :
    ∃ ticks last,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.read true .unary), v, data width input first []⟩ =
        some ⟨none, last, ready width (secondOutcome v.tagged.2.2.1 width first input).2⟩ ∧
      last.ok = (secondOutcome v.tagged.2.2.1 width first input).1 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        ⟨some (.read true .unary), v, data width input first []⟩ ≤
        1800 * (1 + width.length + H) ^ 2 := by
  let S := data width input first []
  let p := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []
  let S1 := parseFrame .second S p.stk
  let v1 := putNat v p.var
  let B := 1 + width.length + H
  have hone : 1 ≤ B ^ 2 := Nat.one_le_pow 2 _ (by dsimp [B]; omega)
  have hinput := input_square_le width hi
  have hfinish := input_square_le width (input := List.replicate H true) (H := H) (by simp)
  simp only [List.length_replicate] at hfinish
  have hpbound (k : Fin 3) : (p.stk k).length ≤ H := (nat_result_bound input k).trans hi
  have hheight : ∀ w, (S1 (.work w)).length ≤ H :=
    frame_height .second S p.stk H (data_height width input first [] H hf (by simp)) hpbound
  obtain ⟨tr, hr, hrc⟩ := nat_call true S v rfl rfl
  have er : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read true .unary), v, S⟩ ⟨some (.afterRead true), v1, S1⟩ (50 * B ^ 2) :=
    ⟨tr, hr, hrc.trans (Nat.mul_le_mul_left 50 hinput)⟩
  cases hp : p.var.1 with
  | false =>
    have hs : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some (.afterRead true), v1, S1⟩ =
        some ⟨some (.finish false), v1, S1⟩ := by
      simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux, v1, putNat, hp]
    have hsc : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1 ⟨some (.afterRead true), v1, S1⟩ = 1 := by
      simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, program, v1, putNat, hp]
    obtain ⟨tf, hfr, hfc⟩ := finish_call false S1 v1 H hheight
    have ef : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ (100 * B ^ 2) :=
      ⟨tf, hfr, hfc.trans (Nat.mul_le_mul_left 100 hfinish)⟩
    obtain ⟨ticks, hrun, hclock⟩ := (er.trans ⟨1, hs, hsc.le⟩).trans ef
    refine ⟨ticks, _, hrun, ?_, hclock.trans ?_⟩
    · change false = if p.var.1 then _ else false
      rw [hp]
      rfl
    · change _ ≤ 1800 * B ^ 2
      omega
  | true =>
    have hm := nat_success_stack input hp
    change p.stk 1 = [] at hm
    have he : S1 = data width (p.stk 0) first (p.stk 2) := by
      funext j
      cases j with
      | width => rfl
      | reader => rfl
      | work w => cases w <;> simp [S1, S, parseFrame, data, hm]
    let v2 := copyTag v1
    have hs : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some (.afterRead true), v1, S1⟩ =
        some ⟨some (.wire (.compare .first .start)), v2, S1⟩ := by
      simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux, v1, putNat, hp, v2]
    have hsc : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1 ⟨some (.afterRead true), v1, S1⟩ = 1 := by
      simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, program, v1, putNat, hp]
    obtain ⟨tw, hwr, hwc⟩ := wire_call S1 v2 rfl rfl rfl
    let v3 := putWire v2 (WireCheck.finalLocal v2.wires (S1 .width)
      (S1 (.work .first)) (S1 (.work .second)))
    have hwlen : 1 + (S1 .width).length + (S1 (.work .first)).length +
        (S1 (.work .second)).length ≤ 2 * B := by
      change 1 + width.length + first.length + (p.stk 2).length ≤ 2 * B
      have hh := hpbound 2
      dsimp [B]
      omega
    have hwpow := Nat.pow_le_pow_left hwlen 2
    have ew : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ ⟨some .afterWire, v3, S1⟩ (1600 * B ^ 2) :=
      ⟨tw, hwr, by nlinarith only [hwc, hwpow]⟩
    have hs2 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some .afterWire, v3, S1⟩ =
        some ⟨some (.finish v3.wires.valid), v3, S1⟩ := rfl
    have hsc2 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1 ⟨some .afterWire, v3, S1⟩ = 1 := rfl
    obtain ⟨tf, hfr, hfc⟩ := finish_call v3.wires.valid S1 v3 H hheight
    have ef : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ (100 * B ^ 2) :=
      ⟨tf, hfr, hfc.trans (Nat.mul_le_mul_left 100 hfinish)⟩
    obtain ⟨ticks, hrun, hclock⟩ :=
      (((er.trans ⟨1, hs, hsc.le⟩).trans ew).trans ⟨1, hs2, hsc2.le⟩).trans ef
    refine ⟨ticks, _, hrun, ?_, hclock.trans ?_⟩
    · change v3.wires.valid = if p.var.1 then _ else false
      rw [hp]
      rfl
    · change _ ≤ 1800 * B ^ 2
      omega

/-- Parse the first wire and then execute the second-field continuation. -/
theorem first_complete (width input : Bits) (v : Local) (H : ℕ) (hi : input.length ≤ H) :
    ∃ ticks last,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.read false .unary), v, ready width input⟩ =
        some ⟨none, last, ready width (firstOutcome v.tagged.2.2.1 width input).2⟩ ∧
      last.ok = (firstOutcome v.tagged.2.2.1 width input).1 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        ⟨some (.read false .unary), v, ready width input⟩ ≤
        1870 * (1 + width.length + H) ^ 2 := by
  let S := ready width input
  let p := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []
  let S1 := parseFrame .first S p.stk
  let v1 := putNat v p.var
  let B := 1 + width.length + H
  have hone : 1 ≤ B ^ 2 := Nat.one_le_pow 2 _ (by dsimp [B]; omega)
  have hinput := input_square_le width hi
  have hfinish := input_square_le width (input := List.replicate H true) (H := H) (by simp)
  simp only [List.length_replicate] at hfinish
  have hpbound (k : Fin 3) : (p.stk k).length ≤ H := (nat_result_bound input k).trans hi
  have hheight : ∀ w, (S1 (.work w)).length ≤ H :=
    frame_height .first S p.stk H (fun _ => by simp [S, ready]) hpbound
  obtain ⟨tr, hr, hrc⟩ := nat_call false S v rfl rfl
  have er : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read false .unary), v, S⟩ ⟨some (.afterRead false), v1, S1⟩ (50 * B ^ 2) :=
    ⟨tr, hr, hrc.trans (Nat.mul_le_mul_left 50 hinput)⟩
  cases hp : p.var.1 with
  | false =>
    have hs : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some (.afterRead false), v1, S1⟩ =
        some ⟨some (.finish false), v1, S1⟩ := by
      simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux, v1, putNat, hp]
    have hsc : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1 ⟨some (.afterRead false), v1, S1⟩ = 1 := by
      simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, program, v1, putNat, hp]
    obtain ⟨tf, hfr, hfc⟩ := finish_call false S1 v1 H hheight
    have ef : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ (100 * B ^ 2) :=
      ⟨tf, hfr, hfc.trans (Nat.mul_le_mul_left 100 hfinish)⟩
    obtain ⟨ticks, hrun, hclock⟩ := (er.trans ⟨1, hs, hsc.le⟩).trans ef
    have hout : firstOutcome v.tagged.2.2.1 width input = (false, p.stk 0) := by
      change (if p.var.1 then _ else _) = _
      rw [hp]
      rfl
    refine ⟨ticks, putIO {v1 with ok := false} none, ?_, ?_,
      hclock.trans (by change _ ≤ 1870 * B ^ 2; omega)⟩
    · simpa only [hout, S, S1, parseFrame, ready] using hrun
    · simp only [hout]
      rfl
  | true =>
    have hm := nat_success_stack input hp
    change p.stk 1 = [] at hm
    have he : S1 = data width (p.stk 0) (p.stk 2) [] := by
      funext j
      cases j with
      | width => rfl
      | reader => rfl
      | work w => cases w <;> simp [S1, S, parseFrame, ready, data, hm]
    have hs : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some (.afterRead false), v1, S1⟩ =
        some ⟨some (.read true .unary), v1, S1⟩ := by
      simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux, v1, putNat, hp]
    have hsc : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1 ⟨some (.afterRead false), v1, S1⟩ = 1 := by
      simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, program, v1, putNat, hp]
    obtain ⟨ts, last, hsr, hflag, hsrc⟩ := second_complete width (p.stk 2) (p.stk 0) v1 H
      (hpbound 2) (hpbound 0)
    rw [← he] at hsr hsrc
    have es : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ (1800 * B ^ 2) := ⟨ts, hsr, hsrc⟩
    obtain ⟨ticks, hrun, hclock⟩ := (er.trans ⟨1, hs, hsc.le⟩).trans es
    have hout : firstOutcome v.tagged.2.2.1 width input =
        secondOutcome v1.tagged.2.2.1 width (p.stk 2) (p.stk 0) := by
      change (if p.var.1 then _ else _) = _
      rw [hp]
      rfl
    refine ⟨ticks, last, ?_, ?_, hclock.trans (by change _ ≤ 1870 * B ^ 2; omega)⟩
    · simpa only [hout] using hrun
    · simpa only [hout] using hflag

/-- Every raw record executes the finite source program, including all bad
fields, then erases every work bank. No binary value appears in its budget. -/
theorem outcome_execution (width input : Bits) (v : Local) :
    ∃ ticks last,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.tag (.read .unary)), v, ready width input⟩ =
        some ⟨none, last, ready width (outcome width input).2⟩ ∧
      last.ok = (outcome width input).1 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        ⟨some (.tag (.read .unary)), v, ready width input⟩ ≤
        2000 * (1 + width.length + input.length) ^ 2 := by
  let S := ready width input
  let p := CheckedTag.result input
  let S1 := parseFrame .tagPayload S p.stk
  let v1 := putTag v p.var
  let B := 1 + width.length + input.length
  have hone : 1 ≤ B ^ 2 := Nat.one_le_pow 2 _ (by dsimp [B]; omega)
  have hinput := input_square_le width (le_refl input.length)
  have hpbound := tag_result_bound input
  have hheight : ∀ w, (S1 (.work w)).length ≤ input.length :=
    frame_height .tagPayload S p.stk input.length (fun _ => by simp [S, ready]) hpbound
  obtain ⟨tr, hr, hrc⟩ := tag_call S v rfl rfl
  have er : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.tag (.read .unary)), v, S⟩ ⟨some .afterTag, v1, S1⟩ (120 * B ^ 2) :=
    ⟨tr, hr, hrc.trans (Nat.mul_le_mul_left 120 hinput)⟩
  cases hp : p.var.2.1 with
  | false =>
    have hs : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some .afterTag, v1, S1⟩ =
        some ⟨some (.finish false), v1, S1⟩ := by
      simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux, v1, putTag, hp]
    have hsc : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1 ⟨some .afterTag, v1, S1⟩ = 1 := by
      simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, program, v1, putTag, hp]
    obtain ⟨tf, hfr, hfc⟩ := finish_call false S1 v1 input.length hheight
    have ef : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ (100 * B ^ 2) :=
      ⟨tf, hfr, hfc.trans (Nat.mul_le_mul_left 100 hinput)⟩
    obtain ⟨ticks, hrun, hclock⟩ := (er.trans ⟨1, hs, hsc.le⟩).trans ef
    have hout : outcome width input = (false, p.stk 0) := by
      change (if p.var.2.1 then _ else _) = _
      rw [hp]
      rfl
    refine ⟨ticks, putIO {v1 with ok := false} none, ?_, ?_,
      hclock.trans (by change _ ≤ 2000 * B ^ 2; omega)⟩
    · simpa only [hout, S, S1, parseFrame, ready] using hrun
    · simp only [hout]
      rfl
  | true =>
    obtain ⟨hm, ht⟩ := tag_success_stack input hp
    change p.stk 1 = [] at hm
    change p.stk 2 = [] at ht
    have he : S1 = ready width (p.stk 0) := by
      funext j
      cases j with
      | width => rfl
      | reader => rfl
      | work w => cases w <;> simp [S1, S, parseFrame, ready, hm, ht]
    have hs : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some .afterTag, v1, S1⟩ =
        some ⟨some (.read false .unary), v1, S1⟩ := by
      simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux, v1, putTag, hp]
    have hsc : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1 ⟨some .afterTag, v1, S1⟩ = 1 := by
      simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, program, v1, putTag, hp]
    obtain ⟨tf, last, hfr, hflag, hfc⟩ := first_complete width (p.stk 0) v1 input.length (hpbound 0)
    rw [← he] at hfr hfc
    have ef : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ (1870 * B ^ 2) := ⟨tf, hfr, hfc⟩
    obtain ⟨ticks, hrun, hclock⟩ := (er.trans ⟨1, hs, hsc.le⟩).trans ef
    have hout : outcome width input = firstOutcome v1.tagged.2.2.1 width (p.stk 0) := by
      change (if p.var.2.1 then _ else _) = _
      rw [hp]
      rfl
    refine ⟨ticks, last, ?_, ?_, hclock.trans (by change _ ≤ 2000 * B ^ 2; omega)⟩
    · simpa only [hout] using hrun
    · simpa only [hout] using hflag

/-! Exact connection to the unchanged record codec and gate legality. -/

theorem decodeRawGate_isSome (n tag first second : ℕ) :
    (decodeRawGate n (tag, first, second)).isSome = true ↔
      tag < 8 ∧ first < n ∧
        (if tag = 7 then second < n ∧ first ≠ second else second = 0) := by
  rcases tag with _ | _ | _ | _ | _ | _ | _ | _ | tag
  all_goals
    by_cases hf : first < n
    · by_cases hs : second < n <;> by_cases he : first = second <;> by_cases hz : second = 0 <;>
        simp_all [decodeRawGate, decodeOpcode]
    · simp [decodeRawGate, hf]

theorem nat_failure (input : Bits) (h : readNat input = none) :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input []).var.1 = false := by
  apply Bool.eq_false_iff.mpr
  intro hs
  exact (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.success_flag input []).mp hs h

theorem nat_parsed (input rest : Bits) (n : ℕ) (h : readNat input = some (n, rest)) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.haltedResult input [] =
      ⟨none, (true, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none), Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple rest [] n.bits.reverse⟩ := by
  rw [readNat_sound input n rest h, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.halted_valid, List.append_nil]

theorem tag_parsed (input rest : Bits) (tag : Fin 8)
    (h : readNat input = some (tag.val, rest)) :
    CheckedTag.result input =
      ⟨none, ((true, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField tag.val.bits none), (true, tag, none)),
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple rest [] []⟩ := by
  rw [readNat_sound input tag.val rest h]
  simp only [CheckedTag.result, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.halted_valid, ↓reduceIte,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple_zero, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple_one, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple_two, List.append_nil,
    PaidFixedGateDecoder.GateTag.result_canonical, CheckedTag.tagFrame,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack]

theorem tag_failure (input : Bits)
    (h : ¬ ∃ tag rest, readNat input = some (tag, rest) ∧ tag < 8) :
    (CheckedTag.result input).var.2.1 = false :=
  Bool.eq_false_iff.mpr (fun hs => h ((CheckedTag.result_success_iff input).mp hs))

theorem validatedSuffix_invalid_tag (n tag : ℕ) (input rest : Bits)
    (hr : readNat input = some (tag, rest)) (ht : ¬ tag < 8) :
    validatedSuffix n input = none := by
  cases h1 : readNat rest with
  | none => simp [validatedSuffix, rawGateCodec, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.PrefixCodec.prod, natCodec, hr, h1]
  | some pair =>
    rcases pair with ⟨first, rest2⟩
    cases h2 : readNat rest2 with
    | none => simp [validatedSuffix, rawGateCodec, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.PrefixCodec.prod, natCodec, hr, h1, h2]
    | some pair =>
      rcases pair with ⟨second, rest3⟩
      have hd : (decodeRawGate n (tag, first, second)).isSome = false :=
        Bool.eq_false_iff.mpr (fun hs => ht ((decodeRawGate_isSome n tag first second).mp hs).1)
      simp [validatedSuffix, rawGateCodec, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.PrefixCodec.prod, natCodec, hr, h1, h2, hd]

/-- The whole Option observation is exact, so an incorrect suffix cannot
make both sides of an acceptance equivalence vacuously false. -/
theorem outcome_observation (n : ℕ) (input : Bits) :
    (if (outcome n.bits.reverse input).1 then some (outcome n.bits.reverse input).2 else none) =
      validatedSuffix n input := by
  cases hr : readNat input with
  | none =>
    have hp := tag_failure input (by simp [hr])
    simp [outcome, hp, validatedSuffix, rawGateCodec, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.PrefixCodec.prod, natCodec, hr]
  | some pair =>
    rcases pair with ⟨tag, rest⟩
    by_cases ht : tag < 8
    · have hp := tag_parsed input rest (⟨tag, ht⟩ : Fin 8) hr
      simp only [outcome, hp, ↓reduceIte, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple_zero]
      cases h1 : readNat rest with
      | none =>
        have hp1 := nat_failure rest h1
        simp [firstOutcome, hp1, validatedSuffix, rawGateCodec, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.PrefixCodec.prod, natCodec, hr, h1]
      | some pair =>
        rcases pair with ⟨first, rest2⟩
        have hp1 := nat_parsed rest rest2 first h1
        simp only [firstOutcome, hp1, ↓reduceIte, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple_zero, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple_two]
        cases h2 : readNat rest2 with
        | none =>
          have hp2 := nat_failure rest2 h2
          simp [secondOutcome, hp2, validatedSuffix, rawGateCodec, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.PrefixCodec.prod, natCodec, hr, h1, h2]
        | some pair =>
          rcases pair with ⟨second, rest3⟩
          have hp2 := nat_parsed rest2 rest3 second h2
          have he : WireCheck.validBits ⟨tag, ht⟩ n.bits.reverse first.bits.reverse second.bits.reverse =
              (decodeRawGate n (tag, first, second)).isSome := by
            apply Bool.eq_iff_iff.mpr
            rw [WireCheck.validBits_canonical, decodeRawGate_isSome]
            simp only [ht, true_and]
          simp [secondOutcome, hp2, he, validatedSuffix, rawGateCodec, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.PrefixCodec.prod,
            natCodec, hr, h1, h2]
    · have hp := tag_failure input (by simpa [hr] using ht)
      rw [validatedSuffix_invalid_tag n tag input rest hr ht]
      simp [outcome, hp]

/-- One real finite-program execution validates exactly one original encoded
gate record, returns its exact accepted suffix, and clears all seven work
banks. It covers every malformed input with a bit-length polynomial budget.
The width is a binary input string; producing it is the enclosing caller's
separately paid obligation. This theorem is not the whole decoder contract. -/
theorem complete (n : ℕ) (input : Bits) (v : Local) :
    ∃ ticks last,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.tag (.read .unary)), v, ready n.bits.reverse input⟩ = some last ∧
      last.l = none ∧
      last.stk .width = n.bits.reverse ∧
      (∀ bank, last.stk (.work bank) = []) ∧
      observedSuffix last = validatedSuffix n input ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        ⟨some (.tag (.read .unary)), v, ready n.bits.reverse input⟩ ≤
        2000 * (1 + n.bits.length + input.length) ^ 2 := by
  obtain ⟨ticks, value, hr, hok, hc⟩ := outcome_execution n.bits.reverse input v
  refine ⟨ticks, _, hr, rfl, rfl, fun _ => rfl, ?_, ?_⟩
  · change (if value.ok then some (outcome n.bits.reverse input).2 else none) = _
    rw [hok]
    exact outcome_observation n input
  · simpa only [List.length_reverse] using hc

/-- Independent complete acceptance language, with no output-suffix premise. -/
theorem validatedSuffix_isSome (n : ℕ) (input : Bits) :
    (validatedSuffix n input).isSome = true ↔
      ∃ record rest, rawGateCodec.parse input = some (record, rest) ∧
        (decodeRawGate n record).isSome = true := by
  cases hr : rawGateCodec.parse input with
  | none => simp [validatedSuffix, hr]
  | some pair =>
    rcases pair with ⟨record, rest⟩
    cases hd : (decodeRawGate n record).isSome <;> simp [validatedSuffix, hr, hd]

/-- Every accepted record consumes at least three actual input characters. -/
theorem accepted_suffix_progress (n : ℕ) (input rest : Bits)
    (h : validatedSuffix n input = some rest) : rest.length + 3 ≤ input.length := by
  cases hp : rawGateCodec.parse input with
  | none => simp [validatedSuffix, hp] at h
  | some pair =>
    rcases pair with ⟨record, tail⟩
    cases hd : (decodeRawGate n record).isSome with
    | false => simp [validatedSuffix, hp, hd] at h
    | true =>
      have he : tail = rest := by simpa [validatedSuffix, hp, hd] using h
      subst tail
      rw [rawGateCodec.sound input record rest hp, List.length_append]
      have hl := PaidFixedGateDecoder.rawGateCodec_length record
      omega

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedGateRecordParser
