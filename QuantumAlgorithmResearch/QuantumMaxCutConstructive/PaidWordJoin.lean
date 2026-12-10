import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.CanonicalNatAddition
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CountedTake
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Preparation
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! A finite-control candidate for joining two actual counted words. The outer
frame delimits the complete left word. Correct execution and cost are separate
proof obligations; this module does not yet assert them. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin

set_option backward.isDefEq.respectTransparency false in
inductive Bank where
 | raw | reader | markers | payload | counter | takeTemp | segment | suffix
 | header | left | right | temp | output
 deriving DecidableEq, Fintype

set_option backward.isDefEq.respectTransparency false in
inductive Slot where
 | bank (b : Bank) | call (s : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
 deriving DecidableEq, Fintype

set_option backward.isDefEq.respectTransparency false in
inductive Move where
 | start | counter | suffix | leftWord | leftPayload | rightWord | rightPayload
 | leftPrepare | leftEmit | rightPrepare | rightEmit
 deriving DecidableEq, Fintype

inductive Label (q : ℕ) where
 | move (stage : Move) (l : Fin 1)
 | outer (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.Label) | take (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CountedTake.Label)
 | read (second : Bool) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label)
 | drain (second : Bool) (l : Fin 1)
 | call (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label q) | reset (next : Move) | done
 deriving DecidableEq, Fintype
instance (q : ℕ) : Inhabited (Label q) := ⟨.move .start 0⟩

abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.Local × Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CountedTake.Local × Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local ×
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local × Symbol
abbrev Config (q : ℕ) := TM2.Cfg (fun _ : Slot => Bool) (Label q) Local
abbrev rawSlot : Slot := .bank .raw
abbrev outputSlot : Slot := .bank .output

def input (m : ℕ) (p : Bits) (n : ℕ) (q : Bits) : Bits :=
  framed (natBits m ++ p) ++ (natBits n ++ q)
def output (m : ℕ) (p : Bits) (n : ℕ) (q : Bits) : Bits := natBits (m+n) ++ p ++ q

def getOuter (v : Local) := v.1
def putOuter (v : Local) (x : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.Local) : Local := (x,v.2)
def getTake (v : Local) := v.2.1
def putTake (v : Local) (x : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CountedTake.Local) : Local := (v.1,x,v.2.2)
def getRead (v : Local) := v.2.2.1
def putRead (v : Local) (x : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local := (v.1,v.2.1,x,v.2.2.2)
def getCall (v : Local) := v.2.2.2.1
def putCall (v : Local) (x : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,v.2.1,v.2.2.1,x,v.2.2.2.2)
def getIO (v : Local) := v.2.2.2.2
def putIO (v : Local) (x : Symbol) : Local := (v.1,v.2.1,v.2.2.1,v.2.2.2.1,x)

def moveBanks : Move → Bank × Bank
 | .start => (.raw,.reader) | .counter => (.payload,.counter)
 | .suffix => (.reader,.suffix) | .leftWord => (.segment,.reader)
 | .leftPayload => (.reader,.left) | .rightWord => (.suffix,.reader)
 | .rightPayload => (.reader,.right) | .leftPrepare => (.left,.temp)
 | .leftEmit => (.temp,.output) | .rightPrepare => (.right,.temp)
 | .rightEmit => (.temp,.output)
def moveCode (s : Move) : Fin 2 → Slot
 | 0 => .bank (moveBanks s).1 | _ => .bank (moveBanks s).2
def outerCode : Fin 3 → Slot
 | 0 => .bank .reader | 1 => .bank .markers | _ => .bank .payload
def takeCode : Fin 4 → Slot
 | 0 => .bank .counter | 1 => .bank .takeTemp | 2 => .bank .reader | _ => .bank .segment
def readCode : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Slot
 | .reader => .bank .reader | .markers => .bank .markers | .payload => .bank .payload
 | .value => .bank .counter | .temporary => .bank .temp | .output => .bank .header
def callCode : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot → Slot
 | .raw => .bank .header | .output => .bank .output | s => .call s

def afterMove {q : ℕ} : Move → Label q
 | .start => .outer .unary | .counter => .take (.counter .borrow)
 | .suffix => .move .leftWord 0 | .leftWord => .read false (.read .unary)
 | .leftPayload => .move .rightWord 0 | .rightWord => .read true (.read .unary)
 | .rightPayload => .call default | .leftPrepare => .move .leftEmit 0
 | .leftEmit => .move .rightPrepare 0 | .rightPrepare => .move .rightEmit 0
 | .rightEmit => .done

def program {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1))) :
    Label q → TM2.Stmt (fun _ : Slot => Bool) (Label q) Local
 | .move stage l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (moveCode stage) (Label.move stage) (afterMove stage)
     getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .outer l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt outerCode Label.outer (.reset .counter)
     getOuter putOuter (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.program l)
 | .take l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt takeCode Label.take (.reset .suffix)
     getTake putTake (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CountedTake.program l)
 | .read second l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt readCode (Label.read second) (.drain second 0)
     getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
 | .drain second l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => .bank .counter)
     (Label.drain second) (.reset (if second then .rightPayload else .leftPayload))
     getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
 | .call l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt callCode Label.call (.reset .leftPrepare)
     getCall putCall (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M l)
 | .reset next => .load (fun _ => default) (.goto (fun _ => .move next 0))
 | .done => .load (fun _ => default) .halt

def initial {q : ℕ} (m : ℕ) (p : Bits) (n : ℕ) (r : Bits) : Config q :=
  TM2.init rawSlot (input m p n r).reverse
def finalState (m : ℕ) (p : Bits) (n : ℕ) (r : Bits) : Slot → Bits :=
  Function.update (fun _ => []) outputSlot (output m p n r).reverse

theorem moveCode_injective (stage : Move) : Function.Injective (moveCode stage) := by
  cases stage <;> intro i j h <;> fin_cases i <;> fin_cases j <;>
    simp_all [moveCode, moveBanks]

theorem takeCode_injective : Function.Injective takeCode := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [takeCode]

/-- One physically executed transfer, including a nonempty destination.
The untouched banks are retained by `StackCall.frame`. -/
theorem move_execution {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
    (stage : Move) (v : Local) (saved : Slot → Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.move stage 0),v,saved⟩
      ⟨some (afterMove stage),putIO v none,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (moveCode stage) saved
          (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] ((saved (moveCode stage 0)).reverse ++ saved (moveCode stage 1)))⟩
      ((saved (moveCode stage 0)).length *
        (2 * ((saved (moveCode stage 0)).length + (saved (moveCode stage 1)).length) + 5) + 3) := by
  let code := moveCode stage
  let a := saved (code 0)
  let b := saved (code 1)
  have hi : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code saved (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair a b) = saved := by
    apply Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code saved _ (moveCode_injective stage)
    intro k
    fin_cases k <;> rfl
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run a b (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock a b (getIO v)
  obtain ⟨hR,hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code (Label.move stage) (afterMove stage) getIO putIO
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code saved)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code saved data (moveCode_injective stage) k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code saved data (moveCode_injective stage) k bits)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (program M)
    (fun _ => rfl) v (a.length+1) _ _ hr
  refine ⟨a.length+1, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, show putIO v (getIO v) = v by cases v with | mk x y => cases y with | mk x y => cases y with | mk x y => cases y with | mk x y => rfl, hi] using hR
  · have he : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (program M) (a.length+1)
        ⟨some (.move stage 0),v,saved⟩ = a.length * (2*(a.length+b.length)+5)+3 := by
      simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some,
        show putIO v (getIO v) = v by cases v with | mk x y => cases y with | mk x y => cases y with | mk x y => cases y with | mk x y => rfl, hi, hc] using hC
    exact he.le

/-- Split a literal prefix from the remaining reader, writing it in reverse
on the actual segment stack. The length is read from the actual binary
counter; this theorem does not claim rejection for short malformed inputs. -/
theorem take_execution {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
    (v : Local) (saved : Slot → Bits) (bits tail : Bits)
    (hcounter : binaryValue (saved (.bank .counter)) = bits.length)
    (htemp : saved (.bank .takeTemp) = [])
    (hreader : saved (.bank .reader) = bits ++ tail) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.take (.counter .borrow)),v,saved⟩
      ⟨some (.reset .suffix),putTake v ((false,none),none),
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame takeCode saved
          (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Preparation.quad [] [] tail (bits.reverse ++ saved (.bank .segment)))⟩
      (150 * (bits.length+1) *
        (1 + (saved (.bank .counter)).length + (bits++tail).length +
          (saved (.bank .segment)).length + bits.length)^2) := by
  let counter := saved (.bank .counter)
  let out := saved (.bank .segment)
  have hi : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame takeCode saved (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Preparation.quad counter [] (bits++tail) out) = saved := by
    apply Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same takeCode saved _ takeCode_injective
    intro k
    fin_cases k <;> simp [takeCode, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Preparation.quad, counter, out, htemp, hreader]
  obtain ⟨ticks,hr,hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CountedTake.complete_prefix bits tail out counter (getTake v) hcounter
  obtain ⟨hR,hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution takeCode Label.take (.reset .suffix) getTake putTake
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame takeCode saved)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at takeCode saved data takeCode_injective k)
    (fun data k x => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update takeCode saved data takeCode_injective k x)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CountedTake.program (program M)
    (fun _ => rfl) v ticks _ _ hr
  have hv : putTake v (getTake v) = v := by
    cases v with | mk x y => cases y with | mk x y => rfl
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hv, hi] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hv, hi] using hC.trans_le hc

def drainFrame (saved : Slot → Bits) (S : Fin 1 → Bits) : Slot → Bits :=
  Function.update saved (.bank .counter) (S 0)

theorem drain_execution {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
    (second : Bool) (v : Local) (saved : Slot → Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.drain second 0),v,saved⟩
      ⟨some (.reset (if second then .rightPayload else .leftPayload)),putIO v none,
        Function.update saved (.bank .counter) []⟩
      ((saved (.bank .counter)).length^2 + 3*(saved (.bank .counter)).length+3) := by
  have hD := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run (saved (.bank .counter)) (getIO v)
  obtain ⟨hR,hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution (fun _ : Fin 1 => .bank .counter)
    (Label.drain second) (.reset (if second then .rightPayload else .leftPayload)) getIO putIO
    (drainFrame saved)
    (by intro S k; fin_cases k; simp [drainFrame])
    (by intro S k bits; fin_cases k; simp [drainFrame])
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (program M)
    (fun _ => rfl) v ((saved (.bank .counter)).length+1) _ _ hD
  have hi : drainFrame saved (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack (saved (.bank .counter))) = saved := by
    simp [drainFrame, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack]
  have hv : putIO v (getIO v) = v := by
    cases v with | mk x y => cases y with | mk x y => cases y with | mk x y => cases y with | mk x y => rfl
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
    Option.getD_none, hi, hv] at hR hC
  refine ⟨(saved (.bank .counter)).length+1, ?_, ?_⟩
  · simpa [drainFrame, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack] using hR
  · exact (hC.trans (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock (saved (.bank .counter)) (getIO v))).le

theorem reset_execution {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
    (next : Move) (v : Local) (saved : Slot → Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.reset next),v,saved⟩
      ⟨some (.move next 0),default,saved⟩ 1 := by
  refine ⟨1, ?_, ?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]

theorem done_execution {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
    (v : Local) (saved : Slot → Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some .done,v,saved⟩ ⟨none,default,saved⟩ 1 := by
  refine ⟨1, ?_, ?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin
