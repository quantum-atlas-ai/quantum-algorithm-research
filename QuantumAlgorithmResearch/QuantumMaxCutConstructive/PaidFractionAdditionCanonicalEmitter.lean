import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNatFieldEmitCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Re-emit the four terminal stack fields as one canonical tape.

The two numerator fields arrive as reversed `natBits` stacks.  Two transfer
stages reverse each one back into the output accumulator; the two denominator
payloads are emitted by the paid Nat-field emitter.  This file is the finite
consumer for the terminal four-field stack ABI, independent of the outer
producer/reader shell.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionCanonicalEmitter
open PaidNatFieldEmitCore

inductive Slot where
  | leftRaw | rightRaw | den1 | den2 | temp | output
  deriving DecidableEq, Fintype

inductive Label where
  | transfer (s : Fin 4) (l : Fin 1)
  | emit (f : Fin 2) (l : PaidNatFieldEmitCore.Label)
  | done
  deriving DecidableEq, Fintype

instance : Inhabited Label := ⟨.transfer 0 0⟩
abbrev Local := PaidNatFieldEmitCore.Local × Option Bool
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local

def transferSource : Fin 4 → Slot
  | 0 => .leftRaw | 1 => .temp | 2 => .rightRaw | _ => .temp

def transferDest : Fin 4 → Slot
  | 0 => .temp | 1 => .output | 2 => .temp | _ => .output

def transferCode (s : Fin 4) : Fin 2 → Slot
  | 0 => transferSource s | _ => transferDest s

def nextTransfer (s : Fin 4) : Label :=
  if h : s.val + 1 < 4 then .transfer ⟨s.val + 1, h⟩ 0
  else .emit 0 (PaidNatFieldEmitCore.Label.emit Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label.count)

def emitCode (f : Fin 2) : PaidNatFieldEmitCore.Slot → Slot
  | .arg => if f = 0 then .den1 else .den2
  | .temp => .temp
  | .output => .output

def nextEmit (f : Fin 2) : Label :=
  if f = 0 then .emit 1 (PaidNatFieldEmitCore.Label.emit Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label.count) else .done

def getEmit (v : Local) := v.1
def putEmit (v : Local) (x : PaidNatFieldEmitCore.Local) : Local := (x, v.2)
def getTransfer (v : Local) := v.2
def putTransfer (v : Local) (x : Option Bool) : Local := (v.1, x)

def state (leftRaw rightRaw den1 den2 temp output : Bits) : Slot → Bits
  | .leftRaw => leftRaw | .rightRaw => rightRaw | .den1 => den1
  | .den2 => den2 | .temp => temp | .output => output

def canonicalOutput (a b c d : ℕ) : Bits :=
  (natBits a ++ (natBits b ++ (natBits c ++ natBits d))).reverse

def inputState (a b c d : ℕ) : Slot → Bits :=
  state (natBits a).reverse (natBits b).reverse c.bits d.bits [] []

def outputState (a b c d : ℕ) : Slot → Bits :=
  state [] [] [] [] [] (canonicalOutput a b c d)

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .transfer s l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (transferCode s)
      (fun k => .transfer s k) (nextTransfer s)
      getTransfer putTransfer (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .emit f l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (emitCode f)
      (fun k => .emit f k) (nextEmit f)
      getEmit putEmit (PaidNatFieldEmitCore.program l)
  | .done => .load (fun _ => default) .halt

private theorem transferCode_inj (s : Fin 4) :
    Function.Injective (transferCode s) := by
  intro x y h
  fin_cases s <;> fin_cases x <;> fin_cases y <;>
    simp [transferCode, transferSource, transferDest] at h ⊢

private theorem emitCode_inj (f : Fin 2) :
    Function.Injective (emitCode f) := by
  intro x y h
  fin_cases f <;> cases x <;> cases y <;>
    simp [emitCode] at h ⊢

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

private theorem transferLift (s : Fin 4) (v : Local) (S T : Slot → Bits)
    (input output : Bits) (last : Option Bool) (budget : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram
      ⟨some 0, getTransfer v, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair input output⟩
      ⟨none, last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] (input.reverse ++ output)⟩ budget)
    (hS : ∀ k, S (transferCode s k) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair input output k)
    (hT : ∀ k, T (transferCode s k) =
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] (input.reverse ++ output) k)
    (ho : ∀ j, (∀ k, transferCode s k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.transfer s 0), v, S⟩
      ⟨some (nextTransfer s), putTransfer v last, T⟩ budget := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hn, hnc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution (transferCode s)
    (fun l : Fin 1 => Label.transfer s l) (nextTransfer s)
    getTransfer putTransfer
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (transferCode s) S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at (transferCode s) S data
      (transferCode_inj s) k)
    (fun data k b => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update (transferCode s) S data
      (transferCode_inj s) k b)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram
      QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionCanonicalEmitter.program
      (fun _ => rfl) v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same (transferCode s) S
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair input output) (transferCode_inj s) hS
  have hf := frame_eq (transferCode s) (transferCode_inj s) S T
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] (input.reverse ++ output)) hT ho
  have hs : putTransfer v (getTransfer v) = v := by
    rfl
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some,
      Option.map_none, Option.getD_none, hs, hi, hf] using hn
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi]
      using hnc.trans_le hc

private theorem emitLift (f : Fin 2) (v : Local) (S T : Slot → Bits)
    (n : ℕ) (output : Bits) (last : PaidNatFieldEmitCore.Local) (budget : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidNatFieldEmitCore.program
      ⟨some (PaidNatFieldEmitCore.Label.emit Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label.count), getEmit v,
        PaidNatFieldEmitCore.state n.bits [] output⟩
      ⟨none, last,
        PaidNatFieldEmitCore.state [] [] ((natBits n).reverse ++ output)⟩ budget)
    (hS : ∀ k, S (emitCode f k) =
      PaidNatFieldEmitCore.state n.bits [] output k)
    (hT : ∀ k, T (emitCode f k) =
      PaidNatFieldEmitCore.state [] [] ((natBits n).reverse ++ output) k)
    (ho : ∀ j, (∀ k, emitCode f k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (Label.emit f (PaidNatFieldEmitCore.Label.emit Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label.count)), v, S⟩
      ⟨some (nextEmit f), putEmit v last, T⟩ budget := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hn, hnc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution (emitCode f)
    (fun l => Label.emit f l) (nextEmit f) getEmit putEmit
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (emitCode f) S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at (emitCode f) S data
      (emitCode_inj f) k)
    (fun data k b => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update (emitCode f) S data
      (emitCode_inj f) k b)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    PaidNatFieldEmitCore.program
      QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionCanonicalEmitter.program
      (fun _ => rfl) v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same (emitCode f) S
    (PaidNatFieldEmitCore.state n.bits [] output) (emitCode_inj f) hS
  have hf := frame_eq (emitCode f) (emitCode_inj f) S T
    (PaidNatFieldEmitCore.state [] [] ((natBits n).reverse ++ output)) hT ho
  have hs : putEmit v (getEmit v) = v := by
    rfl
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some,
      Option.map_none, Option.getD_none, hs, hi, hf] using hn
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi]
      using hnc.trans_le hc

private theorem done_step (S : Slot → Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, v, S⟩
      ⟨none, default, S⟩ 1 := ⟨1, rfl, le_rfl⟩

def canonicalBudget (a b c d : ℕ) : ℕ :=
  let oa : Bits := (natBits a).reverse
  let ob : Bits := (natBits b).reverse
  let o8 : Bits := (natBits c).reverse ++ (ob ++ oa)
  ((oa.length * (2 * oa.length + 5) + 3) +
      (oa.reverse.length * (2 * oa.reverse.length + 5) + 3) +
      (ob.length * (2 * ob.length + 5) + 3) +
      (ob.reverse.length * (2 * (ob.reverse.length + oa.length) + 5) + 3)) +
      ((100 * (1 + c.bits.length + (ob ++ oa).length) ^ 2 +
          c.bits.length ^ 2 + 3 * c.bits.length + 4) +
        (100 * (1 + d.bits.length + o8.length) ^ 2 +
          d.bits.length ^ 2 + 3 * d.bits.length + 4)) + 1

theorem source_exec_witness (a b c d : ℕ) :
    ∃ budget, budget = canonicalBudget a b c d ∧ Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.transfer 0 0), default, inputState a b c d⟩
      ⟨none, default, outputState a b c d⟩ budget := by
  let oa : Bits := (natBits a).reverse
  let ob : Bits := (natBits b).reverse
  let od1 : Bits := (natBits c).reverse
  let od2 : Bits := (natBits d).reverse
  let o6 : Bits := ob ++ oa
  let o8 : Bits := od1 ++ o6
  let o10 : Bits := od2 ++ o8
  let S0 := state oa ob c.bits d.bits [] []
  let S1 := state [] ob c.bits d.bits oa.reverse []
  let S2 := state [] ob c.bits d.bits [] oa
  let S3 := state [] [] c.bits d.bits ob.reverse oa
  let S4 := state [] [] c.bits d.bits [] o6
  let S5 := state [] [] [] d.bits [] o8
  let S6 := state [] [] [] d.bits [] o8
  let S7 := state [] [] [] d.bits [] o6
  let S8 := state [] [] [] d.bits [] o8
  let S9 := state [] [] [] [] [] o10
  let v0 : Local := default
  let v1 := putTransfer v0 none
  let v2 := putTransfer v1 none
  let v3 := putTransfer v2 none
  let v4 := putTransfer v3 none
  let v5 := putEmit v4 default
  let v6 := putEmit v5 default
  have t0 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram
      ⟨some 0, getTransfer v0, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair oa []⟩
      ⟨none, none, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] (oa.reverse ++ [])⟩
      (oa.length * (2 * oa.length + 5) + 3) := by
    exact ⟨oa.length + 1, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run oa [] (getTransfer v0),
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock oa [] (getTransfer v0)).le⟩
  have e0 := transferLift 0 v0 S0 S1 oa [] none
    (oa.length * (2 * oa.length + 5) + 3) t0
    (by intro k; fin_cases k <;> simp [S0, S1, state, transferCode,
      transferSource, transferDest, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair])
    (by intro k; fin_cases k <;> simp [S0, S1, state, transferCode,
      transferSource, transferDest, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair])
    (by intro j hj; cases j <;> simp [S0, S1, state, transferCode,
      transferSource, transferDest, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair] at hj ⊢)
  have t1 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram
      ⟨some 0, getTransfer v1, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair oa.reverse []⟩
      ⟨none, none, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] (oa.reverse.reverse ++ [])⟩
      (oa.reverse.length * (2 * oa.reverse.length + 5) + 3) := by
    exact ⟨oa.reverse.length + 1,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run oa.reverse [] (getTransfer v1),
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock oa.reverse [] (getTransfer v1)).le⟩
  have e1 := transferLift 1 v1 S1 S2 oa.reverse [] none
    (oa.reverse.length * (2 * oa.reverse.length + 5) + 3) t1
    (by intro k; fin_cases k <;> simp [S1, S2, state, transferCode,
      transferSource, transferDest, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair])
    (by intro k; fin_cases k <;> simp [S1, S2, state, transferCode,
      transferSource, transferDest, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair])
    (by intro j hj; cases j <;> simp [S1, S2, state, transferCode,
      transferSource, transferDest, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair] at hj ⊢)
  have t2 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram
      ⟨some 0, getTransfer v2, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair ob []⟩
      ⟨none, none, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] (ob.reverse ++ [])⟩
      (ob.length * (2 * ob.length + 5) + 3) := by
    exact ⟨ob.length + 1, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run ob [] (getTransfer v2),
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock ob [] (getTransfer v2)).le⟩
  have e2 := transferLift 2 v2 S2 S3 ob [] none
    (ob.length * (2 * ob.length + 5) + 3) t2
    (by intro k; fin_cases k <;> simp [S2, S3, state, transferCode,
      transferSource, transferDest, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair])
    (by intro k; fin_cases k <;> simp [S2, S3, state, transferCode,
      transferSource, transferDest, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair])
    (by intro j hj; cases j <;> simp [S2, S3, state, transferCode,
      transferSource, transferDest, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair] at hj ⊢)
  have t3 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram
      ⟨some 0, getTransfer v3, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair ob.reverse oa⟩
      ⟨none, none, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] (ob.reverse.reverse ++ oa)⟩
      (ob.reverse.length * (2 * (ob.reverse.length + oa.length) + 5) + 3) := by
    exact ⟨ob.reverse.length + 1,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run ob.reverse oa (getTransfer v3),
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock ob.reverse oa (getTransfer v3)).le⟩
  have e3 := transferLift 3 v3 S3 S4 ob.reverse oa none
    (ob.reverse.length * (2 * (ob.reverse.length + oa.length) + 5) + 3) t3
    (by intro k; fin_cases k <;> simp [S3, S4, o6, state, transferCode,
      transferSource, transferDest, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair])
    (by intro k; fin_cases k <;> simp [S3, S4, o6, state, transferCode,
      transferSource, transferDest, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair])
    (by intro j hj; cases j <;> simp [S3, S4, state, transferCode,
      transferSource, transferDest, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair] at hj ⊢)
  have e4 := emitLift 0 v4 S4 S5 c (ob ++ oa) default
    (100 * (1 + c.bits.length + (ob ++ oa).length) ^ 2 +
      c.bits.length ^ 2 + 3 * c.bits.length + 4)
    (PaidNatFieldEmitCore.source_exec_append c (ob ++ oa))
    (by intro k; cases k <;> simp [emitCode, S4, o6, od1, ob, oa,
      PaidNatFieldEmitCore.state, state])
    (by intro k; cases k <;> simp [emitCode, S5, o8, od1, o6, ob, oa,
      PaidNatFieldEmitCore.state, state])
    (by
      intro j hj
      cases j with
      | leftRaw | rightRaw | den2 => rfl
      | den1 => exact (hj .arg rfl).elim
      | temp => exact (hj .temp rfl).elim
      | output => exact (hj .output rfl).elim)
  have e5 := emitLift 1 v5 S5 S9 d o8 default
    (100 * (1 + d.bits.length + o8.length) ^ 2 +
      d.bits.length ^ 2 + 3 * d.bits.length + 4)
    (PaidNatFieldEmitCore.source_exec_append d o8)
    (by intro k; cases k <;> simp [emitCode, S5, o8, od1, o6, ob, oa,
      PaidNatFieldEmitCore.state, state])
    (by intro k; cases k <;> simp [emitCode, S9, o10, od2, o8,
      PaidNatFieldEmitCore.state, state])
    (by
      intro j hj
      cases j with
      | leftRaw | rightRaw | den1 => rfl
      | den2 => exact (hj .arg rfl).elim
      | temp => exact (hj .temp rfl).elim
      | output => exact (hj .output rfl).elim)
  have hall := ((((e0.trans e1).trans e2).trans e3).trans (e4.trans e5)).trans
    (done_step S9 (putEmit v5 default))
  let B : ℕ :=
    ((oa.length * (2 * oa.length + 5) + 3) +
      (oa.reverse.length * (2 * oa.reverse.length + 5) + 3) +
      (ob.length * (2 * ob.length + 5) + 3) +
      (ob.reverse.length * (2 * (ob.reverse.length + oa.length) + 5) + 3)) +
      ((100 * (1 + c.bits.length + (ob ++ oa).length) ^ 2 +
          c.bits.length ^ 2 + 3 * c.bits.length + 4) +
        (100 * (1 + d.bits.length + o8.length) ^ 2 +
          d.bits.length ^ 2 + 3 * d.bits.length + 4)) + 1
  rcases hall with ⟨ticks, hr, hc⟩
  refine ⟨B, ?_, ⟨ticks, ?_, ?_⟩⟩
  · rfl
  · simpa [inputState, outputState, canonicalOutput, S0, S9, oa, ob, od1,
      od2, o6, o8, o10, v0, v1, v2, v3, v4, v5, v6, state] using hr
  · simpa [B, oa, ob, o6, o8, v0, v1, v2, v3, v4, v5, v6, putTransfer, putEmit,
      inputState, Nat.add_assoc] using hc

theorem source_exec_budget (a b c d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.transfer 0 0), default, inputState a b c d⟩
      ⟨none, default, outputState a b c d⟩ (canonicalBudget a b c d) := by
  obtain ⟨budget, hbudget, hexec⟩ := source_exec_witness a b c d
  simpa [hbudget] using hexec

theorem source_exec (a b c d : ℕ) :
    ∃ budget, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.transfer 0 0), default, inputState a b c d⟩
      ⟨none, default, outputState a b c d⟩ budget :=
  ⟨canonicalBudget a b c d, source_exec_budget a b c d⟩

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionCanonicalEmitter
