import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinTerm
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! A physical frontend for the complete Machin state step.

The sole raw input contains a framed counter/sign block and the original
accumulator codec.  The block is actually extracted and copied; a tape pop
removes the copied sign, whose complement is pushed on a separate stack.
Only the four output banks survive, with all local registers reset.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinStateFrontend

inductive Slot where
  | raw | work (k : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Slot) | term | copied | counters | accumulator | sign
  deriving DecidableEq, Fintype
inductive Label where
  | start (l : Fin 1) | extract (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Label) | reset
  | copy (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label) | reverse (l : Fin 1) | sign
  | transfer (l : Fin 1) | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Local × Symbol
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev termSlot : Slot := .term
abbrev counterSlot : Slot := .counters
abbrev accumulatorSlot : Slot := .accumulator
abbrev signSlot : Slot := .sign

def getExtract (v : Local) := v.1
def putExtract (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Local) : Local := (w, v.2)
def getIO (v : Local) := v.2
def putIO (v : Local) (w : Symbol) : Local := (v.1, w)
def startCode : Fin 2 → Slot | 0 => .raw | _ => .work .reader
def extractCode : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Slot → Slot | .output => .term | k => .work k
def copyCode : Fin 3 → Slot | 0 => .term | 1 => .work .temporary | _ => .copied
def reverseCode : Fin 2 → Slot | 0 => .copied | _ => .counters
def transferCode : Fin 2 → Slot | 0 => .work .reader | _ => .accumulator
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .start l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.extract default)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .extract l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt extractCode Label.extract .reset
      getExtract putExtract (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.program l)
  | .reset => .load (fun _ => default) (.goto (fun _ => .copy .emit))
  | .copy l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt copyCode Label.copy (.reverse 0)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l)
  | .reverse l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt reverseCode Label.reverse .sign
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .sign => .pop .counters putIO
      (.push .sign (fun v => !(getIO v).getD false)
        (.load (fun v => putIO v none) (.goto (fun _ => .transfer 0))))
  | .transfer l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer .done
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .done => .load (fun _ => default) .halt

def state (raw reader term copied counters accumulator sign : Bits) : Slot → Bits
  | .raw => raw | .work .reader => reader | .work _ => []
  | .term => term | .copied => copied | .counters => counters
  | .accumulator => accumulator | .sign => sign
def input (power odd : ℕ) (negative : Bool) (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Bits :=
  framed (PaidMachinTerm.input power odd negative) ++ RedundantGridTable.encode acc
def initial (power odd : ℕ) (negative : Bool) (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Config :=
  TM2.init .raw (input power odd negative acc).reverse
def finalState (power odd : ℕ) (negative : Bool) (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot → Bits :=
  state [] [] (PaidMachinTerm.input power odd negative).reverse []
    (natBits power ++ natBits odd).reverse (RedundantGridTable.encode acc).reverse [!negative]
theorem finalState_eq_updates (power odd : ℕ) (negative : Bool) (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    finalState power odd negative acc =
      Function.update (Function.update (Function.update (Function.update (fun _ => [])
        termSlot (PaidMachinTerm.input power odd negative).reverse)
        counterSlot (natBits power ++ natBits odd).reverse)
        accumulatorSlot (RedundantGridTable.encode acc).reverse) signSlot [!negative] := by
  funext k
  cases k with
  | work k => cases k <;> simp [finalState, state, termSlot, counterSlot, accumulatorSlot, signSlot]
  | _ => simp [finalState, state, termSlot, counterSlot, accumulatorSlot, signSlot]
def budget (power odd : ℕ) (negative : Bool) (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : ℕ :=
  let n := (input power odd negative acc).length
  let t := (PaidMachinTerm.input power odd negative).length
  let c := (natBits power ++ natBits odd).length
  let a := (RedundantGridTable.encode acc).length
  20 * (1 + n) ^ 2 + (5000 * (t + 1) * (1 + n) ^ 2 + 1) +
    25 * (1 + t) ^ 2 + 20 * (1 + t) ^ 2 + (2 * c + 7) + 20 * (1 + a) ^ 2 + 1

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
theorem extractCode_inj : Function.Injective extractCode := by
  intro a b h; cases a <;> cases b <;> simp_all [extractCode]
private theorem copyCode_inj : Function.Injective copyCode := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [copyCode]
private theorem reverseCode_inj : Function.Injective reverseCode := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [reverseCode]
private theorem transferCode_inj : Function.Injective transferCode := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [transferCode]

theorem start_call (bits : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init .raw bits.reverse)
      ⟨some (.extract default), default, state [] bits [] [] [] [] []⟩
      (20 * (1 + bits.length) ^ 2) := by
  have hi : (TM2.init .raw bits.reverse : Config) =
      ⟨some (.start 0), default, state bits.reverse [] [] [] [] [] []⟩ := by
    change (⟨some (.start 0), default, Function.update (fun _ => []) .raw bits.reverse⟩ : Config) = _
    congr 1
    funext k
    cases k with
    | work k => cases k <;> simp [state]
    | _ => simp [state]
  rw [hi]
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] (getIO default)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] (getIO default)
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, List.length_nil, Nat.add_zero] at hr hc
  refine lift startCode startCode_inj Label.start (.extract default) getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl)
    default _ _ _ _ _ _ _ ⟨bits.length + 1, hr, hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj
    cases j with
    | raw => exact (hj 0 rfl).elim
    | work k => cases k <;> first | rfl | exact (hj 1 rfl).elim
    | _ => rfl

theorem extract_call (bits tail : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.extract default), default, state [] (framed bits ++ tail) [] [] [] [] []⟩
      ⟨some (.copy .emit), default, state [] tail bits.reverse [] [] [] []⟩
      (5000 * (bits.length + 1) * (1 + (framed bits ++ tail).length) ^ 2 + 1) := by
  obtain ⟨ticks, last, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.complete bits tail [] default
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at hr hc
  let S := state [] (framed bits ++ tail) [] [] [] [] []
  let T := state [] tail bits.reverse [] [] [] []
  have e := lift extractCode extractCode_inj Label.extract .reset getExtract putExtract
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.program (fun _ => rfl)
    default S T (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store (framed bits ++ tail) [] [] [])
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store tail [] [] bits.reverse) default last _ ⟨ticks, hr, hc⟩
    (by intro k; cases k <;> rfl)
    (by intro k; cases k <;> simp [T, state, extractCode, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store])
    (by
      intro j hj
      cases j with
      | work k => cases k with
        | reader => exact (hj .reader rfl).elim
        | _ => rfl
      | term => exact (hj .output rfl).elim
      | _ => rfl)
  have er : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .reset, putExtract default last, T⟩
      ⟨some (.copy .emit), default, T⟩ 1 := ⟨1, rfl, le_rfl⟩
  exact e.trans er

theorem copy_call (bits tail : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.copy .emit), default, state [] tail bits.reverse [] [] [] []⟩
      ⟨some (.reverse 0), default, state [] tail bits.reverse bits [] [] []⟩
      (25 * (1 + bits.length) ^ 2) := by
  have e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program
      ⟨some .emit, getIO default, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple bits.reverse [] []⟩
      ⟨none, none, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple bits.reverse [] bits⟩ (25 * (1 + bits.length) ^ 2) := by
    refine ⟨2 * bits.reverse.length + 3, ?_, ?_⟩
    · simpa only [List.reverse_reverse, List.append_nil] using
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_complete bits.reverse [] (getIO default)).1
    · simpa only [List.length_reverse, List.length_nil, Nat.add_zero] using
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_clock_bound bits.reverse [] (getIO default)
  refine lift copyCode copyCode_inj Label.copy (.reverse 0) getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program (fun _ => rfl)
    default _ _ _ _ _ _ _ e ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj
    cases j with
    | term => exact (hj 0 rfl).elim
    | copied => exact (hj 2 rfl).elim
    | work k => cases k <;> rfl
    | _ => rfl

theorem reverse_call (bits tail : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.reverse 0), default, state [] tail bits.reverse bits [] [] []⟩
      ⟨some .sign, default, state [] tail bits.reverse [] bits.reverse [] []⟩
      (20 * (1 + bits.length) ^ 2) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits [] (getIO default)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits [] (getIO default)
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at hr hc
  refine lift reverseCode reverseCode_inj Label.reverse .sign getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl)
    default _ _ _ _ _ _ _ ⟨bits.length + 1, hr, hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj
    cases j with
    | copied => exact (hj 0 rfl).elim
    | counters => exact (hj 1 rfl).elim
    | work k => cases k <;> rfl
    | _ => rfl

theorem sign_call (counters tail : Bits) (negative : Bool) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .sign, default, state [] tail (counters ++ [negative]).reverse []
        (counters ++ [negative]).reverse [] []⟩
      ⟨some (.transfer 0), default, state [] tail (counters ++ [negative]).reverse []
        counters.reverse [] [!negative]⟩
      (2 * counters.length + 7) := by
  refine ⟨1, ?_, ?_⟩
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one]
    simp only [TM2.step, program, TM2.stepAux, List.reverse_append,
      List.reverse_singleton, List.singleton_append, state, List.head?_cons,
      List.tail_cons, getIO, putIO, Option.getD_some]
    congr 2
    funext k
    cases k with
    | work k => cases k <;> simp [state]
    | _ => simp [state]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, state, getIO, putIO]
    omega

theorem transfer_call (term counters tail sign : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.transfer 0), default, state [] tail term [] counters [] sign⟩
      ⟨some .done, default, state [] [] term [] counters tail.reverse sign⟩
      (20 * (1 + tail.length) ^ 2) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run tail [] (getIO default)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock tail [] (getIO default)
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at hr hc
  refine lift transferCode transferCode_inj Label.transfer .done getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl)
    default _ _ _ _ _ _ _ ⟨tail.length + 1, hr, hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj
    cases j with
    | work k => cases k <;> first | rfl | exact (hj 0 rfl).elim
    | accumulator => exact (hj 1 rfl).elim
    | _ => rfl

theorem source_exec (power odd : ℕ) (negative : Bool) (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial power odd negative acc)
      ⟨none, default, finalState power odd negative acc⟩ (budget power odd negative acc) := by
  have e0 := start_call (input power odd negative acc)
  have e1 := extract_call (PaidMachinTerm.input power odd negative) (RedundantGridTable.encode acc)
  have e2 := copy_call (PaidMachinTerm.input power odd negative) (RedundantGridTable.encode acc)
  have e3 := reverse_call (PaidMachinTerm.input power odd negative) (RedundantGridTable.encode acc)
  have e4 := sign_call (natBits power ++ natBits odd) (RedundantGridTable.encode acc) negative
  have e5 := transfer_call (PaidMachinTerm.input power odd negative).reverse
    (natBits power ++ natBits odd).reverse (RedundantGridTable.encode acc) [!negative]
  have e6 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, default, finalState power odd negative acc⟩
      ⟨none, default, finalState power odd negative acc⟩ 1 := ⟨1, rfl, le_rfl⟩
  simpa only [initial, input, finalState, PaidMachinTerm.input, budget] using
    (((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6

theorem budget_bound (power odd : ℕ) (negative : Bool) (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    budget power odd negative acc ≤ 10000 * (1 + (input power odd negative acc).length) ^ 3 := by
  let N := (input power odd negative acc).length
  let t := (PaidMachinTerm.input power odd negative).length
  let c := (natBits power ++ natBits odd).length
  let a := (RedundantGridTable.encode acc).length
  have ht : t ≤ N := by
    dsimp [N, t, input]
    simp only [framed, List.length_append]
    omega
  have hc : c ≤ N := by
    have hct : t = c + 1 := by simp only [t, c, PaidMachinTerm.input, List.length_append, List.length_singleton]
    omega
  have ha : a ≤ N := by
    dsimp [N, a, input]
    simp only [List.length_append]
    omega
  have ht2 := Nat.pow_le_pow_left (show 1 + t ≤ 1 + N by omega) 2
  have ha2 := Nat.pow_le_pow_left (show 1 + a ≤ 1 + N by omega) 2
  have h23 := Nat.pow_le_pow_right (show 0 < 1 + N by omega) (by decide : 2 ≤ 3)
  have h13 : 1 + N ≤ (1 + N) ^ 3 := Nat.le_pow (by decide)
  have htake : 5000 * (t + 1) * (1 + N) ^ 2 ≤ 5000 * (1 + N) ^ 3 := by
    calc
      _ ≤ 5000 * (1 + N) * (1 + N) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5000 (by omega : t + 1 ≤ 1 + N))
      _ = _ := by ring
  change 20 * (1 + N) ^ 2 + (5000 * (t + 1) * (1 + N) ^ 2 + 1) +
    25 * (1 + t) ^ 2 + 20 * (1 + t) ^ 2 + (2 * c + 7) + 20 * (1 + a) ^ 2 + 1 ≤ _
  nlinarith only [ht2, ha2, h23, h13, htake, hc, Nat.one_le_pow 3 (1 + N) (by omega)]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinStateFrontend
