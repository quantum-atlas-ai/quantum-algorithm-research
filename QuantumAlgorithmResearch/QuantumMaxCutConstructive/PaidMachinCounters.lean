import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.CanonicalNatMultiplication
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.CanonicalNatAddition
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Actual counter updates for a fixed reciprocal Machin branch.

The two original canonical fields are parsed once and routed on tape to the
canonical multiplier and adder.  The fixed branch constants are physically
pushed.  Every retained field is drained, and four transfers concatenate the
two updated codecs.  No next counter value is an input or a local register.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinCounters

inductive Slot where
  | raw | reader | markers | payload | arg (which : Bool) | temp
  | mul (k : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Slot)
  | add (k : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Slot) | output
  deriving DecidableEq, Fintype
inductive Label where
  | start (l : Fin 1) | read (which : Bool) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label) | constants
  | drain (which : Bool) (l : Fin 1) | resetMul | multiply (l : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Label)
  | resetAdd | addition (l : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Label)
  | copy (which second : Bool) (l : Fin 1) | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local × Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Local × Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Local × Symbol
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
def state (raw reader : Bits) (args : Bool → Bits)
    (mul : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Slot → Bits)
    (add : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Slot → Bits) (temp output : Bits) : Slot → Bits
  | .raw => raw | .reader => reader | .markers => [] | .payload => []
  | .arg b => args b | .mul k => mul k | .add k => add k
  | .temp => temp | .output => output
def emptyArgs : Bool → Bits := fun _ => []
def rawMul (bits : Bits) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Slot → Bits := Function.update (fun _ => []) .raw bits
def outMul (bits : Bits) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Slot → Bits := Function.update (fun _ => []) .output bits
def rawAdd (bits : Bits) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Slot → Bits := Function.update (fun _ => []) .raw bits
def outAdd (bits : Bits) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Slot → Bits := Function.update (fun _ => []) .output bits
def getRead (v : Local) := v.1
def putRead (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local := (w, v.2)
def getMul (v : Local) := v.2.1
def putMul (v : Local) (w : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Local) : Local := (v.1, w, v.2.2)
def getAdd (v : Local) := v.2.2.1
def putAdd (v : Local) (w : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Local) : Local := (v.1, v.2.1, w, v.2.2.2)
def getIO (v : Local) := v.2.2.2
def putIO (v : Local) (w : Symbol) : Local := (v.1, v.2.1, v.2.2.1, w)
def startCode : Fin 2 → Slot | 0 => .raw | _ => .reader
def readCode (which : Bool) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Slot
  | .reader => .reader | .markers => .markers | .payload => .payload | .value => .arg which
  | .temporary => .temp | .output => if which then .add .raw else .mul .raw
def afterRead (which : Bool) : Label := if which then .constants else .read true (.read .unary)
def afterDrain (which : Bool) : Label := if which then .resetMul else .drain true 0
def copyCode (which second : Bool) : Fin 2 → Slot
  | 0 => if second then .temp else if which then .add .output else .mul .output
  | _ => if second then .output else .temp
def afterCopy (which second : Bool) : Label :=
  if second then (if which then .done else .copy true false 0) else .copy which true 0
def program (base : ℕ) : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .start l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.read false (.read .unary)) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .read b l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (readCode b) (Label.read b) (afterRead b) getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
  | .constants => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits (.mul .raw) (natBits (base * base))
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits (.add .raw) (natBits 2) (.goto (fun _ => .drain false 0)))
  | .drain b l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => .arg b) (Label.drain b) (afterDrain b)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .resetMul => .load (fun v => putMul v default) (.goto (fun _ => .multiply (.start 0)))
  | .multiply l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.mul Label.multiply .resetAdd getMul putMul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.program l)
  | .resetAdd => .load (fun v => putAdd v default) (.goto (fun _ => .addition (.start 0)))
  | .addition l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.add Label.addition (.copy false false 0) getAdd putAdd (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.program l)
  | .copy b second l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (copyCode b second) (Label.copy b second) (afterCopy b second)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .done => .load (fun _ => default) .halt

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot) (hinj : Function.Injective code)
    (S T : Slot → Bits) (data : K → Bits) (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases hj : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
    exact (ho j (by simpa using hj)).symm

private theorem lift (base : ℕ) {K Λ σ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label) (ret : Label)
    (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v x, get (put v x) = x) (hp : ∀ v x y, put (put v x) y = put v y)
    (hs : ∀ v, put v (get v) = v)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program base (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (v : Local) (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ) (budget : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l, get v, s⟩ ⟨none, last, t⟩ budget)
    (hS : ∀ k, S (code k) = s k) (hT : ∀ k, T (code k) = t k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program base) ⟨some (labels l), v, S⟩ ⟨some ret, put v last, T⟩ budget := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hn, hnc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
    hg hp M (program base) hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hs, hi, hf] using hn
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi] using hnc.trans_le hc

private theorem startCode_inj : Function.Injective startCode := by
  intro x y h; fin_cases x <;> fin_cases y <;> simp_all [startCode]
private theorem readCode_inj (which : Bool) : Function.Injective (readCode which) := by
  cases which <;> intro x y h <;> cases x <;> cases y <;> simp_all [readCode]
private theorem copyCode_inj (which second : Bool) : Function.Injective (copyCode which second) := by
  cases which <;> cases second <;> intro x y h <;> fin_cases x <;> fin_cases y <;> simp_all [copyCode]

def input (power odd : ℕ) : Bits := natBits power ++ natBits odd
def output (base power odd : ℕ) : Bits := natBits (power * (base * base)) ++ natBits (odd + 2)
def readLast (n : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local := ((true, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none), none)

theorem start_call (base : ℕ) (bits : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program base)
      ⟨some (.start 0), v, state bits.reverse [] emptyArgs (fun _ => []) (fun _ => []) [] []⟩
      ⟨some (.read false (.read .unary)), putIO v none,
        state [] bits emptyArgs (fun _ => []) (fun _ => []) [] []⟩
      (20 * (1 + bits.length) ^ 2) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] (getIO v)
  simp only [List.length_reverse, List.length_nil, Nat.add_zero, List.reverse_reverse, List.append_nil] at hr hc
  refine lift base startCode startCode_inj Label.start (.read false (.read .unary)) getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl)
    v _ _ _ _ _ _ _ ⟨bits.length + 1, hr, hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj; cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim

theorem read_call (base : ℕ) (which : Bool) (n : ℕ) (tail : Bits) (args : Bool → Bits)
    (mul : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Slot → Bits) (add : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Slot → Bits)
    (v : Local) (harg : args which = []) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program base)
      ⟨some (.read which (.read .unary)), v, state [] (natBits n ++ tail) args mul add [] []⟩
      ⟨some (afterRead which), putRead v (readLast n),
        state [] tail (Function.update args which n.bits)
          (if which then mul else Function.update mul .raw ((natBits n).reverse ++ mul .raw))
          (if which then Function.update add .raw ((natBits n).reverse ++ add .raw) else add) [] []⟩
      (500 * (1 + (natBits n ++ tail).length + (if which then add .raw else mul .raw).length) ^ 2) := by
  obtain ⟨ticks, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete n tail (if which then add .raw else mul .raw) (getRead v)
  refine lift base (readCode which) (readCode_inj which) (Label.read which) (afterRead which)
    getRead putRead (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _ => rfl) v _ _ _ _ _ _ _ ⟨ticks, hr, hc⟩ ?_ ?_ ?_
  · intro k; cases which <;> cases k <;> simp [readCode, state, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store, harg]
  · intro k; cases which <;> cases k <;> simp [readCode, state, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store]
  · intro j hj
    cases j with
    | raw => rfl
    | reader => exact (hj .reader rfl).elim
    | markers => rfl
    | payload => rfl
    | arg b =>
      have h : which ≠ b := fun he => hj .value (by simp [readCode, he])
      simp [state, Ne.symm h]
    | temp => rfl
    | output => rfl
    | mul k =>
      cases which with
      | true => rfl
      | false =>
        have h : k ≠ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Slot.raw := by
          intro he; subst k; exact (hj .output rfl).elim
        simp [state, h]
    | add k =>
      cases which with
      | false => rfl
      | true =>
        have h : k ≠ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Slot.raw := by
          intro he; subst k; exact (hj .output rfl).elim
        simp [state, h]

theorem constants_call (base power odd : ℕ) (args : Bool → Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program base)
      ⟨some .constants, v, state [] [] args (rawMul (natBits power).reverse) (rawAdd (natBits odd).reverse) [] []⟩
      ⟨some (.drain false 0), v, state [] [] args
        (rawMul (natBits power ++ natBits (base * base)).reverse)
        (rawAdd (natBits odd ++ natBits 2).reverse) [] []⟩
      (1 + (natBits (base * base)).length *
        (2 * (natBits power).length + (natBits (base * base)).length + 2) +
        (natBits 2).length * (2 * (natBits odd).length + (natBits 2).length + 2)) := by
  refine ⟨1, ?_, ?_⟩
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one]
    simp only [TM2.step, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step, TM2.stepAux]
    congr 2
    funext j
    cases j with
    | mul k => cases k <;> simp [state, rawMul, rawAdd, List.reverse_append]
    | add k => cases k <;> simp [state, rawMul, rawAdd, List.reverse_append]
    | arg b => simp [state]
    | raw => simp [state]
    | reader => simp [state]
    | markers => simp [state]
    | payload => simp [state]
    | temp => simp [state]
    | output => simp [state]
  · change 1 + Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock ((program base) .constants) v
      (state [] [] args (rawMul (natBits power).reverse) (rawAdd (natBits odd).reverse) [] []) ≤ _
    rw [program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock]
    simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, state, rawMul, rawAdd]
    omega

theorem drain_call (base : ℕ) (which : Bool) (args : Bool → Bits)
    (mul : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Slot → Bits) (add : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Slot → Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program base)
      ⟨some (.drain which 0), v, state [] [] args mul add [] []⟩
      ⟨some (afterDrain which), putIO v none,
        state [] [] (Function.update args which []) mul add [] []⟩
      ((args which).length ^ 2 + 3 * (args which).length + 3) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run (args which) (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock (args which) (getIO v)
  refine lift base (fun _ : Fin 1 => .arg which) (fun _ _ _ => Subsingleton.elim _ _)
    (Label.drain which) (afterDrain which) getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _ => rfl) v _ _ _ _ _ _ _
    ⟨(args which).length + 1, hr, hc.le⟩ ?_ ?_ ?_
  · intro k; fin_cases k; rfl
  · intro k; fin_cases k; simp [state, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack]
  · intro j hj
    cases j with
    | arg b => have h : which ≠ b := fun he => hj 0 (by simp [he]); simp [state, Ne.symm h]
    | raw => rfl
    | reader => rfl
    | markers => rfl
    | payload => rfl
    | temp => rfl
    | mul k => rfl
    | add k => rfl
    | output => rfl

theorem multiply_call (base power odd : ℕ) (v : Local) (hv : getMul v = default) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program base)
      ⟨some (.multiply (.start 0)), v, state [] [] emptyArgs
        (rawMul (natBits power ++ natBits (base * base)).reverse)
        (rawAdd (natBits odd ++ natBits 2).reverse) [] []⟩
      ⟨some .resetAdd, putMul v default, state [] [] emptyArgs
        (outMul (natBits (power * (base * base))).reverse)
        (rawAdd (natBits odd ++ natBits 2).reverse) [] []⟩
      (20000 * (1 + (natBits power ++ natBits (base * base)).length) ^ 3) := by
  refine lift base Slot.mul (fun _ _ h => Slot.mul.inj h) Label.multiply .resetAdd getMul putMul
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.program (fun _ => rfl) v _ _ _ _ _ _ _
    (by simpa only [hv, TM2.init,
      show (default : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Label) = .start 0 from rfl]
      using Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.source_exec power (base * base)) ?_ ?_ ?_
  · intro k; cases k <;> simp [state, rawMul]
  · intro k; cases k <;> simp [state, outMul, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.state]
  · intro j hj; cases j <;> first | rfl | exact (hj _ rfl).elim

theorem addition_call (base power odd : ℕ) (v : Local) (hv : getAdd v = default) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program base)
      ⟨some (.addition (.start 0)), v, state [] [] emptyArgs
        (outMul (natBits (power * (base * base))).reverse)
        (rawAdd (natBits odd ++ natBits 2).reverse) [] []⟩
      ⟨some (.copy false false 0), putAdd v default, state [] [] emptyArgs
        (outMul (natBits (power * (base * base))).reverse)
        (outAdd (natBits (odd + 2)).reverse) [] []⟩
      (10000 * (1 + (natBits odd ++ natBits 2).length) ^ 2) := by
  refine lift base Slot.add (fun _ _ h => Slot.add.inj h) Label.addition (.copy false false 0) getAdd putAdd
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.program (fun _ => rfl) v _ _ _ _ _ _ _
    (by simpa only [hv, TM2.init,
      show (default : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Label) = .start 0 from rfl]
      using Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.source_exec odd 2) ?_ ?_ ?_
  · intro k; cases k <;> simp [state, rawAdd]
  · intro k; cases k <;> simp [state, outAdd, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.state]
  · intro j hj; cases j <;> first | rfl | exact (hj _ rfl).elim

theorem copy1_call (base : ℕ) (which : Bool) (product out : Bits)
    (mul : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Slot → Bits) (add : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Slot → Bits)
    (v : Local) (hproduct : (if which then add .output else mul .output) = product) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program base)
      ⟨some (.copy which false 0), v, state [] [] emptyArgs mul add [] out⟩
      ⟨some (.copy which true 0), putIO v none, state [] [] emptyArgs
        (if which then mul else Function.update mul .output [])
        (if which then Function.update add .output [] else add) product.reverse out⟩
      (20 * (1 + product.length) ^ 2) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run product [] (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock product [] (getIO v)
  simp only [List.length_nil, Nat.add_zero, List.append_nil] at hr hc
  refine lift base (copyCode which false) (copyCode_inj which false)
    (Label.copy which false) (afterCopy which false) getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) v _ _ _ _ _ _ _
    ⟨product.length + 1, hr, hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k
    cases which <;> fin_cases k
    · exact hproduct
    · rfl
    · exact hproduct
    · rfl
  · intro k; cases which <;> fin_cases k <;> simp [copyCode, state]
  · intro j hj
    cases j with
    | raw => rfl
    | reader => rfl
    | markers => rfl
    | payload => rfl
    | arg b => rfl
    | temp => exact (hj 1 rfl).elim
    | output => rfl
    | mul k =>
      cases which with
      | true => rfl
      | false =>
        have h : k ≠ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Slot.output := by
          intro he; subst k; exact (hj 0 rfl).elim
        simp [state, h]
    | add k =>
      cases which with
      | false => rfl
      | true =>
        have h : k ≠ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Slot.output := by
          intro he; subst k; exact (hj 0 rfl).elim
        simp [state, h]

theorem copy2_call (base : ℕ) (which : Bool) (product out : Bits)
    (mul : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Slot → Bits) (add : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Slot → Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program base)
      ⟨some (.copy which true 0), v, state [] [] emptyArgs mul add product out⟩
      ⟨some (afterCopy which true), putIO v none,
        state [] [] emptyArgs mul add [] (product.reverse ++ out)⟩
      (20 * (1 + product.length + out.length) ^ 2) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run product out (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock product out (getIO v)
  refine lift base (copyCode which true) (copyCode_inj which true)
    (Label.copy which true) (afterCopy which true) getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) v _ _ _ _ _ _ _
    ⟨product.length + 1, hr, hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj
    cases j with
    | raw => rfl
    | reader => rfl
    | markers => rfl
    | payload => rfl
    | arg b => rfl
    | temp => exact (hj 0 rfl).elim
    | output => exact (hj 1 rfl).elim
    | mul k => rfl
    | add k => rfl

def constantBudget (base power odd : ℕ) : ℕ :=
  1 + (natBits (base * base)).length *
    (2 * (natBits power).length + (natBits (base * base)).length + 2) +
    (natBits 2).length * (2 * (natBits odd).length + (natBits 2).length + 2)
def budget (base power odd : ℕ) : ℕ :=
  20 * (1 + (input power odd).length) ^ 2 +
  500 * (1 + (input power odd).length) ^ 2 +
  500 * (1 + (natBits odd).length) ^ 2 + constantBudget base power odd +
  (power.bits.length ^ 2 + 3 * power.bits.length + 3) +
  (odd.bits.length ^ 2 + 3 * odd.bits.length + 3) + 1 +
  20000 * (1 + (natBits power ++ natBits (base * base)).length) ^ 3 + 1 +
  10000 * (1 + (natBits odd ++ natBits 2).length) ^ 2 +
  20 * (1 + (natBits (power * (base * base))).length) ^ 2 +
  20 * (1 + (natBits (power * (base * base))).length) ^ 2 +
  20 * (1 + (natBits (odd + 2)).length) ^ 2 +
  20 * (1 + (natBits (odd + 2)).length + (natBits (power * (base * base))).length) ^ 2 + 1

theorem source_exec (base power odd : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program base) (TM2.init .raw (input power odd).reverse)
      ⟨none, default, Function.update (fun _ => []) .output (output base power odd).reverse⟩
      (budget base power odd) := by
  let A1 := Function.update emptyArgs false power.bits
  let A2 := Function.update A1 true odd.bits
  let A3 := Function.update A2 false []
  let A4 := Function.update A3 true []
  let v1 := putRead default (readLast power)
  let v2 := putRead v1 (readLast odd)
  let mr := rawMul (natBits power ++ natBits (base * base)).reverse
  let ar := rawAdd (natBits odd ++ natBits 2).reverse
  let mo := outMul (natBits (power * (base * base))).reverse
  let ao := outAdd (natBits (odd + 2)).reverse
  have hA4 : A4 = emptyArgs := by funext b; cases b <;> rfl
  change Function.update A3 true [] = emptyArgs at hA4
  have hmo : Function.update mo .output [] = (fun _ => []) := by
    funext k; cases k <;> simp [mo, outMul]
  have hao : Function.update ao .output [] = (fun _ => []) := by
    funext k; cases k <;> simp [ao, outAdd]
  have e0 := start_call base (input power odd) default
  have e1 := read_call base false power (natBits odd) emptyArgs (fun _ => []) (fun _ => []) default rfl
  have e2 := read_call base true odd [] A1 (rawMul (natBits power).reverse) (fun _ => []) v1 rfl
  have e3 := constants_call base power odd A2 v2
  have e4 := drain_call base false A2 mr ar v2
  have e5 := drain_call base true A3 mr ar v2
  have e6 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program base)
      ⟨some .resetMul, v2, state [] [] emptyArgs mr ar [] []⟩
      ⟨some (.multiply (.start 0)), v2, state [] [] emptyArgs mr ar [] []⟩ 1 := ⟨1, rfl, le_rfl⟩
  have e7 := multiply_call base power odd v2 rfl
  have e8 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program base)
      ⟨some .resetAdd, v2, state [] [] emptyArgs mo ar [] []⟩
      ⟨some (.addition (.start 0)), v2, state [] [] emptyArgs mo ar [] []⟩ 1 := ⟨1, rfl, le_rfl⟩
  have e9 := addition_call base power odd v2 rfl
  have e10 := copy1_call base false (natBits (power * (base * base))).reverse [] mo ao v2 rfl
  have e11 := copy2_call base false (natBits (power * (base * base))) [] (fun _ => []) ao v2
  have e12 := copy1_call base true (natBits (odd + 2)).reverse
    (natBits (power * (base * base))).reverse (fun _ => []) ao v2 rfl
  have e13 := copy2_call base true (natBits (odd + 2))
    (natBits (power * (base * base))).reverse (fun _ => []) (fun _ => []) v2
  have e14 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program base)
      ⟨some .done, v2, state [] [] emptyArgs (fun _ => []) (fun _ => []) []
        ((natBits (odd + 2)).reverse ++ (natBits (power * (base * base))).reverse)⟩
      ⟨none, default, state [] [] emptyArgs (fun _ => []) (fun _ => []) [] (output base power odd).reverse⟩
      1 := by
    refine ⟨1, ?_, le_rfl⟩
    simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux, output, List.reverse_append]
  have e01 := e0.trans e1
  have e012 := e01.trans (by simpa [List.append_nil, List.nil_append, afterRead,
    v1, A1, emptyArgs, rawMul, putIO, putRead] using e2)
  have e03 := e012.trans e3
  have e04 := e03.trans e4
  have e05 := e04.trans e5
  rw [hA4] at e05
  have e06 := e05.trans e6
  have e07 := e06.trans e7
  have e08 := e07.trans e8
  have e09 := e08.trans e9
  have e010 := e09.trans e10
  have e011 := e010.trans (by simpa [List.reverse_reverse, List.append_nil, hmo,
    v1, v2, putIO, putRead] using! e11)
  have e012' := e011.trans e12
  have e013 := e012'.trans (by simpa [List.reverse_reverse, hmo, hao,
    v1, v2, putIO, putRead] using! e13)
  have ee := e013.trans e14
  have hi : (TM2.init .raw (input power odd).reverse : Config) =
      ⟨some (.start 0), default,
        state (input power odd).reverse [] emptyArgs (fun _ => []) (fun _ => []) [] []⟩ := by
    change (⟨some (.start 0), default, Function.update (fun _ => []) .raw (input power odd).reverse⟩ : Config) = _
    congr 1
    funext j; cases j <;> simp [state, emptyArgs]
  have hf (bits : Bits) : state [] [] emptyArgs (fun _ => []) (fun _ => []) [] bits =
      Function.update (fun _ => []) .output bits := by
    funext j; cases j <;> simp [state, emptyArgs]
  rw [hi]
  simpa [hf, input, List.length_reverse, List.length_append, List.length_nil, Nat.add_zero,
    rawMul, rawAdd, Function.update_self, A1, A2, A3, Function.update_of_ne (by decide : false ≠ true),
    constantBudget, budget] using ee

def sizeBudget (base power odd : ℕ) : ℕ :=
  9 + (input power odd).length + (natBits (base * base)).length

theorem output_field_lengths (base power odd : ℕ) :
    (natBits (power * (base * base))).length ≤
      2 * ((input power odd).length + (natBits (base * base)).length) ∧
    (natBits (odd + 2)).length ≤ (input power odd).length + 6 := by
  have hm := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.product_bits_length power (base * base)
  have ha := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.sum_bits_length odd 2
  have htwo : (2 : ℕ).bits.length = 2 := rfl
  simp only [input, List.length_append, natBits_length]
  constructor <;> omega

theorem budget_bound (base power odd : ℕ) :
    budget base power odd ≤ 100000 * sizeBudget base power odd ^ 3 := by
  let n := (input power odd).length
  let c := (natBits (base * base)).length
  let a := (natBits power).length
  let o := (natBits odd).length
  let m := (natBits (power * (base * base))).length
  let z := (natBits (odd + 2)).length
  let B := sizeBudget base power odd
  have hn : n = a + o := by simp only [n, a, o, input, List.length_append]
  have hB : B = 9 + n + c := rfl
  have hBpos : 0 < B := by omega
  have hB1 : 1 ≤ B := by omega
  have hp : power.bits.length ≤ B := by
    have hf : a = 2 * power.bits.length + 1 := natBits_length power
    omega
  have ho : odd.bits.length ≤ B := by
    have hf : o = 2 * odd.bits.length + 1 := natBits_length odd
    omega
  have hout := output_field_lengths base power odd
  have hm : m ≤ 2 * B := by have hh := hout.1; change m ≤ 2 * (n + c) at hh; omega
  have hz : z ≤ B := by have hh := hout.2; change z ≤ n + 6 at hh; omega
  have hn1 : 1 + n ≤ B := by omega
  have ho1 : 1 + o ≤ B := by omega
  have hmul1 : 1 + a + c ≤ B := by omega
  have hadd1 : 1 + o + (natBits 2).length ≤ B := by change 1 + o + 5 ≤ B; omega
  have hm1 : 1 + m ≤ 3 * B := by omega
  have hz1 : 1 + z ≤ 2 * B := by omega
  have hmz1 : 1 + z + m ≤ 4 * B := by omega
  have hp2 := Nat.pow_le_pow_left hp 2
  have ho2 := Nat.pow_le_pow_left ho 2
  have hn2 := Nat.pow_le_pow_left hn1 2
  have hon2 := Nat.pow_le_pow_left ho1 2
  have hmul3 := Nat.pow_le_pow_left hmul1 3
  have hadd2 := Nat.pow_le_pow_left hadd1 2
  have hm2 := Nat.pow_le_pow_left hm1 2
  have hz2 := Nat.pow_le_pow_left hz1 2
  have hmz2 := Nat.pow_le_pow_left hmz1 2
  have h12 : B ≤ B ^ 2 := Nat.le_pow (by decide)
  have h23 : B ^ 2 ≤ B ^ 3 := Nat.pow_le_pow_right hBpos (by decide)
  have hc : c ≤ B := by omega
  have hwidth : 2 * a + c + 2 ≤ 3 * B := by omega
  have hcp := Nat.mul_le_mul hc hwidth
  have hco : 2 * o + 7 ≤ 2 * B := by omega
  simp only [budget, constantBudget, List.length_append]
  change 20 * (1 + n) ^ 2 + 500 * (1 + n) ^ 2 + 500 * (1 + o) ^ 2 +
    (1 + c * (2 * a + c + 2) + 5 * (2 * o + 7)) +
    (power.bits.length ^ 2 + 3 * power.bits.length + 3) +
    (odd.bits.length ^ 2 + 3 * odd.bits.length + 3) + 1 +
    20000 * (1 + (a + c)) ^ 3 + 1 + 10000 * (1 + (o + 5)) ^ 2 +
    20 * (1 + m) ^ 2 + 20 * (1 + m) ^ 2 + 20 * (1 + z) ^ 2 +
    20 * (1 + z + m) ^ 2 + 1 ≤ 100000 * B ^ 3
  nlinarith only [hB1, hp, ho, hp2, ho2, hn2, hon2, hmul3, hadd2, hm2, hz2, hmz2,
    h12, h23, hcp, hco]

theorem output_length_bound (base power odd : ℕ) :
    (output base power odd).length ≤ 3 * sizeBudget base power odd := by
  have h := output_field_lengths base power odd
  simp only [output, List.length_append, sizeBudget]
  omega

/-- For each fixed branch constant, one actual raw machine precedes both
unbounded counter inputs. Constant emission and all cleanup are paid. -/
theorem raw_counters (base : ℕ) :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧
      ∀ (power odd : ℕ), Runs M (input power odd) (output base power odd)
        (coef * (1 + (input power odd).length) ^ 3)
        (coef * (1 + (input power odd).length) ^ 3) := by
  obtain ⟨q, M, C, hC, hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (program base) .raw .output
  let D := 9 + (natBits (base * base)).length
  refine ⟨q, 101000 * C * D ^ 3, M, Nat.mul_pos (Nat.mul_pos (by decide) hC) (by
    dsimp [D]; positivity), ?_⟩
  intro power odd
  let B := sizeBudget base power odd
  have hB : 0 < B := by dsimp [B, sizeBudget]; omega
  have hin : 1 + (input power odd).length ≤ B := by dsimp [B, sizeBudget]; omega
  have hout : 1 + (output base power odd).length ≤ 4 * B := by
    have h := output_length_bound base power odd
    change (output base power odd).length ≤ 3 * B at h
    omega
  have hin2 := Nat.pow_le_pow_left hin 2
  have hout2 := Nat.pow_le_pow_left hout 2
  have h23 := Nat.pow_le_pow_right hB (by decide : 2 ≤ 3)
  obtain ⟨steps, hr, hc⟩ := source_exec base power odd
  have hrun := hM (input power odd) (output base power odd) steps default hr
  have hb := budget_bound base power odd
  change budget base power odd ≤ 100000 * B ^ 3 at hb
  have htotal : (1 + (input power odd).length) ^ 2 +
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (program base) steps (TM2.init .raw (input power odd).reverse) +
      (1 + (output base power odd).length) ^ 2 ≤ 101000 * B ^ 3 := by
    nlinarith only [hc, hb, hin2, hout2, h23]
  have hD : B ≤ D * (1 + (input power odd).length) := by
    dsimp [B, sizeBudget, D]
    nlinarith [Nat.zero_le ((natBits (base * base)).length * (input power odd).length)]
  have hD3 := Nat.pow_le_pow_left hD 3
  rw [Nat.mul_pow] at hD3
  have hfee : C * ((1 + (input power odd).length) ^ 2 +
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (program base) steps (TM2.init .raw (input power odd).reverse) +
      (1 + (output base power odd).length) ^ 2) ≤
      (101000 * C * D ^ 3) * (1 + (input power odd).length) ^ 3 := by
    calc
      _ ≤ C * (101000 * B ^ 3) := Nat.mul_le_mul_left C htotal
      _ ≤ C * (101000 * (D ^ 3 * (1 + (input power odd).length) ^ 3)) :=
        Nat.mul_le_mul_left C (Nat.mul_le_mul_left 101000 hD3)
      _ = _ := by ring
  exact runs_mono hrun hfee hfee

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinCounters
