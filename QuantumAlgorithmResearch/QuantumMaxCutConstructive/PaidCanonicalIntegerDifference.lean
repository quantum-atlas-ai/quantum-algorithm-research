import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCanonicalIntegerDifferenceModel
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNatFieldEmitCore
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantGridTable
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Canonical signed difference from two actual natural fields. The physical
signed core, its boot/halt, the result sign read, canonical field emission and
all residual erasure belong to this one execution.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCanonicalIntegerDifference
open QuantumAlgorithmResearch.LCHSCommutatorScaling

inductive Slot where
  | core (i : Fin 8) | raw | reader | markers | payload | temporary | discard | output
  deriving DecidableEq, Fintype
inductive Label where
  | start (l : Fin 1) | read (second : Bool) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label) | clear (l : Fin 1)
  | seed | core (l : PaidCanonicalIntegerDifferenceModel.Label) | sign
  | emit (l : PaidNatFieldEmitCore.Label) | suffix
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local × Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol × Bool
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev rawSlot : Slot := .raw
abbrev outputSlot : Slot := .output
def input (r t : ℕ) : Bits := natBits r ++ natBits t
def state (C : Fin 8 → Bits) (raw reader discard output : Bits) : Slot → Bits
  | .core i => C i | .raw => raw | .reader => reader | .discard => discard | .output => output | _ => []
def emptyCore : Fin 8 → Bits := fun _ => []
def arguments (r t : ℕ) : Fin 8 → Bits := Function.update (Function.update emptyCore 0 r.bits) 1 t.bits
def magnitude (z : ℤ) : Fin 8 → Bits := Function.update emptyCore 5 z.natAbs.bits
def getRead (v : Local) := v.1
def putRead (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local := (w, v.2)
def getIO (v : Local) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol := v.2.1
def putIO (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol) : Local := (v.1, w, v.2.2)
def negative (v : Local) : Bool := v.2.2
def signLocal (b : Bool) : Local := (default, none, b)
def headFields (b : Bool) : Bits := if b then natBits 0 else []
def tail (b : Bool) : Bits := if b then natBits 1 ++ natBits 0 else natBits 0 ++ natBits 1 ++ natBits 0
def format (z : ℤ) : Bits := headFields (decide (z < 0)) ++ natBits z.natAbs ++ tail (decide (z < 0))
def startCode : Fin 2 → Slot | 0 => .raw | _ => .reader
def dest (second : Bool) : Fin 8 := if second then 1 else 0
def readCode (second : Bool) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Slot
  | .reader => .reader | .markers => .markers | .payload => .payload
  | .value => .core (dest second) | .temporary => .temporary | .output => .discard
def readNext (second : Bool) : Label := if second then .clear 0 else .read true (.read .unary)
def emitCode : PaidNatFieldEmitCore.Slot → Slot | .arg => .core 5 | .temp => .temporary | .output => .output
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .start l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.read false (.read .unary)) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .read b l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (readCode b) (Label.read b) (readNext b) getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
  | .clear l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => .discard) Label.clear .seed getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .seed => .push (.core 0) (fun _ => false) (.push (.core 1) (fun _ => false)
      (.load (fun _ => default) (.goto (fun _ => .core none))))
  | .core l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.core Label.core .sign getIO putIO (PaidCanonicalIntegerDifferenceModel.program l)
  | .sign => .pop (.core 5) (fun v bit => (v.1, none, bit.getD false))
      (.branch negative (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits .output (natBits 0) (.goto (fun _ => .emit default)))
        (.goto (fun _ => .emit default)))
  | .emit l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt emitCode Label.emit .suffix getIO putIO (PaidNatFieldEmitCore.program l)
  | .suffix => .branch negative
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits .output (tail true) (.load (fun _ => default) .halt))
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits .output (tail false) (.load (fun _ => default) .halt))

theorem format_eq (z : ℤ) : format z = RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt z) := by
  cases z with
  | ofNat n =>
    have h : ¬ (n : ℤ) < 0 := by omega
    simp [format, headFields, tail, h, RedundantGridTable.encode, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt,
      Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.ofInt, List.append_assoc]
  | negSucc n => simp [format, headFields, tail, RedundantGridTable.encode, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt,
      Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.ofInt, List.append_assoc]
theorem format_length (z : ℤ) : (format z).length = 2 * z.natAbs.bits.length + 6 := by
  unfold format
  cases h : decide (z < 0) <;> simp [headFields, tail, natBits_length]
  all_goals omega

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k) (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases hj : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := hj; rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
    exact (ho j (by simpa using hj)).symm
private theorem lift {K Λ σ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label) (ret : Label)
    (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v x, get (put v x) = x) (hp : ∀ v x y, put (put v x) y = put v y)
    (hs : ∀ v, put v (get v) = v) (P : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (P l))
    (v : Local) (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution P ⟨some l, get v, s⟩ ⟨none, last, t⟩ B)
    (hS : ∀ k, S (code k) = s k) (hT : ∀ k, T (code k) = t k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), v, S⟩ ⟨some ret, put v last, T⟩ B := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hn, hnc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
    hg hp P program hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, hs, hi, hf] using hn
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi] using hnc.trans_le hc
private theorem start_inj : Function.Injective startCode := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [startCode]
private theorem read_inj (b : Bool) : Function.Injective (readCode b) := by intro i j h; cases i <;> cases j <;> simp_all [readCode]
private theorem emit_inj : Function.Injective emitCode := by intro i j h; cases i <;> cases j <;> simp_all [emitCode]
def readLast (n : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local := ((true, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none), none)
def readFee (n : ℕ) (rest discard : Bits) : ℕ := 500 * (1 + (natBits n ++ rest).length + discard.length) ^ 2

theorem start_call (bits : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init rawSlot bits.reverse)
      ⟨some (.read false (.read .unary)), default, state emptyCore [] bits [] []⟩ (20 * (1 + bits.length) ^ 2) := by
  have hi : (TM2.init rawSlot bits.reverse : Config) =
      ⟨some (.start 0), default, state emptyCore bits.reverse [] [] []⟩ := by
    unfold TM2.init; congr 1; funext k; cases k <;> simp [state, emptyCore]
  rw [hi]
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] none
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] none
  simp only [List.reverse_reverse, List.length_reverse, List.append_nil, List.length_nil, Nat.add_zero] at hr hc
  refine lift startCode start_inj Label.start (.read false (.read .unary)) getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl)
    default _ _ _ _ _ _ _ ⟨bits.length + 1, hr, hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl
  · intro j hj; cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim

theorem read_call (b : Bool) (n : ℕ) (rest disc : Bits) (C : Fin 8 → Bits) (v : Local)
    (hempty : C (dest b) = []) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.read b (.read .unary)), v, state C [] (natBits n ++ rest) disc []⟩
      ⟨some (readNext b), putRead v (readLast n), state (Function.update C (dest b) n.bits) [] rest
        ((natBits n).reverse ++ disc) []⟩ (readFee n rest disc) := by
  obtain ⟨ticks, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete n rest disc (getRead v)
  refine lift (readCode b) (read_inj b) (Label.read b) (readNext b) getRead putRead
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _ => rfl)
    v _ _ _ _ _ _ _ ⟨ticks, hr, hc⟩ ?_ ?_ ?_
  · intro i; cases i <;> first | rfl | exact hempty
  · intro i; cases i <;> simp [state, readCode, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store]
  · intro j hj
    cases j with
    | core i =>
      have hi : i ≠ dest b := fun h => hj .value (by simp [readCode, h])
      exact Function.update_of_ne hi _ C
    | _ => first | rfl | exact (hj .reader rfl).elim | exact (hj .markers rfl).elim | exact (hj .payload rfl).elim | exact (hj .temporary rfl).elim | exact (hj .output rfl).elim

theorem clear_call (C : Fin 8 → Bits) (disc : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.clear 0), v, state C [] [] disc []⟩
      ⟨some .seed, putIO v none, state C [] [] [] []⟩ (disc.length ^ 2 + 3 * disc.length + 3) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run disc (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock disc (getIO v)
  refine lift (fun _ : Fin 1 => .discard) (fun _ _ _ => Subsingleton.elim _ _)
    Label.clear .seed getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _ => rfl) v _ _ _ _ _ _ _ ⟨disc.length + 1, hr, hc.le⟩ ?_ ?_ ?_
  · intro i; fin_cases i; rfl
  · intro i; fin_cases i; rfl
  · intro j hj; cases j <;> first | rfl | exact (hj 0 rfl).elim

theorem seed_call (r t : ℕ) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .seed, v, state (arguments r t) [] [] [] []⟩
      ⟨some (.core none), default, state (PaidCanonicalIntegerDifferenceModel.input r t).tapes [] [] [] []⟩
      (2 * (r.bits.length + t.bits.length) + 7) := by
  refine ⟨1, ?_, ?_⟩
  · simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux]
    congr 2; funext j
    cases j with
    | core i => fin_cases i <;> simp [state, arguments, emptyCore, PaidCanonicalIntegerDifferenceModel.input, binarySignedArithmeticInput]
    | _ => simp [state]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, state, arguments]
    omega

theorem core_call (r t : ℕ) : ∃ w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.core none), default, state (PaidCanonicalIntegerDifferenceModel.input r t).tapes [] [] [] []⟩
      ⟨some .sign, putIO default w, state (PaidCanonicalIntegerDifferenceModel.output ((r : ℤ) - t)) [] [] [] []⟩
      (PaidCanonicalIntegerDifferenceModel.budget r t) := by
  obtain ⟨w, e⟩ := PaidCanonicalIntegerDifferenceModel.execution r t
  refine ⟨w, ?_⟩
  refine lift Slot.core (fun _ _ h => Slot.core.inj h) Label.core .sign getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidCanonicalIntegerDifferenceModel.program
    (fun _ => rfl) default _ _ _ _ _ _ _ e (fun _ => rfl) (fun _ => rfl) ?_
  intro j hj; cases j <;> first | rfl | exact (hj _ rfl).elim

theorem sign_call (z : ℤ) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .sign, putIO default w, state (PaidCanonicalIntegerDifferenceModel.output z) [] [] [] []⟩
      ⟨some (.emit default), signLocal (decide (z < 0)), state (magnitude z) [] [] [] (headFields (decide (z < 0))).reverse⟩
      (2 * z.natAbs.bits.length + 7) := by
  have ho : PaidCanonicalIntegerDifferenceModel.output z =
      Function.update emptyCore 5 (decide (z < 0) :: z.natAbs.bits) := by
    funext i; fin_cases i <;> simp [PaidCanonicalIntegerDifferenceModel.output, binarySignedArithmeticOutput, emptyCore]
  rw [ho]
  refine ⟨1, ?_, ?_⟩
  · cases hz : decide (z < 0) <;>
      simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step,
        state, Function.update_self, negative, putIO, Option.getD_some, List.head?_cons,
        List.tail_cons, cond_false, cond_true]
    all_goals congr 2; funext j; cases j with
    | core i => fin_cases i <;> simp [state, magnitude, emptyCore]
    | _ => simp [state, headFields]
  · cases hz : decide (z < 0) <;>
      simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock, state,
        putIO, negative, natBits]
    all_goals omega

def emitFee (m : ℕ) : ℕ := 100 * (2 + m) ^ 2 + m ^ 2 + 3 * m + 4
theorem emit_call (z : ℤ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.emit default), signLocal (decide (z < 0)), state (magnitude z) [] [] [] (headFields (decide (z < 0))).reverse⟩
      ⟨some .suffix, signLocal (decide (z < 0)), state emptyCore [] [] []
        (headFields (decide (z < 0)) ++ natBits z.natAbs).reverse⟩ (emitFee z.natAbs.bits.length) := by
  have e := PaidNatFieldEmitCore.source_exec_append z.natAbs (headFields (decide (z < 0))).reverse
  have he : (headFields (decide (z < 0))).length ≤ 1 := by cases h : decide (z < 0) <;> decide
  have hb : 100 * (1 + z.natAbs.bits.length + (headFields (decide (z < 0))).reverse.length) ^ 2 +
      z.natAbs.bits.length ^ 2 + 3 * z.natAbs.bits.length + 4 ≤ emitFee z.natAbs.bits.length := by
    unfold emitFee
    simp only [List.length_reverse]
    have hp := Nat.pow_le_pow_left (show 1 + z.natAbs.bits.length +
      (headFields (decide (z < 0))).length ≤ 2 + z.natAbs.bits.length by omega) 2
    omega
  have ee := e.mono hb
  simp only [← List.reverse_append] at ee
  refine lift emitCode emit_inj Label.emit .suffix getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidNatFieldEmitCore.program (fun _ => rfl)
    (signLocal (decide (z < 0))) _ _ _ _ _ _ _ ee ?_ ?_ ?_
  · intro i; cases i <;> simp [state, magnitude, emitCode, PaidNatFieldEmitCore.state]
  · intro i; cases i <;> rfl
  · intro j hj
    cases j with
    | core i =>
      have hi : i ≠ 5 := fun h => hj .arg (by simp [emitCode, h])
      simp [state, magnitude, emptyCore, hi]
    | _ => first | rfl | exact (hj .temp rfl).elim | exact (hj .output rfl).elim

def suffixFee (m : ℕ) : ℕ := 60 * (m + 2)
theorem suffix_call (z : ℤ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .suffix, signLocal (decide (z < 0)), state emptyCore [] [] []
        (headFields (decide (z < 0)) ++ natBits z.natAbs).reverse⟩
      ⟨none, default, state emptyCore [] [] [] (format z).reverse⟩ (suffixFee z.natAbs.bits.length) := by
  refine ⟨1, ?_, ?_⟩
  · cases hz : decide (z < 0) <;>
      simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux, negative, signLocal,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step, cond_false, cond_true]
    all_goals congr 2; funext j; cases j <;> simp [state, format, hz, List.reverse_append, List.append_assoc]
  · cases hz : decide (z < 0) <;>
      simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock, negative,
        signLocal, tail, headFields, state, natBits_length, suffixFee]
    all_goals omega

def budget (r t : ℕ) : ℕ :=
  let N := (input r t).length
  let m := ((r : ℤ) - t).natAbs.bits.length
  1020 * (1 + N) ^ 2 + (N ^ 2 + 3 * N + 3) + 2 * (r.bits.length + t.bits.length) + 7 +
    PaidCanonicalIntegerDifferenceModel.budget r t + (2 * m + 7) + emitFee m + suffixFee m

theorem source_exec (r t : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init rawSlot (input r t).reverse)
      ⟨none, default, Function.update (fun _ => []) outputSlot
        (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt ((r : ℤ) - t))).reverse⟩ (budget r t) := by
  let C := Function.update emptyCore (dest false) r.bits
  have er := read_call false r (natBits t) [] emptyCore default rfl
  simp only [List.append_nil] at er
  have et := read_call true t [] (natBits r).reverse C (putRead default (readLast r)) (by simp [C, dest, emptyCore])
  simp only [List.append_nil] at et
  have ec := clear_call (arguments r t) ((natBits t).reverse ++ (natBits r).reverse) (putRead default (readLast t))
  obtain ⟨w, es⟩ := core_call r t
  have ee := ((((((start_call (input r t)).trans er).trans et).trans ec).trans
    (seed_call r t _)).trans es).trans (sign_call ((r : ℤ) - t) w)
  have hall := (ee.trans (emit_call ((r : ℤ) - t))).trans (suffix_call ((r : ℤ) - t))
  have hf (bits : Bits) : state emptyCore [] [] [] bits = Function.update (fun _ => []) outputSlot bits := by
    funext j; cases j <;> simp [state, emptyCore]
  rw [format_eq, hf] at hall
  apply hall.mono
  simp only [readFee, List.length_append, List.length_reverse, List.length_nil, Nat.add_zero]
  unfold budget input
  simp only [List.length_append]
  ring_nf
  omega

def widthBudget (r t : ℕ) : ℕ := 100 * (1 + (input r t).length)

theorem budget_bound (r t : ℕ) : budget r t ≤ 2000 * widthBudget r t ^ 2 := by
  let N := (input r t).length
  let W := widthBudget r t
  let w := r.bits.length + t.bits.length
  let m := ((r : ℤ) - t).natAbs.bits.length
  have hW : W = 100 * (1 + N) := rfl
  have hw : w ≤ N := by
    dsimp [w, N, input]
    simp only [List.length_append, natBits_length]
    omega
  have hmax : max r.bits.length t.bits.length ≤ N := by dsimp [w] at hw; omega
  have hh : PaidCanonicalIntegerDifferenceModel.height r t ≤ 13 * N + 24 := by
    unfold PaidCanonicalIntegerDifferenceModel.height PaidCanonicalIntegerDifferenceModel.width
    dsimp [w] at hw
    omega
  have hm : m ≤ PaidCanonicalIntegerDifferenceModel.height r t :=
    PaidCanonicalIntegerDifferenceModel.magnitude_length_bound r t
  have hf : PaidCanonicalIntegerDifferenceModel.fuel r t + 2 ≤ W := by
    unfold PaidCanonicalIntegerDifferenceModel.fuel binarySignedArithmeticBudget
    dsimp [w] at hw
    omega
  have hcore : PaidCanonicalIntegerDifferenceModel.budget r t ≤ W ^ 2 := by
    unfold PaidCanonicalIntegerDifferenceModel.budget
    simpa only [pow_two] using Nat.mul_le_mul hf (show 2 * PaidCanonicalIntegerDifferenceModel.height r t + 5 ≤ W by omega)
  have hbase := Nat.pow_le_pow_left (show 1 + N ≤ W by omega) 2
  have hN2 := Nat.pow_le_pow_left (show N ≤ W by omega) 2
  have hm2 := Nat.pow_le_pow_left (show m ≤ W by omega) 2
  have he2 := Nat.pow_le_pow_left (show 2 + m ≤ W by omega) 2
  have hW2 : W ≤ W ^ 2 := Nat.le_pow (by decide)
  change 1020 * (1 + N) ^ 2 + (N ^ 2 + 3 * N + 3) + 2 * w + 7 +
    PaidCanonicalIntegerDifferenceModel.budget r t + (2 * m + 7) + emitFee m + suffixFee m ≤ 2000 * W ^ 2
  unfold emitFee suffixFee
  nlinarith only [hW, hw, hh, hm, hcore, hbase, hN2, hm2, he2, hW2]

/-- One fixed clean machine computes the canonical four fields of the integer
difference, including all negative, equal and zero-input cases. -/
theorem raw_difference :
    ∃ (q coef : ℕ) (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q + 1))), 0 < coef ∧
      ∀ r t : ℕ, Runs M (natBits r ++ natBits t)
        (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt ((r : ℤ) - t)))
        (coef * (1 + (natBits r ++ natBits t).length) ^ 2)
        (coef * (1 + (natBits r ++ natBits t).length) ^ 2) := by
  obtain ⟨q, M, C, hC, hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program rawSlot outputSlot
  refine ⟨q, 30000000 * C, M, Nat.mul_pos (by decide) hC, ?_⟩
  intro r t
  obtain ⟨ticks, hr, hc⟩ := source_exec r t
  have hh := hM (input r t) (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt ((r : ℤ) - t))) ticks default hr
  let W := widthBudget r t
  have hW : W = 100 * (1 + (input r t).length) := rfl
  have hi : 1 + (input r t).length ≤ W := by omega
  have hmag := PaidCanonicalIntegerDifferenceModel.magnitude_length_bound r t
  have hw : r.bits.length + t.bits.length ≤ (input r t).length := by
    unfold input
    simp only [List.length_append, natBits_length]
    omega
  have ho : 1 + (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt ((r : ℤ) - t))).length ≤ 3 * W := by
    rw [← format_eq, format_length]
    unfold PaidCanonicalIntegerDifferenceModel.height PaidCanonicalIntegerDifferenceModel.width at hmag
    omega
  have hi2 := Nat.pow_le_pow_left hi 2
  have ho2 := Nat.pow_le_pow_left ho 2
  have hs := budget_bound r t
  have hfee : (1 + (input r t).length) ^ 2 +
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init rawSlot (input r t).reverse) +
      (1 + (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt ((r : ℤ) - t))).length) ^ 2 ≤ 3000 * W ^ 2 := by
    change budget r t ≤ 2000 * W ^ 2 at hs
    nlinarith only [hi2, ho2, hc, hs]
  have hf := Nat.mul_le_mul_left C hfee
  have he : C * (3000 * W ^ 2) = 30000000 * C * (1 + (input r t).length) ^ 2 := by rw [hW]; ring
  rw [he] at hf
  exact runs_mono hh hf hf

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCanonicalIntegerDifference
