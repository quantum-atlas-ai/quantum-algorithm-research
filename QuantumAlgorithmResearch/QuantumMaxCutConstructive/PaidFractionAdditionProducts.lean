import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidPairMultiplication
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidSumProducts
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-!
# Three cross products for unreduced fraction addition

Three complete signed-pair products are computed in one fixed finite program.
Reading, numerator/product routing, all arithmetic, codec concatenation and
cleanup are paid; interpretation in ℚ is only a semantic theorem.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionProducts

inductive Slot where | arg (i : Fin 8) | work (k : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot) | output
  deriving DecidableEq, Fintype
inductive Label where
  | start (l : Fin 1) | read (i : Fin 8) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label) | discard (l : Fin 1)
  | emit (product : Fin 3) (i : Fin 4) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label) | reset (product : Fin 3)
  | core (product : Fin 3) (l : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Label)
  | copy1 (product : Fin 3) (l : Fin 1) | copy2 (product : Fin 3) (l : Fin 1)
  | drain (i : Fin 8) (l : Fin 1) | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Local
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local

def operands (a b c d e f g h : Bits) : Fin 8 → Bits
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | _ => h

def state (args : Fin 8 → Bits) (raw reader encoded out : Bits) : Slot → Bits
  | .arg i => args i | .work (.work .raw) => raw | .work (.work .reader) => reader
  | .work .output => encoded | .work _ => [] | .output => out

def getRead (v : Local) := v.1
def putRead (v : Local) (x : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local := (x, v.2)
def getIO (v : Local) := v.2.2
def putIO (v : Local) (x : Symbol) : Local := (v.1, v.2.1, x)

def route (product : Fin 3) : Fin 4 → Fin 8
  | 0 => match product with | 0 => 0 | 1 => 4 | _ => 2
  | 1 => match product with | 0 => 1 | 1 => 5 | _ => 3
  | 2 => match product with | 0 => 6 | 1 => 2 | _ => 6
  | _ => match product with | 0 => 7 | 1 => 3 | _ => 7

def startCode : Fin 2 → Slot | 0 => .work (.work .raw) | _ => .work (.work .reader)
def readCode (i : Fin 8) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Slot
  | .reader => .work (.work .reader) | .markers => .work (.work .markers) | .payload => .work (.work .payload)
  | .value => .arg i | .temporary => .work (.work .temp) | .output => .work .output

def emitCode (product : Fin 3) (i : Fin 4) : Fin 3 → Slot
  | 0 => .arg (route product i) | 1 => .work (.work .temp) | _ => .work (.work .raw)

def copy1Code : Fin 2 → Slot | 0 => .work .output | _ => .work (.work .raw)
def copy2Code : Fin 2 → Slot | 0 => .work (.work .raw) | _ => .output

def afterRead (i : Fin 8) : Label := if h : i.val + 1 < 8 then .read ⟨i.val + 1, h⟩ (.read .unary) else .discard 0
def afterEmit (product : Fin 3) (i : Fin 4) : Label :=
  if h : i.val + 1 < 4 then .emit product ⟨i.val + 1, h⟩ .count else .reset product
def afterCopy (product : Fin 3) : Label :=
  if h : product.val + 1 < 3 then .emit ⟨product.val + 1, h⟩ 0 .count else .drain 0 0
def afterDrain (i : Fin 8) : Label := if h : i.val + 1 < 8 then .drain ⟨i.val + 1, h⟩ 0 else .done

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .start l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.read 0 (.read .unary)) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .read i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (readCode i) (Label.read i) (afterRead i) getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
  | .discard l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => .work .output) Label.discard (.emit 0 0 .count) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .emit product i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (emitCode product i) (Label.emit product i) (afterEmit product i) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l)
  | .reset product => .load (fun _ => default) (.goto (fun _ => .core product (.start 0)))
  | .core product l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.work (Label.core product) (.copy1 product 0) id (fun _ x => x) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.program l)
  | .copy1 product l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt copy1Code (Label.copy1 product) (.copy2 product 0) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .copy2 product l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt copy2Code (Label.copy2 product) (afterCopy product) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .drain i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => .arg i) (Label.drain i) (afterDrain i) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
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

private theorem lift {K Λ σ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label) (ret : Label)
    (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v x, get (put v x) = x) (hp : ∀ v x y, put (put v x) y = put v y)
    (hs : ∀ v, put v (get v) = v)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (v : Local) (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ) (budget : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l, get v, s⟩ ⟨none, last, t⟩ budget)
    (hS : ∀ k, S (code k) = s k) (hT : ∀ k, T (code k) = t k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), v, S⟩ ⟨some ret, put v last, T⟩ budget := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hn, hnc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
    hg hp M program hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hs, hi, hf] using hn
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi] using hnc.trans_le hc

private theorem startCode_inj  : Function.Injective (startCode) := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all [startCode]

private theorem readCode_inj (i : Fin 8) : Function.Injective (readCode i) := by
  intro x y h
  cases x <;> cases y <;> simp_all [readCode]

private theorem emitCode_inj (product : Fin 3) (i : Fin 4) : Function.Injective (emitCode product i) := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all [emitCode]

private theorem copy1Code_inj  : Function.Injective (copy1Code) := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all [copy1Code]

private theorem copy2Code_inj  : Function.Injective (copy2Code) := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all [copy2Code]

def input (a b c d e f g h : ℕ) : Bits :=
  natBits a ++ (natBits b ++ (natBits c ++ (natBits d ++
    (natBits e ++ (natBits f ++ (natBits g ++ natBits h))))))
def output (a b c d e f g h : ℕ) : Bits :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.output a b g h ++
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.output e f c d ++ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.output c d g h)
def readLast (n : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local := ((true, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none), none)

theorem start_call (bits : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.start 0), v, state (operands [] [] [] [] [] [] [] []) bits.reverse [] [] []⟩
      ⟨some (.read 0 (.read .unary)), putIO v none, state (operands [] [] [] [] [] [] [] []) [] bits [] []⟩
      (20 * (1 + bits.length) ^ 2) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] (getIO v)
  simp only [List.length_reverse, List.length_nil, Nat.add_zero, List.reverse_reverse, List.append_nil] at hr hc
  refine lift startCode startCode_inj Label.start (.read 0 (.read .unary))
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) v _ _ _ _ _ _ _
    ⟨bits.length + 1, hr, hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj
    cases j with
    | arg i => rfl
    | output => rfl
    | work k =>
      cases k with
      | arg i => rfl
      | output => rfl
      | work k => cases k <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim


theorem read_call (i : Fin 8) (n : ℕ) (tail encoded : Bits) (args : Fin 8 → Bits) (v : Local)
    (harg : args i = []) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read i (.read .unary)), v, state args [] (natBits n ++ tail) encoded []⟩
      ⟨some (afterRead i), putRead v (readLast n),
        state (Function.update args i n.bits) [] tail ((natBits n).reverse ++ encoded) []⟩
      (500 * (1 + (natBits n ++ tail).length + encoded.length) ^ 2) := by
  obtain ⟨ticks, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete n tail encoded (getRead v)
  refine lift (readCode i) (readCode_inj i) (Label.read i) (afterRead i)
    getRead putRead (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _ => rfl) v _ _ _ _ _ _ _ ⟨ticks, hr, hc⟩ ?_ ?_ ?_
  · intro k; cases k <;> simp [readCode, state, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store, harg]
  · intro k; cases k <;> simp [readCode, state, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store]
  · intro j hj
    cases j with
    | arg j =>
      have h : i ≠ j := fun he => hj .value (by simp [readCode, he])
      simp [state, Ne.symm h]
    | output => rfl
    | work k =>
      cases k with
      | arg i => rfl
      | output => exact (hj .output rfl).elim
      | work k => cases k <;> first | rfl | exact (hj .reader rfl).elim


theorem discard_call (args : Fin 8 → Bits) (encoded : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.discard 0), v, state args [] [] encoded []⟩
      ⟨some (.emit 0 0 .count), putIO v none, state args [] [] [] []⟩
      (encoded.length ^ 2 + 3 * encoded.length + 3) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run encoded (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock encoded (getIO v)
  refine lift (fun _ : Fin 1 => .work .output) (fun _ _ _ => Subsingleton.elim _ _) Label.discard (.emit 0 0 .count)
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _ => rfl) v _ _ _ _ _ _ _ ⟨encoded.length + 1, hr, hc.le⟩ ?_ ?_ ?_
  · intro k; fin_cases k; rfl
  · intro k; fin_cases k; rfl
  · intro j hj
    cases j with
    | arg i => rfl
    | output => rfl
    | work k =>
      cases k with
      | arg i => rfl
      | output => exact (hj 0 rfl).elim
      | work k => cases k <;> rfl


theorem emit_call (product : Fin 3) (i : Fin 4) (n : ℕ) (args : Fin 8 → Bits) (raw out : Bits) (v : Local)
    (harg : args (route product i) = n.bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.emit product i .count), v, state args raw [] [] out⟩
      ⟨some (afterEmit product i), putIO v none, state args ((natBits n).reverse ++ raw) [] [] out⟩
      (100 * (1 + n.bits.length + raw.length) ^ 2) := by
  have hr := (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.complete n raw (getIO v)).1
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.clock_bound n raw (getIO v)
  refine lift (emitCode product i) (emitCode_inj product i) (Label.emit product i) (afterEmit product i)
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program (fun _ => rfl) v _ _ _ _ _ _ _ ⟨4 * n.bits.length + 5, hr, hc⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> simp [emitCode, state, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple, harg]
  · intro k; fin_cases k <;> simp [emitCode, state, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple, harg]
  · intro j hj
    cases j with
    | arg j => rfl
    | output => rfl
    | work k =>
      cases k with
      | arg i => rfl
      | output => rfl
      | work k => cases k <;> first | rfl | exact (hj 2 rfl).elim


theorem reset_call (product : Fin 3) (args : Fin 8 → Bits) (raw out : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.reset product), v, state args raw [] [] out⟩
      ⟨some (.core product (.start 0)), default, state args raw [] [] out⟩ 1 := ⟨1, rfl, le_rfl⟩

theorem core_call (product : Fin 3) (a b c d : ℕ) (args : Fin 8 → Bits) (out : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.core product (.start 0)), default, state args (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input a b c d).reverse [] [] out⟩
      ⟨some (.copy1 product 0), default, state args [] [] (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.output a b c d).reverse out⟩
      (1000000 * (1 + (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input a b c d).length) ^ 3) := by
  have e := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.source_exec a b c d
  have he : (TM2.init (.work .raw) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input a b c d).reverse : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Config) =
      ⟨some (.start 0), default, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.state (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.operands [] [] [] [])
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input a b c d).reverse [] [] []⟩ := by
    have hs : Function.update (fun _ => []) (.work .raw) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input a b c d).reverse =
        Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.state (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.operands [] [] [] [])
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input a b c d).reverse [] [] [] := by
      funext j
      cases j with
      | arg i => fin_cases i <;> simp [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.state, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.operands]
      | output => simp [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.state]
      | work k => cases k <;> simp [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.state]
    change (⟨some (.start 0), default, Function.update (fun _ => []) (.work .raw) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input a b c d).reverse⟩ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Config) = _
    rw [hs]
  rw [he] at e
  refine lift Slot.work (fun _ _ h => Slot.work.inj h) (Label.core product) (.copy1 product 0)
    id (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.program (fun _ => rfl) default _ _ _ _ _ _ _ e ?_ ?_ ?_
  · intro k
    cases k with
    | arg i => fin_cases i <;> rfl
    | output => rfl
    | work k => cases k <;> rfl
  · intro k
    cases k with
    | arg i => fin_cases i <;> rfl
    | output => rfl
    | work k => cases k <;> rfl
  · intro j hj
    cases j with
    | arg i => rfl
    | output => rfl
    | work k => exact (hj k rfl).elim

theorem copy1_call (product : Fin 3) (args : Fin 8 → Bits) (bits out : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.copy1 product 0), v, state args [] [] bits.reverse out⟩
      ⟨some (.copy2 product 0), putIO v none, state args bits [] [] out⟩
      (bits.length * (2 * bits.length + 5) + 3) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] (getIO v)
  simp only [List.length_reverse, List.length_nil, Nat.add_zero, List.reverse_reverse, List.append_nil] at hr hc
  refine lift copy1Code copy1Code_inj (Label.copy1 product) (.copy2 product 0)
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) v _ _ _ _ _ _ _ ⟨bits.length + 1, hr, hc.le⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj
    cases j with
    | arg i => rfl
    | output => rfl
    | work k =>
      cases k with
      | arg i => rfl
      | output => exact (hj 0 rfl).elim
      | work k => cases k <;> first | rfl | exact (hj 1 rfl).elim


theorem copy2_call (product : Fin 3) (args : Fin 8 → Bits) (bits out : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.copy2 product 0), v, state args bits [] [] out⟩
      ⟨some (afterCopy product), putIO v none, state args [] [] [] (bits.reverse ++ out)⟩
      (bits.length * (2 * (bits.length + out.length) + 5) + 3) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits out (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits out (getIO v)
  refine lift copy2Code copy2Code_inj (Label.copy2 product) (afterCopy product)
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) v _ _ _ _ _ _ _ ⟨bits.length + 1, hr, hc.le⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj
    cases j with
    | arg i => rfl
    | output => exact (hj 1 rfl).elim
    | work k =>
      cases k with
      | arg i => rfl
      | output => rfl
      | work k => cases k <;> first | rfl | exact (hj 0 rfl).elim


theorem drain_call (i : Fin 8) (args : Fin 8 → Bits) (out : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.drain i 0), v, state args [] [] [] out⟩
      ⟨some (afterDrain i), putIO v none, state (Function.update args i []) [] [] [] out⟩
      ((args i).length ^ 2 + 3 * (args i).length + 3) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run (args i) (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock (args i) (getIO v)
  refine lift (fun _ : Fin 1 => .arg i) (fun _ _ _ => Subsingleton.elim _ _) (Label.drain i) (afterDrain i)
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _ => rfl) v _ _ _ _ _ _ _ ⟨(args i).length + 1, hr, hc.le⟩ ?_ ?_ ?_
  · intro k; fin_cases k; rfl
  · intro k; fin_cases k; simp [state]
  · intro j hj
    cases j with
    | arg j =>
      have h : i ≠ j := fun he => hj 0 (by simp [he])
      simp [state, Ne.symm h]
    | output => rfl
    | work k =>
      cases k with
      | arg i => rfl
      | output => rfl
      | work k => cases k <;> rfl



private theorem sq_cube {m L : ℕ} (h : m ≤ L) : (1 + m) ^ 2 ≤ (1 + L) ^ 3 :=
  (Nat.pow_le_pow_left (Nat.add_le_add_left h 1) 2).trans
    (Nat.pow_le_pow_right (by omega : 0 < 1 + L) (by decide : 2 ≤ 3))

private theorem sq_fee (c r t L : ℕ) (h : r + t ≤ L) :
    c * (1 + r + t) ^ 2 ≤ c * (1 + L) ^ 3 := by
  simpa only [Nat.add_assoc] using Nat.mul_le_mul_left c (sq_cube h)

private theorem double_fee (c r t L : ℕ) (h : r + t ≤ 2 * L) :
    c * (1 + r + t) ^ 2 ≤ (4 * c) * (1 + L) ^ 3 := by
  have h1 := Nat.pow_le_pow_left (show 1 + r + t ≤ 2 * (1 + L) by omega) 2
  have hs := sq_cube (le_refl L)
  have hh : (1 + r + t) ^ 2 ≤ 4 * (1 + L) ^ 3 := by nlinarith only [h1, hs]
  exact (Nat.mul_le_mul_left c hh).trans_eq (by ring)

private theorem drain_fee {m L : ℕ} (h : m ≤ L) :
    m ^ 2 + 3 * m + 3 ≤ 10 * (1 + L) ^ 3 := by
  have hs := sq_cube h
  have hp : 0 < (1 + L) ^ 3 := by positivity
  nlinarith only [hs, hp]

private theorem transfer_fee {m t L : ℕ} (h : m + t ≤ 8 * (1 + L)) :
    m * (2 * (m + t) + 5) + 3 ≤ 300 * (1 + L) ^ 3 := by
  have hm : m ≤ 8 * (1 + L) := by omega
  have ht : 2 * (m + t) + 5 ≤ 21 * (1 + L) := by omega
  have hh := Nat.mul_le_mul hm ht
  have hs := sq_cube (le_refl L)
  have hp : 0 < (1 + L) ^ 3 := by positivity
  nlinarith only [hh, hs, hp]

def stream (product : Fin 3) (ns : Fin 8 → ℕ) : Bits :=
  natBits (ns (route product 0)) ++ (natBits (ns (route product 1)) ++
    (natBits (ns (route product 2)) ++ natBits (ns (route product 3))))

/-- Actual four readonly original-codec emissions, preserving every operand
and the saved output; the order is fixed finite control, not external routing. -/
theorem emit_four (product : Fin 3) (ns : Fin 8 → ℕ) (args : Fin 8 → Bits) (out : Bits) (v : Local)
    (hargs : ∀ i, args i = (ns i).bits) (L : ℕ)
    (hn : ∀ i, (ns i).bits.length ≤ L) (hl : (stream product ns).length ≤ L) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.emit product 0 .count), v, state args [] [] [] out⟩
      ⟨some (.reset product), putIO v none, state args (stream product ns).reverse [] [] out⟩
      (1600 * (1 + L) ^ 3) := by
  let u0 := natBits (ns (route product 0))
  let u1 := natBits (ns (route product 1))
  let u2 := natBits (ns (route product 2))
  have hp1 : (u0.reverse).length ≤ L := by simp only [stream, List.length_append] at hl; simp only [u0, List.length_reverse]; omega
  have hp2 : (u0 ++ u1).reverse.length ≤ L := by simp only [stream, List.length_append] at hl; simp only [u0, u1, List.length_reverse, List.length_append]; omega
  have hp3 : (u0 ++ (u1 ++ u2)).reverse.length ≤ L := by simp only [stream, List.length_append] at hl; simp only [u0, u1, u2, List.length_reverse, List.length_append]; omega
  have e0 := (emit_call product 0 (ns (route product 0)) args [] out v (hargs _)).mono
    (double_fee 100 _ _ L (by simp only [List.length_nil, Nat.add_zero]; have h := hn (route product 0); omega))
  have e1 := (emit_call product 1 (ns (route product 1)) args u0.reverse out (putIO v none) (hargs _)).mono
    (double_fee 100 _ _ L (by have h := hn (route product 1); omega))
  have e2 := (emit_call product 2 (ns (route product 2)) args (u0 ++ u1).reverse out (putIO v none) (hargs _)).mono
    (double_fee 100 _ _ L (by have h := hn (route product 2); omega))
  have e3 := (emit_call product 3 (ns (route product 3)) args (u0 ++ (u1 ++ u2)).reverse out (putIO v none) (hargs _)).mono
    (double_fee 100 _ _ L (by have h := hn (route product 3); omega))
  simp only [List.append_nil] at e0
  simp only [List.reverse_append, List.append_assoc] at e2 e3
  have e := ((e0.trans e1).trans e2).trans e3
  have he := e.mono (show ((400 * (1 + L) ^ 3 + 400 * (1 + L) ^ 3) + 400 * (1 + L) ^ 3) + 400 * (1 + L) ^ 3 ≤ 1600 * (1 + L) ^ 3 by omega)
  simpa [u0, u1, u2, stream, List.reverse_append, List.append_assoc, afterEmit, putIO] using he

def naturals (a b c d e f g h : ℕ) : Fin 8 → ℕ
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | _ => h

theorem output_length (a b c d e f g h : ℕ) :
    (output a b c d e f g h).length ≤ 8 * (input a b c d e f g h).length + 6 := by
  have hp := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.pair_output_length a b g h
  have hn := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.pair_output_length e f c d
  have hd := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.pair_output_length c d g h
  simp only [output, input, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input_length, List.length_append] at *
  omega

/-- All eight original inputs, routing, both signed-pair products and four
canonical output fields occur in one run with all 28 scratch banks empty. -/
theorem source_exec (a b c d e f g h : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init (.work (.work .raw)) (input a b c d e f g h).reverse)
      ⟨none, default, state (operands [] [] [] [] [] [] [] []) [] [] [] (output a b c d e f g h).reverse⟩
      (10000000 * (1 + (input a b c d e f g h).length) ^ 3) := by
  let bits := input a b c d e f g h
  let L := bits.length
  let ns := naturals a b c d e f g h
  let args := operands a.bits b.bits c.bits d.bits e.bits f.bits g.bits h.bits
  let a0 := operands [] [] [] [] [] [] [] []
  let a1 := Function.update a0 0 a.bits
  let a2 := Function.update a1 1 b.bits
  let a3 := Function.update a2 2 c.bits
  let a4 := Function.update a3 3 d.bits
  let a5 := Function.update a4 4 e.bits
  let a6 := Function.update a5 5 f.bits
  let a7 := Function.update a6 6 g.bits
  let a8 := Function.update a7 7 h.bits
  let v1 := putRead (putIO default none) (readLast a)
  let v2 := putRead v1 (readLast b)
  let v3 := putRead v2 (readLast c)
  let v4 := putRead v3 (readLast d)
  let v5 := putRead v4 (readLast e)
  let v6 := putRead v5 (readLast f)
  let v7 := putRead v6 (readLast g)
  let v8 := putRead v7 (readLast h)
  have hlen : L = (natBits a).length + (natBits b).length + (natBits c).length + (natBits d).length +
      (natBits e).length + (natBits f).length + (natBits g).length + (natBits h).length := by
    simp only [L, bits, input, List.length_append]
    omega
  have hns : ∀ i, (ns i).bits.length ≤ L := by
    intro i
    fin_cases i <;> simp [ns, naturals] <;> simp only [natBits_length] at hlen <;> omega
  have hs0 : (stream 0 ns).length ≤ L := by simp [stream, route, ns, naturals]; omega
  have hs1 : (stream 1 ns).length ≤ L := by simp [stream, route, ns, naturals]; omega
  have hs2 : (stream 2 ns).length ≤ L := by simp [stream, route, ns, naturals]; omega
  have hpL : (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input a b g h).length ≤ L := by
    simpa [stream, route, ns, naturals, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input,
      Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input_length, List.length_append, Nat.add_assoc] using hs0
  have hnL : (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input e f c d).length ≤ L := by
    simpa [stream, route, ns, naturals, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input,
      Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input_length, List.length_append, Nat.add_assoc] using hs1
  have hdL : (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input c d g h).length ≤ L := by
    simpa [stream, route, ns, naturals, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input,
      Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input_length, List.length_append, Nat.add_assoc] using hs2
  have e0 := (start_call bits default).mono (Nat.mul_le_mul_left 20 (sq_cube (le_refl L)))
  have e1 := (read_call 0 a (natBits b ++ natBits c ++ natBits d ++ natBits e ++ natBits f ++ natBits g ++ natBits h) [] a0 (putIO default none) (by rfl)).mono
    (sq_fee 500 _ _ L (by simp only [List.length_append, List.length_nil]; omega))
  have e2 := (read_call 1 b (natBits c ++ natBits d ++ natBits e ++ natBits f ++ natBits g ++ natBits h) (natBits a).reverse a1 v1 (by rfl)).mono
    (sq_fee 500 _ _ L (by simp only [List.length_append, List.length_reverse]; omega))
  have e3 := (read_call 2 c (natBits d ++ natBits e ++ natBits f ++ natBits g ++ natBits h) (natBits a ++ natBits b).reverse a2 v2 (by rfl)).mono
    (sq_fee 500 _ _ L (by simp only [List.length_append, List.length_reverse]; omega))
  have e4 := (read_call 3 d (natBits e ++ natBits f ++ natBits g ++ natBits h) (natBits a ++ natBits b ++ natBits c).reverse a3 v3 (by rfl)).mono
    (sq_fee 500 _ _ L (by simp only [List.length_append, List.length_reverse]; omega))
  have e5 := (read_call 4 e (natBits f ++ natBits g ++ natBits h) (natBits a ++ natBits b ++ natBits c ++ natBits d).reverse a4 v4 (by rfl)).mono
    (sq_fee 500 _ _ L (by simp only [List.length_append, List.length_reverse]; omega))
  have e6 := (read_call 5 f (natBits g ++ natBits h) (natBits a ++ natBits b ++ natBits c ++ natBits d ++ natBits e).reverse a5 v5 (by rfl)).mono
    (sq_fee 500 _ _ L (by simp only [List.length_append, List.length_reverse]; omega))
  have e7 := (read_call 6 g (natBits h) (natBits a ++ natBits b ++ natBits c ++ natBits d ++ natBits e ++ natBits f).reverse a6 v6 (by rfl)).mono
    (sq_fee 500 _ _ L (by simp only [List.length_append, List.length_reverse]; omega))
  have e8 := (read_call 7 h (([] : Bits)) (natBits a ++ natBits b ++ natBits c ++ natBits d ++ natBits e ++ natBits f ++ natBits g).reverse a7 v7 (by rfl)).mono
    (sq_fee 500 _ _ L (by simp only [List.length_append, List.length_reverse, List.length_nil]; omega))
  simp only [List.append_nil, List.reverse_append, List.append_assoc] at e1 e2 e3 e4 e5 e6 e7 e8
  have er1 := e0.trans e1
  have er2 := er1.trans e2
  have er3 := er2.trans e3
  have er4 := er3.trans e4
  have er5 := er4.trans e5
  have er6 := er5.trans e6
  have er7 := er6.trans e7
  have er8 := er7.trans e8
  have ha8 : a8 = args := by funext i; fin_cases i <;> rfl
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ ⟨some (.discard 0), v8, state a8 [] [] _ []⟩ _ at er8
  rw [ha8] at er8
  simp only [← List.reverse_append] at er8
  simp only [List.append_assoc] at er8
  have ed := (discard_call args bits.reverse v8).mono (drain_fee (show bits.reverse.length ≤ L by simp only [List.length_reverse]; exact le_refl _))
  have ee0 := emit_four 0 ns args [] v8 (by intro i; fin_cases i <;> rfl) L hns hs0
  have ez0 := reset_call 0 args (stream 0 ns).reverse [] v8
  have ec0 := (core_call 0 a b g h args []).mono
    (Nat.mul_le_mul_left 1000000 (Nat.pow_le_pow_left (Nat.add_le_add_left hpL 1) 3))
  let P := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.output a b g h
  let N := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.output e f c d
  let D := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.output c d g h
  have hout := output_length a b c d e f g h
  change (P ++ (N ++ D)).length ≤ 8 * L + 6 at hout
  have hp : P.length ≤ 8 * (1 + L) := by simp only [List.length_append] at hout; omega
  have hn : N.length + P.reverse.length ≤ 8 * (1 + L) := by simp only [List.length_append] at hout; simp only [List.length_reverse]; omega
  have hd : D.length + N.reverse.length + P.reverse.length ≤ 8 * (1 + L) := by simp only [List.length_append] at hout; simp only [List.length_reverse]; omega
  have ej0 := (copy1_call 0 args P [] default).mono
    (by simpa only [Nat.add_zero] using transfer_fee (show P.length + 0 ≤ 8 * (1 + L) by omega))
  have ej1 := (copy2_call 0 args P [] default).mono (transfer_fee (show P.length + [].length ≤ 8 * (1 + L) by simpa only [List.length_nil, Nat.add_zero] using hp))
  simp only [List.append_nil] at ej1
  have ee1 := emit_four 1 ns args P.reverse default (by intro i; fin_cases i <;> rfl) L hns hs1
  have ez1 := reset_call 1 args (stream 1 ns).reverse P.reverse default
  have ec1 := (core_call 1 e f c d args P.reverse).mono
    (Nat.mul_le_mul_left 1000000 (Nat.pow_le_pow_left (Nat.add_le_add_left hnL 1) 3))
  have ej2 := (copy1_call 1 args N P.reverse default).mono
    (by simpa only [Nat.add_zero] using transfer_fee (show N.length + 0 ≤ 8 * (1 + L) by omega))
  have ej3 := (copy2_call 1 args N P.reverse default).mono (transfer_fee hn)
  have ee2 := emit_four 2 ns args (N.reverse ++ P.reverse) default (by intro i; fin_cases i <;> rfl) L hns hs2
  have ez2 := reset_call 2 args (stream 2 ns).reverse (N.reverse ++ P.reverse) default
  have ec2 := (core_call 2 c d g h args (N.reverse ++ P.reverse)).mono
    (Nat.mul_le_mul_left 1000000 (Nat.pow_le_pow_left (Nat.add_le_add_left hdL 1) 3))
  have ej4 := (copy1_call 2 args D (N.reverse ++ P.reverse) default).mono
    (by simpa only [Nat.add_zero] using transfer_fee (show D.length + 0 ≤ 8 * (1 + L) by omega))
  have hdt : D.length + (N.reverse ++ P.reverse).length ≤ 8 * (1 + L) := by
    simpa only [List.length_append, Nat.add_assoc] using hd
  have ej5 := (copy2_call 2 args D (N.reverse ++ P.reverse) default).mono
    (transfer_fee (L := L) hdt)
  let d1 := Function.update args 0 []
  let d2 := Function.update d1 1 []
  let d3 := Function.update d2 2 []
  let d4 := Function.update d3 3 []
  let d5 := Function.update d4 4 []
  let d6 := Function.update d5 5 []
  let d7 := Function.update d6 6 []
  have ep0 := (drain_call 0 args (D.reverse ++ N.reverse ++ P.reverse) default).mono (drain_fee (hns 0))
  have ep1 := (drain_call 1 d1 (D.reverse ++ N.reverse ++ P.reverse) default).mono (drain_fee (hns 1))
  have ep2 := (drain_call 2 d2 (D.reverse ++ N.reverse ++ P.reverse) default).mono (drain_fee (hns 2))
  have ep3 := (drain_call 3 d3 (D.reverse ++ N.reverse ++ P.reverse) default).mono (drain_fee (hns 3))
  have ep4 := (drain_call 4 d4 (D.reverse ++ N.reverse ++ P.reverse) default).mono (drain_fee (hns 4))
  have ep5 := (drain_call 5 d5 (D.reverse ++ N.reverse ++ P.reverse) default).mono (drain_fee (hns 5))
  have ep6 := (drain_call 6 d6 (D.reverse ++ N.reverse ++ P.reverse) default).mono (drain_fee (hns 6))
  have ep7 := (drain_call 7 d7 (D.reverse ++ N.reverse ++ P.reverse) default).mono (drain_fee (hns 7))
  have hd : Function.update d7 7 [] = a0 := by funext i; fin_cases i <;> rfl
  have eclear := (((((((ep0.trans ep1).trans ep2).trans ep3).trans ep4).trans ep5).trans ep6).trans ep7)
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ ⟨some .done, default, state (Function.update d7 7 []) [] [] [] (D.reverse ++ N.reverse ++ P.reverse)⟩ _ at eclear
  rw [hd] at eclear
  have efin : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .done, default, state a0 [] [] [] (D.reverse ++ N.reverse ++ P.reverse)⟩
      ⟨none, default, state a0 [] [] [] (D.reverse ++ N.reverse ++ P.reverse)⟩ 1 := ⟨1, rfl, le_rfl⟩
  have r0 := er8.trans ed
  have r1 := r0.trans ee0
  have r2 := r1.trans ez0
  have r3 := r2.trans ec0
  have r4 := r3.trans ej0
  have r5 := r4.trans ej1
  have r6 := r5.trans ee1
  have r7 := r6.trans ez1
  have r8 := r7.trans ec1
  have r9 := r8.trans ej2
  have r10 := r9.trans ej3
  have r11 := r10.trans ee2
  have r12 := r11.trans ez2
  have r13 := r12.trans ec2
  have r14 := r13.trans ej4
  have r15 := r14.trans ej5
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _
    ⟨some (.drain 0 0), default,
      state args [] [] [] (D.reverse ++ (N.reverse ++ P.reverse))⟩ _ at r15
  simp only [List.append_assoc] at eclear
  have r16 := r15.trans eclear
  simp only [List.append_assoc] at efin
  have run := r16.trans efin
  have hi : (TM2.init (.work (.work .raw)) bits.reverse : Config) =
      ⟨some (.start 0), default, state a0 bits.reverse [] [] []⟩ := by
    have hS : Function.update (fun _ => []) (.work (.work .raw)) bits.reverse = state a0 bits.reverse [] [] [] := by
      funext j
      cases j with
      | arg i => fin_cases i <;> simp [state, a0, operands]
      | output => simp [state]
      | work k =>
        cases k with
        | arg i => simp [state]
        | output => simp [state]
        | work k => cases k <;> simp [state]
    change (⟨some (.start 0), default, Function.update (fun _ => []) (.work (.work .raw)) bits.reverse⟩ : Config) = _
    rw [hS]
  have he := run.mono (show _ ≤ 10000000 * (1 + L) ^ 3 by
    have hp : 0 < (1 + L) ^ 3 := by positivity
    omega)
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init (.work (.work .raw)) bits.reverse)
    ⟨none, default, state a0 [] [] [] (output a b c d e f g h).reverse⟩ (10000000 * (1 + L) ^ 3)
  rw [hi]
  simpa only [output, P, N, D, List.reverse_append, List.append_assoc] using he


/-- One fixed machine reads all eight original fields and returns all four
product fields, paying numerator/denominator routing and complete arithmetic. -/
theorem raw_product :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧ ∀ a b c d e f g h : ℕ,
      Runs M (input a b c d e f g h) (output a b c d e f g h)
        (coef * (1 + (input a b c d e f g h).length) ^ 3)
        (coef * (1 + (input a b c d e f g h).length) ^ 3) := by
  obtain ⟨q, M, C, hC, hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program (.work (.work .raw)) Slot.output
  refine ⟨q, 20000000 * C, M, Nat.mul_pos (by decide) hC, ?_⟩
  intro a b c d e f g h
  obtain ⟨steps, hr, hc⟩ := source_exec a b c d e f g h
  have he (bits : Bits) : state (operands [] [] [] [] [] [] [] []) [] [] [] bits =
      Function.update (fun _ => []) Slot.output bits := by
    funext j
    cases j with
    | arg i => fin_cases i <;> simp [state, operands]
    | output => simp [state]
    | work k =>
      cases k with
      | arg i => simp [state]
      | output => simp [state]
      | work k => cases k <;> simp [state]
  rw [he] at hr
  have hh := hM (input a b c d e f g h) (output a b c d e f g h) steps default hr
  have hout : 1 + (output a b c d e f g h).length ≤ 9 * (1 + (input a b c d e f g h).length) := by
    have h := output_length a b c d e f g h
    omega
  have hout2 := Nat.pow_le_pow_left hout 2
  have h23 := Nat.pow_le_pow_right (show 0 < 1 + (input a b c d e f g h).length by omega) (by decide : 2 ≤ 3)
  have hb : C * ((1 + (input a b c d e f g h).length) ^ 2 +
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program steps (TM2.init (.work (.work .raw)) (input a b c d e f g h).reverse) +
      (1 + (output a b c d e f g h).length) ^ 2) ≤
      20000000 * C * (1 + (input a b c d e f g h).length) ^ 3 := by
    have hm : (1 + (input a b c d e f g h).length) ^ 2 +
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program steps (TM2.init (.work (.work .raw)) (input a b c d e f g h).reverse) +
        (1 + (output a b c d e f g h).length) ^ 2 ≤
      20000000 * (1 + (input a b c d e f g h).length) ^ 3 := by
      nlinarith only [hc, hout2, h23]
    exact (Nat.mul_le_mul_left C hm).trans_eq (by ring)
  exact runs_mono hh hb hb


end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionProducts
