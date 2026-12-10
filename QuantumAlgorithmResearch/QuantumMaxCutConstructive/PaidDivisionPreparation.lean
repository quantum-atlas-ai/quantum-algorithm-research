import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidFractionInverse
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionMultiplication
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

/-!
# Physical preparation of the original inputs to rational division

Read eight original natural fields, retaining the first fraction's codec and
routing the second to the actual total inverse. Every temporary payload is
drained after its read. Inverse output is physically joined to the retained
first fraction. This produces the exact tape consumed by paid multiplication.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDivisionPreparation

inductive Slot where | raw | reader | markers | payload | value | temp | inverse (k : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Slot) | output
  deriving DecidableEq, Fintype
inductive Label where
  | start (l : Fin 1) | read (i : Fin 8) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label) | drain (i : Fin 8) (l : Fin 1)
  | reset | inverse (l : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Label) | join1 (l : Fin 1) | join2 (l : Fin 1) | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Local
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local

def state (raw reader value inverseRaw inverseOut out : Bits) : Slot → Bits
  | .raw => raw | .reader => reader | .value => value
  | .inverse .raw => inverseRaw | .inverse .output => inverseOut | .output => out
  | _ => []

def getRead (v : Local) := v.1
def putRead (v : Local) (x : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local := (x, v.2)
def getIO (v : Local) := v.1.2
def putIO (v : Local) (x : Symbol) : Local := ((v.1.1, x), v.2)

def startCode : Fin 2 → Slot | 0 => .raw | _ => .reader
def readCode (i : Fin 8) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Slot
  | .reader => .reader | .markers => .markers | .payload => .payload | .value => .value
  | .temporary => .temp | .output => if i.val < 4 then .output else .inverse .raw

def join1Code : Fin 2 → Slot | 0 => .inverse .output | _ => .reader
def join2Code : Fin 2 → Slot | 0 => .reader | _ => .output

def afterDrain (i : Fin 8) : Label := if h : i.val + 1 < 8 then .read ⟨i.val + 1, h⟩ (.read .unary) else .reset

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .start l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.read 0 (.read .unary)) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .read i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (readCode i) (Label.read i) (.drain i 0) getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
  | .drain i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => .value) (Label.drain i) (afterDrain i) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .reset => .load (fun _ => default) (.goto (fun _ => .inverse (.start 0)))
  | .inverse l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.inverse Label.inverse (.join1 0) id (fun _ x => x) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.program l)
  | .join1 l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt join1Code Label.join1 (.join2 0) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .join2 l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt join2Code Label.join2 .done getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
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
  fin_cases i <;> cases x <;> cases y <;> simp_all [readCode]

private theorem join1Code_inj  : Function.Injective (join1Code) := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all [join1Code]

private theorem join2Code_inj  : Function.Injective (join2Code) := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all [join2Code]

def firstFields (a b c d : ℕ) : Bits := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input a b c d
def input (a b c d e f g h : ℕ) : Bits := PaidFractionMultiplication.input a b c d e f g h
def output (a b c d e f g h : ℕ) : Bits := firstFields a b c d ++ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output e f g h

def readLast (n : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local := ((true, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none), none)

theorem start_call (bits : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.start 0), v, state bits.reverse [] [] [] [] []⟩
      ⟨some (.read 0 (.read .unary)), putIO v none, state [] bits [] [] [] []⟩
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
    | inverse k => cases k <;> rfl
    | _ => first | rfl | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim

theorem read_call (i : Fin 8) (n : ℕ) (tail a b : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read i (.read .unary)), v, state [] (natBits n ++ tail) [] b [] a⟩
      ⟨some (.drain i 0), putRead v (readLast n), state [] tail n.bits
        (if i.val < 4 then b else (natBits n).reverse ++ b) []
        (if i.val < 4 then (natBits n).reverse ++ a else a)⟩
      (500 * (1 + (natBits n ++ tail).length + a.length + b.length) ^ 2) := by
  obtain ⟨ticks, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete n tail (if i.val < 4 then a else b) (getRead v)
  have hl : (if i.val < 4 then a else b).length ≤ a.length + b.length := by split_ifs <;> omega
  have hb := Nat.mul_le_mul_left 500 (Nat.pow_le_pow_left (Nat.add_le_add_left hl (1 + (natBits n ++ tail).length)) 2)
  refine lift (readCode i) (readCode_inj i) (Label.read i) (.drain i 0)
    getRead putRead (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _ => rfl) v _ _ _ _ _ _ _ ⟨ticks, hr, hc.trans (by simpa only [Nat.add_assoc] using hb)⟩ ?_ ?_ ?_
  · intro k; fin_cases i <;> cases k <;> rfl
  · intro k; fin_cases i <;> cases k <;> rfl
  · intro j hj
    fin_cases i <;> cases j with
    | inverse k => cases k <;> first | rfl | exact (hj .output rfl).elim
    | _ => first | rfl | exact (hj .reader rfl).elim | exact (hj .value rfl).elim | exact (hj .output rfl).elim

theorem drain_call (i : Fin 8) (bits reader a b : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.drain i 0), v, state [] reader bits b [] a⟩
      ⟨some (afterDrain i), putIO v none, state [] reader [] b [] a⟩
      (bits.length ^ 2 + 3 * bits.length + 3) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run bits (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock bits (getIO v)
  refine lift (fun _ : Fin 1 => .value) (fun _ _ _ => Subsingleton.elim _ _) (Label.drain i) (afterDrain i)
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _ => rfl) v _ _ _ _ _ _ _ ⟨bits.length + 1, hr, hc.le⟩ ?_ ?_ ?_
  · intro k; fin_cases k; rfl
  · intro k; fin_cases k; rfl
  · intro j hj
    cases j with
    | inverse k => cases k <;> rfl
    | _ => first | rfl | exact (hj 0 rfl).elim

theorem reset_call (a b : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .reset, v, state [] [] [] b [] a⟩
      ⟨some (.inverse (.start 0)), default, state [] [] [] b [] a⟩ 1 := ⟨1, rfl, le_rfl⟩

theorem inverse_call (p n r s : ℕ) (out : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.inverse (.start 0)), default, state [] [] [] (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input p n r s).reverse [] out⟩
      ⟨some (.join1 0), default, state [] [] [] [] (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output p n r s).reverse out⟩
      (10000 * (1 + (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input p n r s).length) ^ 2) := by
  have e := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.source_exec p n r s
  have he : (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Slot.raw (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input p n r s).reverse : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Config) =
      ⟨some (.start 0), default, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.state (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.operands [] [] [] [])
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input p n r s).reverse [] [] [] []⟩ := by
    have hs : Function.update (fun _ => []) Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Slot.raw (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input p n r s).reverse =
        Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.state (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.operands [] [] [] []) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input p n r s).reverse [] [] [] [] := by
      funext j
      cases j with
      | arg i => fin_cases i <;> simp [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.state, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.operands]
      | _ => simp [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.state]
    change (⟨some (.start 0), default, Function.update (fun _ => []) Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Slot.raw (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input p n r s).reverse⟩ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Config) = _
    rw [hs]
  rw [he] at e
  refine lift Slot.inverse (fun _ _ h => Slot.inverse.inj h) Label.inverse (.join1 0)
    id (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.program (fun _ => rfl) default _ _ _ _ _ _ _ e ?_ ?_ ?_
  · intro k; cases k with
    | arg i => fin_cases i <;> rfl
    | _ => rfl
  · intro k; cases k with
    | arg i => fin_cases i <;> rfl
    | _ => rfl
  · intro j hj
    cases j with
    | inverse k => exact (hj k rfl).elim
    | _ => rfl

theorem join1_call (bits out : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.join1 0), v, state [] [] [] [] bits.reverse out⟩
      ⟨some (.join2 0), putIO v none, state [] bits [] [] [] out⟩
      (bits.length * (2 * bits.length + 5) + 3) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] (getIO v)
  simp only [List.length_reverse, List.length_nil, Nat.add_zero, List.reverse_reverse, List.append_nil] at hr hc
  refine lift join1Code join1Code_inj Label.join1 (.join2 0)
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) v _ _ _ _ _ _ _ ⟨bits.length + 1, hr, hc.le⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj
    cases j with
    | inverse k => cases k <;> first | rfl | exact (hj 0 rfl).elim
    | _ => first | rfl | exact (hj 1 rfl).elim

theorem join2_call (bits out : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.join2 0), v, state [] bits [] [] [] out⟩
      ⟨some .done, putIO v none, state [] [] [] [] [] (bits.reverse ++ out)⟩
      (bits.length * (2 * (bits.length + out.length) + 5) + 3) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits out (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits out (getIO v)
  refine lift join2Code join2Code_inj Label.join2 .done
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) v _ _ _ _ _ _ _ ⟨bits.length + 1, hr, hc.le⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj
    cases j with
    | inverse k => cases k <;> rfl
    | _ => first | rfl | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim


theorem input_parts (a b c d e f g h : ℕ) :
    input a b c d e f g h = firstFields a b c d ++ firstFields e f g h := by
  simp only [input, PaidFractionMultiplication.input, firstFields, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input, List.append_assoc]

theorem output_length (a b c d e f g h : ℕ) :
    (output a b c d e f g h).length ≤ (input a b c d e f g h).length + 2 := by
  have hi := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output_length e f g h
  rw [output, input_parts, List.length_append, List.length_append]
  exact Nat.add_le_add_left hi _

private theorem read_fee (r a b L : ℕ) (h : r + a + b ≤ L) :
    500 * (1 + r + a + b) ^ 2 ≤ 500 * (1 + L) ^ 2 :=
  Nat.mul_le_mul_left 500 (Nat.pow_le_pow_left (by omega : 1 + r + a + b ≤ 1 + L) 2)

private theorem drain_fee {m L : ℕ} (h : m ≤ L) : m ^ 2 + 3 * m + 3 ≤ 10 * (1 + L) ^ 2 := by
  have hs := Nat.pow_le_pow_left h 2
  nlinarith only [h, hs]

private theorem transfer_fee {m t L : ℕ} (h : m + t ≤ 2 * (1 + L)) :
    m * (2 * (m + t) + 5) + 3 ≤ 100 * (1 + L) ^ 2 := by
  have hm : m ≤ 2 * (1 + L) := by omega
  have ht : 2 * (m + t) + 5 ≤ 9 * (1 + L) := by omega
  have hh := Nat.mul_le_mul hm ht
  nlinarith only [hh]

/-- Original eight fields to the exact middle tape (first, inverse second),
including the whole inverse call, input retention, actual join and cleanup. -/
theorem source_exec (a b c d e f g h : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init Slot.raw (input a b c d e f g h).reverse)
      ⟨none, default, state [] [] [] [] [] (output a b c d e f g h).reverse⟩
      (20000 * (1 + (input a b c d e f g h).length) ^ 2) := by
  let bits := input a b c d e f g h
  let L := bits.length
  let X := firstFields a b c d
  let Y := firstFields e f g h
  let I := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output e f g h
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
    simp only [L, bits, input, PaidFractionMultiplication.input, List.length_append]
    omega
  have e0 := start_call bits default
  have er1 := (read_call 0 a (natBits b ++ natBits c ++ natBits d ++ natBits e ++ natBits f ++ natBits g ++ natBits h) ([] : Bits) ([] : Bits) (putIO default none)).mono
    (read_fee _ _ _ L (by simp only [List.length_append, List.length_nil]; omega))
  have ed1 := (drain_call 0 a.bits (natBits b ++ natBits c ++ natBits d ++ natBits e ++ natBits f ++ natBits g ++ natBits h) (natBits a).reverse ([] : Bits) v1).mono
    (drain_fee (show a.bits.length ≤ L by simp only [natBits_length] at hlen; omega))
  have er2 := (read_call 1 b (natBits c ++ natBits d ++ natBits e ++ natBits f ++ natBits g ++ natBits h) (natBits a).reverse ([] : Bits) v1).mono
    (read_fee _ _ _ L (by simp only [List.length_append, List.length_reverse, List.length_nil]; omega))
  have ed2 := (drain_call 1 b.bits (natBits c ++ natBits d ++ natBits e ++ natBits f ++ natBits g ++ natBits h) (natBits a ++ natBits b).reverse ([] : Bits) v2).mono
    (drain_fee (show b.bits.length ≤ L by simp only [natBits_length] at hlen; omega))
  have er3 := (read_call 2 c (natBits d ++ natBits e ++ natBits f ++ natBits g ++ natBits h) (natBits a ++ natBits b).reverse ([] : Bits) v2).mono
    (read_fee _ _ _ L (by simp only [List.length_append, List.length_reverse, List.length_nil]; omega))
  have ed3 := (drain_call 2 c.bits (natBits d ++ natBits e ++ natBits f ++ natBits g ++ natBits h) (natBits a ++ natBits b ++ natBits c).reverse ([] : Bits) v3).mono
    (drain_fee (show c.bits.length ≤ L by simp only [natBits_length] at hlen; omega))
  have er4 := (read_call 3 d (natBits e ++ natBits f ++ natBits g ++ natBits h) (natBits a ++ natBits b ++ natBits c).reverse ([] : Bits) v3).mono
    (read_fee _ _ _ L (by simp only [List.length_append, List.length_reverse, List.length_nil]; omega))
  have ed4 := (drain_call 3 d.bits (natBits e ++ natBits f ++ natBits g ++ natBits h) (natBits a ++ natBits b ++ natBits c ++ natBits d).reverse ([] : Bits) v4).mono
    (drain_fee (show d.bits.length ≤ L by simp only [natBits_length] at hlen; omega))
  have er5 := (read_call 4 e (natBits f ++ natBits g ++ natBits h) (natBits a ++ natBits b ++ natBits c ++ natBits d).reverse ([] : Bits) v4).mono
    (read_fee _ _ _ L (by simp only [List.length_append, List.length_reverse, List.length_nil]; omega))
  have ed5 := (drain_call 4 e.bits (natBits f ++ natBits g ++ natBits h) (natBits a ++ natBits b ++ natBits c ++ natBits d).reverse (natBits e).reverse v5).mono
    (drain_fee (show e.bits.length ≤ L by simp only [natBits_length] at hlen; omega))
  have er6 := (read_call 5 f (natBits g ++ natBits h) (natBits a ++ natBits b ++ natBits c ++ natBits d).reverse (natBits e).reverse v5).mono
    (read_fee _ _ _ L (by simp only [List.length_append, List.length_reverse]; omega))
  have ed6 := (drain_call 5 f.bits (natBits g ++ natBits h) (natBits a ++ natBits b ++ natBits c ++ natBits d).reverse (natBits e ++ natBits f).reverse v6).mono
    (drain_fee (show f.bits.length ≤ L by simp only [natBits_length] at hlen; omega))
  have er7 := (read_call 6 g (natBits h) (natBits a ++ natBits b ++ natBits c ++ natBits d).reverse (natBits e ++ natBits f).reverse v6).mono
    (read_fee _ _ _ L (by simp only [List.length_append, List.length_reverse]; omega))
  have ed7 := (drain_call 6 g.bits (natBits h) (natBits a ++ natBits b ++ natBits c ++ natBits d).reverse (natBits e ++ natBits f ++ natBits g).reverse v7).mono
    (drain_fee (show g.bits.length ≤ L by simp only [natBits_length] at hlen; omega))
  have er8 := (read_call 7 h ([] : Bits) (natBits a ++ natBits b ++ natBits c ++ natBits d).reverse (natBits e ++ natBits f ++ natBits g).reverse v7).mono
    (read_fee _ _ _ L (by simp only [List.length_append, List.length_reverse, List.length_nil]; omega))
  have ed8 := (drain_call 7 h.bits ([] : Bits) (natBits a ++ natBits b ++ natBits c ++ natBits d).reverse (natBits e ++ natBits f ++ natBits g ++ natBits h).reverse v8).mono
    (drain_fee (show h.bits.length ≤ L by simp only [natBits_length] at hlen; omega))
  simp only [List.append_nil, List.reverse_append, List.append_assoc] at er1 ed1 er2 ed2 er3 ed3 er4 ed4 er5 ed5 er6 ed6 er7 ed7 er8 ed8
  have ep := ((((((((((((((((e0.trans er1).trans ed1).trans er2).trans ed2).trans er3).trans ed3).trans er4).trans ed4).trans er5).trans ed5).trans er6).trans ed6).trans er7).trans ed7).trans er8).trans ed8)
  simp only [← List.reverse_append] at ep
  simp only [List.append_assoc] at ep
  have ez := reset_call X.reverse Y.reverse v8
  have hy : Y.length ≤ L := by
    have hp := congrArg List.length (input_parts a b c d e f g h)
    change L = (X ++ Y).length at hp
    simp only [List.length_append] at hp
    omega
  have ei := (inverse_call e f g h X.reverse).mono
    (Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_left (Nat.add_le_add_left hy 1) 2))
  have hout := output_length a b c d e f g h
  change (X ++ I).length ≤ L + 2 at hout
  have hj : I.length + X.reverse.length ≤ 2 * (1 + L) := by
    simp only [List.length_append] at hout
    simp only [List.length_reverse]
    omega
  have ej1 := (join1_call I X.reverse default).mono
    (by simpa only [Nat.add_zero] using transfer_fee (show I.length + 0 ≤ 2 * (1 + L) by omega))
  have ej2 := (join2_call I X.reverse default).mono (transfer_fee hj)
  have ef : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .done, default, state [] [] [] [] [] (I.reverse ++ X.reverse)⟩
      ⟨none, default, state [] [] [] [] [] (I.reverse ++ X.reverse)⟩ 1 := ⟨1, rfl, le_rfl⟩
  have run := ((((ep.trans ez).trans ei).trans ej1).trans ej2).trans ef
  have hi : (TM2.init Slot.raw bits.reverse : Config) = ⟨some (.start 0), default, state bits.reverse [] [] [] [] []⟩ := by
    have hS : Function.update (fun _ => []) Slot.raw bits.reverse = state bits.reverse [] [] [] [] [] := by
      funext j
      cases j with
      | inverse k => cases k <;> simp [state]
      | _ => simp [state]
    change (⟨some (.start 0), default, Function.update (fun _ => []) Slot.raw bits.reverse⟩ : Config) = _
    rw [hS]
  have he := run.mono (show _ ≤ 20000 * (1 + L) ^ 2 by
    have hp : 0 < (1 + L) ^ 2 := by positivity
    dsimp only [L, bits] at hp ⊢
    omega)
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init Slot.raw bits.reverse)
    ⟨none, default, state [] [] [] [] [] (output a b c d e f g h).reverse⟩ (20000 * (1 + L) ^ 2)
  rw [hi]
  simpa only [output, X, Y, I, List.reverse_append] using he

/-- One actual fixed raw transformer supplies the exact multiplication input;
no middle tape or inverse result is a caller-supplied certificate. -/
theorem raw_preparation :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧ ∀ a b c d e f g h : ℕ,
      Runs M (input a b c d e f g h) (output a b c d e f g h)
        (coef * (1 + (input a b c d e f g h).length) ^ 2)
        (coef * (1 + (input a b c d e f g h).length) ^ 2) := by
  obtain ⟨q, M, C, hC, hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program Slot.raw Slot.output
  refine ⟨q, 40000 * C, M, Nat.mul_pos (by decide) hC, ?_⟩
  intro a b c d e f g h
  obtain ⟨ticks, hr, hc⟩ := source_exec a b c d e f g h
  have he (bits : Bits) : state [] [] [] [] [] bits = Function.update (fun _ => []) Slot.output bits := by
    funext j
    cases j with
    | inverse k => cases k <;> simp [state]
    | _ => simp [state]
  rw [he] at hr
  have hh := hM (input a b c d e f g h) (output a b c d e f g h) ticks default hr
  have hout : 1 + (output a b c d e f g h).length ≤ 3 * (1 + (input a b c d e f g h).length) := by
    have h := output_length a b c d e f g h
    omega
  have hout2 := Nat.pow_le_pow_left hout 2
  have hb : C * ((1 + (input a b c d e f g h).length) ^ 2 +
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init Slot.raw (input a b c d e f g h).reverse) +
      (1 + (output a b c d e f g h).length) ^ 2) ≤
      40000 * C * (1 + (input a b c d e f g h).length) ^ 2 := by
    have hm : (1 + (input a b c d e f g h).length) ^ 2 +
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init Slot.raw (input a b c d e f g h).reverse) +
        (1 + (output a b c d e f g h).length) ^ 2 ≤
        40000 * (1 + (input a b c d e f g h).length) ^ 2 := by nlinarith only [hc, hout2]
    exact (Nat.mul_le_mul_left C hm).trans_eq (by ring)
  exact runs_mono hh hb hb

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDivisionPreparation
