import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantOrder
import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-!
# A fixed paid machine for the sign of a four-natural fraction

Input is literally four original natBits fields. Two actual readonly binary
comparisons determine the numerator and denominator signs; all eight scratch
banks are cleared. Zero denominators yield false, matching total ℚ division.
No fraction multiplication, subtraction, selection or serialization producer
is hidden in this single sign-test contract.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantSign

inductive Slot where | raw | reader | markers | first | second | third | fourth | temp | output
  deriving DecidableEq, Fintype
inductive Label where
  | start (l : Fin 1) | read (i : Fin 4) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.Label)
  | compare (den : Bool) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.Label) | save
  | drain (i : Fin 4) (l : Fin 1) | emit
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.Local × Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.Local × Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.Tag
instance : Inhabited Local := ⟨((false, none), ((.eq, none, none), none), .eq)⟩
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local

def argBank : Fin 4 → Slot | 0 => .first | 1 => .second | 2 => .third | _ => .fourth

def state (raw reader markers : Bits) (args : Fin 4 → Bits) (temp output : Bits) : Slot → Bits
  | .raw => raw | .reader => reader | .markers => markers | .first => args 0 | .second => args 1
  | .third => args 2 | .fourth => args 3 | .temp => temp | .output => output

def operands (a b c d : Bits) : Fin 4 → Bits | 0 => a | 1 => b | 2 => c | _ => d

def getRead (v : Local) := v.1
def putRead (v : Local) (x : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.Local) : Local := (x, v.2)
def getCmp (v : Local) := v.2.1
def putCmp (v : Local) (x : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.Local) : Local := (v.1, x, v.2.2)
def getIO (v : Local) := v.2.1.2
def putIO (v : Local) (x : Symbol) : Local := (v.1, (v.2.1.1, x), v.2.2)
def order (v : Local) := v.2.1.1.1
def putSaved (v : Local) (x : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.Tag) : Local := (v.1, v.2.1, x)

def tagNegative (n d : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.Tag) : Bool :=
  (decide (n = .gt) && decide (d = .lt)) || (decide (n = .lt) && decide (d = .gt))
def natOrder (a b : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.Tag := if a < b then .lt else if b < a then .gt else .eq

def startCode : Fin 2 → Slot | 0 => .raw | _ => .reader
def readCode (i : Fin 4) : Fin 3 → Slot | 0 => .reader | 1 => .markers | _ => argBank i
def compareCode (den : Bool) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.Slot → Slot
  | .first => argBank (if den then 2 else 0) | .second => argBank (if den then 3 else 1)
  | .temp => .temp | .left => .raw | .right => .markers

def afterRead (i : Fin 4) : Label := if h : i.val + 1 < 4 then .read ⟨i.val + 1, h⟩ .unary else .compare false .start
def afterCompare (den : Bool) : Label := if den then .drain 0 0 else .save
def afterDrain (i : Fin 4) : Label := if h : i.val + 1 < 4 then .drain ⟨i.val + 1, h⟩ 0 else .emit

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .start l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.read 0 .unary) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .read i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (readCode i) (Label.read i) (afterRead i) getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.program l)
  | .compare den l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (compareCode den) (Label.compare den) (afterCompare den) getCmp putCmp (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.program l)
  | .save => .load (fun v => putSaved v (order v)) (.goto (fun _ => .compare true .start))
  | .drain i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => argBank i) (Label.drain i) (afterDrain i) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .emit => .push .output (fun v => tagNegative v.2.2 (order v)) (.load (fun _ => default) .halt)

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

private theorem startCode_inj : Function.Injective startCode := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all [startCode]
private theorem readCode_inj (i : Fin 4) : Function.Injective (readCode i) := by
  intro x y h
  fin_cases i <;> fin_cases x <;> fin_cases y <;> simp_all [readCode, argBank]
private theorem compareCode_inj (den : Bool) : Function.Injective (compareCode den) := by
  intro x y h
  cases den <;> cases x <;> cases y <;> simp_all [compareCode, argBank]
private theorem drainCode_inj (i : Fin 4) : Function.Injective (fun _ : Fin 1 => argBank i) := by
  intro x y _
  exact Subsingleton.elim x y

theorem state_arg (raw reader markers : Bits) (args : Fin 4 → Bits) (temp output : Bits) (i : Fin 4) :
    state raw reader markers args temp output (argBank i) = args i := by fin_cases i <;> rfl

def input (p n r s : ℕ) : Bits := natBits p ++ (natBits n ++ (natBits r ++ natBits s))

theorem tag_spec (p n r s : ℕ) :
    tagNegative (natOrder p n) (natOrder r s) = RedundantOrder.negativeData p n r s := by
  unfold tagNegative natOrder RedundantOrder.negativeData
  split_ifs <;> simp_all
  all_goals omega

theorem order_bits (a b : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.order a.bits.reverse b.bits.reverse = natOrder a b := by
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.order, List.reverse_reverse, binaryValue_bits, natOrder]

private theorem transfer_budget (L : ℕ) : L * (2 * L + 5) + 3 ≤ 20 * (1 + L) ^ 2 := by nlinarith
private theorem drain_budget {n L : ℕ} (h : n ≤ L) : n ^ 2 + 3 * n + 3 ≤ 10 * (1 + L) ^ 2 := by
  have hh := Nat.pow_le_pow_left h 2
  nlinarith only [h, hh]

theorem start_call (bits : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.start 0), v, state bits.reverse [] [] (operands [] [] [] []) [] []⟩
      ⟨some (.read 0 .unary), putIO v none, state [] bits [] (operands [] [] [] []) [] []⟩
      (20 * (1 + bits.length) ^ 2) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] (getIO v)
  simp only [List.length_reverse, List.length_nil, Nat.add_zero, List.reverse_reverse, List.append_nil] at hr hc
  refine lift startCode startCode_inj Label.start (.read 0 .unary)
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) v _ _ _ _ _ _ _
    ⟨bits.length + 1, hr, hc.le.trans (transfer_budget bits.length)⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj
    cases j <;> first
    | rfl
    | exact (hj 0 rfl).elim
    | exact (hj 1 rfl).elim

def readLast (n : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.Local := (true, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none)

theorem read_call (i : Fin 4) (n : ℕ) (tail : Bits) (args : Fin 4 → Bits) (v : Local)
    (harg : args i = []) (L : ℕ) (hlen : (natBits n ++ tail).length ≤ L) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read i .unary), v, state [] (natBits n ++ tail) [] args [] []⟩
      ⟨some (afterRead i), putRead v (readLast n), state [] tail [] (Function.update args i n.bits.reverse) [] []⟩
      (50 * (1 + L) ^ 2) := by
  obtain ⟨ticks, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.valid_execution n tail [] (getRead v)
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at hr hc
  have hb := Nat.mul_le_mul_left 50 (Nat.pow_le_pow_left (Nat.add_le_add_left hlen 1) 2)
  refine lift (readCode i) (readCode_inj i) (Label.read i) (afterRead i)
    getRead putRead (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.program (fun _ => rfl) v _ _ _ _ _ _ _ ⟨ticks, hr, hc.trans hb⟩ ?_ ?_ ?_
  · intro k
    fin_cases k
    · rfl
    · rfl
    · simpa [readCode, state_arg, Parsing.triple] using harg
  · intro k
    fin_cases k
    · rfl
    · rfl
    · change state [] tail [] (Function.update args i n.bits.reverse) [] [] (argBank i) = n.bits.reverse
      rw [state_arg, Function.update_self]
  · intro j hj
    fin_cases i <;> cases j <;> first
    | rfl
    | exact (hj 0 rfl).elim
    | exact (hj 1 rfl).elim
    | exact (hj 2 rfl).elim

def cmpFirst (den : Bool) : Fin 4 := if den then 2 else 0
def cmpSecond (den : Bool) : Fin 4 := if den then 3 else 1
def cmpLast (tag : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.Tag) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.Local := ((tag, none, none), none)

theorem compare_call (den : Bool) (args : Fin 4 → Bits) (v : Local)
    (L : ℕ) (hlen : (args (cmpFirst den)).length + (args (cmpSecond den)).length ≤ L) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.compare den .start), v, state [] [] [] args [] []⟩
      ⟨some (afterCompare den), putCmp v (cmpLast (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.order (args (cmpFirst den)) (args (cmpSecond den)))),
        state [] [] [] args [] []⟩ (100 * (1 + L) ^ 2) := by
  obtain ⟨ticks, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.complete (args (cmpFirst den)) (args (cmpSecond den)) (getCmp v)
  have hh : 1 + (args (cmpFirst den)).length + (args (cmpSecond den)).length ≤ 1 + L := by omega
  have hb := Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left hh 2)
  refine lift (compareCode den) (compareCode_inj den) (Label.compare den) (afterCompare den)
    getCmp putCmp (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyCompare.program (fun _ => rfl) v _ _ _ _ _ _ _ ⟨ticks, hr, hc.trans hb⟩ ?_ ?_ ?_
  · intro k; cases den <;> cases k <;> rfl
  · intro k; cases den <;> cases k <;> rfl
  · intro j _; rfl

theorem drain_call (i : Fin 4) (args : Fin 4 → Bits) (v : Local)
    (L : ℕ) (hlen : (args i).length ≤ L) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.drain i 0), v, state [] [] [] args [] []⟩
      ⟨some (afterDrain i), putIO v none, state [] [] [] (Function.update args i []) [] []⟩
      (10 * (1 + L) ^ 2) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run (args i) (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock (args i) (getIO v)
  refine lift (fun _ : Fin 1 => argBank i) (drainCode_inj i) (Label.drain i) (afterDrain i)
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _ => rfl) v _ _ _ _ _ _ _
    ⟨(args i).length + 1, hr, hc.le.trans (drain_budget hlen)⟩ ?_ ?_ ?_
  · intro k; fin_cases k; exact state_arg _ _ _ _ _ _ i
  · intro k; fin_cases k
    change state [] [] [] (Function.update args i []) [] [] (argBank i) = []
    rw [state_arg, Function.update_self]
  · intro j hj
    fin_cases i <;> cases j <;> first
    | rfl
    | exact (hj 0 rfl).elim

theorem save_call (args : Fin 4 → Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .save, v, state [] [] [] args [] []⟩
      ⟨some (.compare true .start), putSaved v (order v), state [] [] [] args [] []⟩ 1 := ⟨1, rfl, le_rfl⟩

theorem emit_call (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .emit, v, state [] [] [] (operands [] [] [] []) [] []⟩
      ⟨none, default, state [] [] [] (operands [] [] [] []) [] [tagNegative v.2.2 (order v)]⟩ 4 := by
  refine ⟨1, ?_, le_rfl⟩
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux]
  congr 2
  funext j
  cases j <;> rfl

theorem input_length (p n r s : ℕ) :
    (input p n r s).length = 2 * (p.bits.length + n.bits.length + r.bits.length + s.bits.length) + 4 := by
  simp only [input, List.length_append, natBits_length]
  ring

/-- All four reads, both actual comparisons and every drain occur in this
same execution. No denominator-validity or external clock proof is input. -/
theorem source_exec (p n r s : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init Slot.raw (input p n r s).reverse)
      ⟨none, default, state [] [] [] (operands [] [] [] []) [] [RedundantOrder.negativeData p n r s]⟩
      (1000 * (1 + (input p n r s).length) ^ 2) := by
  let bits := input p n r s
  let L := bits.length
  let a0 := operands [] [] [] []
  let a1 := Function.update a0 0 p.bits.reverse
  let a2 := Function.update a1 1 n.bits.reverse
  let a3 := Function.update a2 2 r.bits.reverse
  let a4 := Function.update a3 3 s.bits.reverse
  let args := operands p.bits.reverse n.bits.reverse r.bits.reverse s.bits.reverse
  let v1 := putRead (putIO default none) (readLast p)
  let v2 := putRead v1 (readLast n)
  let v3 := putRead v2 (readLast r)
  let v4 := putRead v3 (readLast s)
  have hlen := input_length p n r s
  have e0 := start_call bits default
  have e1 := read_call 0 p (natBits n ++ (natBits r ++ natBits s)) a0 (putIO default none) (by rfl) L le_rfl
  have e2 := read_call 1 n (natBits r ++ natBits s) a1 v1 (by rfl) L
    (by dsimp [L, bits, input]; simp only [List.length_append]; omega)
  have e3 := read_call 2 r (natBits s) a2 v2 (by rfl) L
    (by dsimp [L, bits, input]; simp only [List.length_append]; omega)
  have e4 := read_call 3 s [] a3 v3 (by rfl) L
    (by dsimp [L, bits, input]; simp only [List.length_append, List.length_nil]; omega)
  have ea := ((e0.trans e1).trans e2).trans e3
  have eb := ea.trans (by simpa [afterRead, a3, v3] using e4)
  have ha4 : a4 = args := by funext j; fin_cases j <;> rfl
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ ⟨some (.compare false .start), v4, state [] [] [] a4 [] []⟩ _ at eb
  rw [ha4] at eb
  have hnlen : (args (cmpFirst false)).length + (args (cmpSecond false)).length ≤ L := by
    change p.bits.reverse.length + n.bits.reverse.length ≤ (input p n r s).length
    simp only [List.length_reverse]
    omega
  have hdlen : (args (cmpFirst true)).length + (args (cmpSecond true)).length ≤ L := by
    change r.bits.reverse.length + s.bits.reverse.length ≤ (input p n r s).length
    simp only [List.length_reverse]
    omega
  have en := compare_call false args v4 L hnlen
  simp [args, cmpFirst, cmpSecond, operands, order_bits] at en
  let v5 := putCmp v4 (cmpLast (natOrder p n))
  have es := save_call args v5
  let v6 := putSaved v5 (natOrder p n)
  have ed := compare_call true args v6 L hdlen
  simp [args, cmpFirst, cmpSecond, operands, order_bits] at ed
  let v7 := putCmp v6 (cmpLast (natOrder r s))
  let d1 := Function.update args 0 []
  let d2 := Function.update d1 1 []
  let d3 := Function.update d2 2 []
  let d4 := Function.update d3 3 []
  have ep0 := drain_call 0 args v7 L (by change p.bits.reverse.length ≤ (input p n r s).length; rw [List.length_reverse]; omega)
  have ep1 := drain_call 1 d1 v7 L (by change n.bits.reverse.length ≤ (input p n r s).length; rw [List.length_reverse]; omega)
  have ep2 := drain_call 2 d2 v7 L (by change r.bits.reverse.length ≤ (input p n r s).length; rw [List.length_reverse]; omega)
  have ep3 := drain_call 3 d3 v7 L (by change s.bits.reverse.length ≤ (input p n r s).length; rw [List.length_reverse]; omega)
  have ec := ((ep0.trans ep1).trans ep2).trans ep3
  have hd4 : d4 = operands [] [] [] [] := by funext j; fin_cases j <;> rfl
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ ⟨some .emit, v7, state [] [] [] d4 [] []⟩ _ at ec
  rw [hd4] at ec
  have ee := emit_call v7
  have hf : tagNegative v7.2.2 (order v7) = RedundantOrder.negativeData p n r s := by
    change tagNegative (natOrder p n) (natOrder r s) = _
    exact tag_spec p n r s
  rw [hf] at ee
  have e := (((((eb.trans en).trans es).trans ed).trans ec).trans ee)
  have hi : (TM2.init Slot.raw bits.reverse : Config) =
      ⟨some (.start 0), default, state bits.reverse [] [] a0 [] []⟩ := by
    have he : Function.update (fun _ => []) Slot.raw bits.reverse = state bits.reverse [] [] a0 [] [] := by
      funext j
      cases j <;> simp [state, a0, operands]
    change (⟨some (.start 0), default, Function.update (fun _ => []) Slot.raw bits.reverse⟩ : Config) = _
    rw [he]
  rw [hi]
  apply e.mono
  change _ ≤ 1000 * (1 + L) ^ 2
  have hp : 0 < (1 + L) ^ 2 := by positivity
  nlinarith only [hp]

/-- One fixed finite machine reads the four original natural fields, returns
one exact sign bit and pays quadratic transition time and visited space. -/
theorem raw_negative :
    ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧ ∀ p n r s : ℕ,
      Runs M (input p n r s) [decide (((p : ℚ) - n) / ((r : ℚ) - s) < 0)]
        (c * (1 + (input p n r s).length) ^ 2) (c * (1 + (input p n r s).length) ^ 2) := by
  obtain ⟨q, M, C, hC, hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program Slot.raw Slot.output
  refine ⟨q, 2000 * C, M, Nat.mul_pos (by decide) hC, ?_⟩
  intro p n r s
  obtain ⟨ticks, hr, hc⟩ := source_exec p n r s
  have he (flag : Bool) : state [] [] [] (operands [] [] [] []) [] [flag] =
      Function.update (fun _ => []) Slot.output [flag] := by
    funext j
    cases j <;> simp [state, operands]
  rw [he] at hr
  have hh := hM (input p n r s) [RedundantOrder.negativeData p n r s] ticks default (by simpa only [List.reverse_cons, List.reverse_nil, List.nil_append] using hr)
  have hb : C * ((1 + (input p n r s).length) ^ 2 +
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init Slot.raw (input p n r s).reverse) +
      (1 + [RedundantOrder.negativeData p n r s].length) ^ 2) ≤
      2000 * C * (1 + (input p n r s).length) ^ 2 := by
    have hp : 0 < (1 + (input p n r s).length) ^ 2 := by positivity
    have hraw : (1 + (input p n r s).length) ^ 2 +
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init Slot.raw (input p n r s).reverse) +
        (1 + [RedundantOrder.negativeData p n r s].length) ^ 2 ≤
        2000 * (1 + (input p n r s).length) ^ 2 := by
      simp only [List.length_singleton]
      nlinarith only [hc, hp]
    exact (Nat.mul_le_mul_left C hraw).trans_eq (by ring)
  simpa only [RedundantOrder.negativeData_spec] using runs_mono hh hb hb

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantSign
