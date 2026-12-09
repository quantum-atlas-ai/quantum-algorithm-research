import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianCodec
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

/-! Parse the eight original canonical natural fields of a Gaussian codec.
Each field is physically read and re-emitted into its original component bank;
the retained binary value is drained before the next fixed control stage.
No framing, fraction, or auxiliary word is supplied beyond the original codec. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianInput

inductive Slot where
  | raw | reader | markers | payload | value | temporary | real | imag
  deriving DecidableEq, Fintype
inductive Label where
  | start (l : Fin 1) | read (i : Fin 8) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label)
  | drain (i : Fin 8) (l : Fin 1) | reset (i : Fin 8) | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local × Symbol
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev rawSlot : Slot := .raw
abbrev realSlot : Slot := .real
abbrev imagSlot : Slot := .imag
def getRead (v : Local) := v.1
def putRead (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local := (w, v.2)
def getIO (v : Local) := v.2
def putIO (v : Local) (w : Symbol) : Local := (v.1, w)
def startCode : Fin 2 → Slot | 0 => .raw | _ => .reader
def readCode (i : Fin 8) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Slot
  | .reader => .reader | .markers => .markers | .payload => .payload | .value => .value
  | .temporary => .temporary | .output => if i.val < 4 then .real else .imag
def afterField (i : Fin 8) : Label :=
  if h : i.val + 1 < 8 then .read ⟨i.val + 1, h⟩ (.read .unary) else .done
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .start l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.read 0 (.read .unary))
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .read i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (readCode i) (Label.read i) (.drain i 0)
      getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
  | .drain i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => .value) (Label.drain i) (.reset i)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .reset i => .load (fun _ => default) (.goto (fun _ => afterField i))
  | .done => .load (fun _ => default) .halt
def state (raw reader value real imag : Bits) : Slot → Bits
  | .raw => raw | .reader => reader | .value => value | .real => real | .imag => imag | _ => []
def input (z : RedundantCayley.Gaussian) : Bits := GaussianCodec.encode z
def initial (z : RedundantCayley.Gaussian) : Config := TM2.init rawSlot (input z).reverse
def finalState (z : RedundantCayley.Gaussian) : Slot → Bits :=
  state [] [] [] (RedundantGridTable.encode z.1).reverse (RedundantGridTable.encode z.2).reverse
def drainBudget (n : ℕ) : ℕ := n.bits.length ^ 2 + 3 * n.bits.length + 3
def budgetCoefficient : ℕ := 10000
def budget (z : RedundantCayley.Gaussian) : ℕ := budgetCoefficient * (1 + (input z).length) ^ 2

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
private theorem readCode_inj (i : Fin 8) : Function.Injective (readCode i) := by
  intro a b h
  by_cases hi : i.val < 4
  · cases a <;> cases b <;> simp only [readCode, if_pos hi] at h <;> cases h <;> rfl
  · cases a <;> cases b <;> simp only [readCode, if_neg hi] at h <;> cases h <;> rfl
def readLast (n : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local := ((true, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none), none)

theorem start_call (bits : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init rawSlot bits.reverse)
      ⟨some (.read 0 (.read .unary)), default, state [] bits [] [] []⟩
      (20 * (1 + bits.length) ^ 2) := by
  have hi : (TM2.init rawSlot bits.reverse : Config) =
      ⟨some (.start 0), default, state bits.reverse [] [] [] []⟩ := by
    change (⟨some (.start 0), default, Function.update (fun _ => []) rawSlot bits.reverse⟩ : Config) = _
    congr 1
    funext k; cases k <;> simp [state, rawSlot]
  rw [hi]
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] (getIO default)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] (getIO default)
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, List.length_nil, Nat.add_zero] at hr hc
  refine lift startCode startCode_inj Label.start (.read 0 (.read .unary)) getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl)
    default _ _ _ _ _ _ _ ⟨bits.length + 1, hr, hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj; cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim

theorem read_call (i : Fin 8) (n : ℕ) (tail real imag : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read i (.read .unary)), default, state [] (natBits n ++ tail) [] real imag⟩
      ⟨some (.drain i 0), putRead default (readLast n), state [] tail n.bits
        (if i.val < 4 then (natBits n).reverse ++ real else real)
        (if i.val < 4 then imag else (natBits n).reverse ++ imag)⟩
      (500 * (1 + (natBits n ++ tail).length + (if i.val < 4 then real else imag).length) ^ 2) := by
  obtain ⟨ticks, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete n tail (if i.val < 4 then real else imag) (getRead default)
  refine lift (readCode i) (readCode_inj i) (Label.read i) (.drain i 0)
    getRead putRead (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _ => rfl) default _ _ _ _ _ _ _ ⟨ticks, hr, hc⟩ ?_ ?_ ?_
  · intro k; by_cases hi : i.val < 4 <;> cases k <;> simp [readCode, state, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store, hi]
  · intro k; by_cases hi : i.val < 4 <;> cases k <;> simp [readCode, state, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store, hi]
  · intro j hj
    cases j with
    | reader => exact (hj .reader rfl).elim
    | value => exact (hj .value rfl).elim
    | real =>
      by_cases hi : i.val < 4
      · exact (hj .output (by simp [readCode, hi])).elim
      · simp [state, hi]
    | imag =>
      by_cases hi : i.val < 4
      · simp [state, hi]
      · exact (hj .output (by simp [readCode, hi])).elim
    | _ => rfl

theorem drain_call (i : Fin 8) (n : ℕ) (reader real imag : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.drain i 0), putRead default (readLast n), state [] reader n.bits real imag⟩
      ⟨some (.reset i), putRead default (readLast n), state [] reader [] real imag⟩ (drainBudget n) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run n.bits (getIO (putRead default (readLast n)))
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock n.bits (getIO (putRead default (readLast n)))
  refine lift (fun _ : Fin 1 => .value) (fun _ _ _ => Subsingleton.elim _ _)
    (Label.drain i) (.reset i) getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _ => rfl)
    _ _ _ _ _ _ _ _ ⟨n.bits.length + 1, hr, hc.le⟩ ?_ ?_ ?_
  · intro k; fin_cases k; rfl
  · intro k; fin_cases k; rfl
  · intro j hj; cases j <;> first | rfl | exact (hj 0 rfl).elim

theorem field_call (i : Fin 8) (n : ℕ) (tail real imag : Bits) (W : ℕ)
    (hread : (natBits n ++ tail).length + (if i.val < 4 then real else imag).length ≤ W)
    (hn : n.bits.length ≤ W) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read i (.read .unary)), default, state [] (natBits n ++ tail) [] real imag⟩
      ⟨some (afterField i), default, state [] tail []
        (if i.val < 4 then (natBits n).reverse ++ real else real)
        (if i.val < 4 then imag else (natBits n).reverse ++ imag)⟩
      (600 * (1 + W) ^ 2) := by
  have e0 := read_call i n tail real imag
  have e1 := drain_call i n tail
    (if i.val < 4 then (natBits n).reverse ++ real else real)
    (if i.val < 4 then imag else (natBits n).reverse ++ imag)
  have e2 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.reset i), putRead default (readLast n), state [] tail []
        (if i.val < 4 then (natBits n).reverse ++ real else real)
        (if i.val < 4 then imag else (natBits n).reverse ++ imag)⟩
      ⟨some (afterField i), default, state [] tail []
        (if i.val < 4 then (natBits n).reverse ++ real else real)
        (if i.val < 4 then imag else (natBits n).reverse ++ imag)⟩ 1 := ⟨1, rfl, le_rfl⟩
  have hp := Nat.pow_le_pow_left (Nat.add_le_add_left hread 1) 2
  have hn2 := Nat.pow_le_pow_left hn 2
  apply ((e0.trans e1).trans e2).mono
  unfold drainBudget
  nlinarith only [hp, hn, hn2, Nat.zero_le W]

def fieldsInput (a b c d e f g h : ℕ) : Bits :=
  natBits a ++ (natBits b ++ (natBits c ++ (natBits d ++
    (natBits e ++ (natBits f ++ (natBits g ++ (natBits h ++ [])))))))
def quad (a b c d : ℕ) : Bits := natBits a ++ (natBits b ++ (natBits c ++ natBits d))

theorem source_exec_fields (a b c d e f g h : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init rawSlot (fieldsInput a b c d e f g h).reverse)
      ⟨none, default, state [] [] [] (quad a b c d).reverse (quad e f g h).reverse⟩
      (10000 * (1 + (fieldsInput a b c d e f g h).length) ^ 2) := by
  let W := (fieldsInput a b c d e f g h).length
  let P := (1 + W) ^ 2
  let T8 : Bits := []
  let T7 := natBits h ++ T8
  let T6 := natBits g ++ T7
  let T5 := natBits f ++ T6
  let T4 := natBits e ++ T5
  let T3 := natBits d ++ T4
  let T2 := natBits c ++ T3
  let T1 := natBits b ++ T2
  let R1 := (natBits a).reverse
  let R2 := (natBits b).reverse ++ R1
  let R3 := (natBits c).reverse ++ R2
  let R4 := (natBits d).reverse ++ R3
  let I1 := (natBits e).reverse
  let I2 := (natBits f).reverse ++ I1
  let I3 := (natBits g).reverse ++ I2
  let I4 := (natBits h).reverse ++ I3
  have e0 := start_call (fieldsInput a b c d e f g h)
  have e1 := field_call 0 a T1 [] [] W
    (by simp [W, fieldsInput, T1, T2, T3, T4, T5, T6, T7, T8])
    (by simp only [W, fieldsInput, List.length_append, natBits_length, List.length_nil]; omega)
  have e2 := field_call 1 b T2 R1 [] W
    (by simp [W, fieldsInput, T2, T3, T4, T5, T6, T7, T8, R1] ; omega)
    (by simp only [W, fieldsInput, List.length_append, natBits_length, List.length_nil]; omega)
  have e3 := field_call 2 c T3 R2 [] W
    (by simp [W, fieldsInput, T3, T4, T5, T6, T7, T8, R2, R1] ; omega)
    (by simp only [W, fieldsInput, List.length_append, natBits_length, List.length_nil]; omega)
  have e4 := field_call 3 d T4 R3 [] W
    (by simp [W, fieldsInput, T4, T5, T6, T7, T8, R3, R2, R1] ; omega)
    (by simp only [W, fieldsInput, List.length_append, natBits_length, List.length_nil]; omega)
  have e5 := field_call 4 e T5 R4 [] W
    (by simp [W, fieldsInput, T5, T6, T7, T8] ; omega)
    (by simp only [W, fieldsInput, List.length_append, natBits_length, List.length_nil]; omega)
  have e6 := field_call 5 f T6 R4 I1 W
    (by simp [W, fieldsInput, T6, T7, T8, I1] ; omega)
    (by simp only [W, fieldsInput, List.length_append, natBits_length, List.length_nil]; omega)
  have e7 := field_call 6 g T7 R4 I2 W
    (by simp [W, fieldsInput, T7, T8, I2, I1] ; omega)
    (by simp only [W, fieldsInput, List.length_append, natBits_length, List.length_nil]; omega)
  have e8 := field_call 7 h T8 R4 I3 W
    (by simp [W, fieldsInput, T8, I3, I2, I1] ; omega)
    (by simp only [W, fieldsInput, List.length_append, natBits_length, List.length_nil]; omega)
  have e9 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, default, state [] [] [] R4 I4⟩
      ⟨none, default, state [] [] [] R4 I4⟩ 1 := ⟨1, rfl, le_rfl⟩
  have e01 := e0.trans (by
    simpa [fieldsInput, T1, T2, T3, T4, T5, T6, T7, T8, afterField] using e1)
  have e02 := e01.trans (by
    simpa [T1, T2, T3, T4, T5, T6, T7, T8, R1, afterField] using e2)
  have e03 := e02.trans (by
    simpa [T2, T3, T4, T5, T6, T7, T8, R2, R1, afterField] using e3)
  have e04 := e03.trans (by
    simpa [T3, T4, T5, T6, T7, T8, R3, R2, R1, afterField] using e4)
  have e05 := e04.trans (by
    simpa [T4, T5, T6, T7, T8, R4, R3, R2, R1, afterField] using e5)
  have e06 := e05.trans (by
    simpa [T5, T6, T7, T8, R4, R3, R2, R1, I1, afterField] using e6)
  have e07 := e06.trans (by
    simpa [T6, T7, T8, R4, R3, R2, R1, I2, I1, afterField] using e7)
  have e08 := e07.trans (by
    simpa [T7, T8, R4, R3, R2, R1, I3, I2, I1, afterField] using e8)
  have ee := e08.trans (by
    simpa [T8, R4, R3, R2, R1, I4, I3, I2, I1, afterField] using e9)
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _
    ⟨none, default, state [] [] [] R4 I4⟩ _ at ee
  have hf : state [] [] [] R4 I4 = state [] [] [] (quad a b c d).reverse (quad e f g h).reverse := by
    simp only [R4, R3, R2, R1, I4, I3, I2, I1, quad, List.reverse_append, List.append_assoc]
  rw [hf] at ee
  apply ee.mono
  change 20 * P + 600 * P + 600 * P + 600 * P + 600 * P + 600 * P + 600 * P + 600 * P + 600 * P + 1 ≤ 10000 * P
  have hP : 1 ≤ P := Nat.one_le_pow 2 _ (by omega)
  omega

theorem source_exec (z : RedundantCayley.Gaussian) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial z) ⟨none, default, finalState z⟩ (budget z) := by
  simpa only [initial, input, finalState, budget, budgetCoefficient, GaussianCodec.encode,
    RedundantGridTable.encode, fieldsInput, quad, List.append_assoc, List.append_nil] using
    source_exec_fields z.1.num.1 z.1.num.2 z.1.den.1 z.1.den.2 z.2.num.1 z.2.num.2 z.2.den.1 z.2.den.2

theorem finalState_eq_updates (z : RedundantCayley.Gaussian) : finalState z =
    Function.update (Function.update (fun _ => []) realSlot (RedundantGridTable.encode z.1).reverse)
      imagSlot (RedundantGridTable.encode z.2).reverse := by
  funext k; cases k <;> simp [finalState, state, realSlot, imagSlot]

theorem initial_state (z : RedundantCayley.Gaussian) : (initial z).stk =
    Function.update (fun _ => []) rawSlot (GaussianCodec.encode z).reverse := rfl

theorem real_output (z : RedundantCayley.Gaussian) :
    finalState z realSlot = (RedundantGridTable.encode z.1).reverse := rfl

theorem imag_output (z : RedundantCayley.Gaussian) :
    finalState z imagSlot = (RedundantGridTable.encode z.2).reverse := rfl

theorem budget_bound (z : RedundantCayley.Gaussian) :
    budget z ≤ 10000 * (1 + (GaussianCodec.encode z).length) ^ 2 := le_rfl

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianInput
