import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.CanonicalNatAddition
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Prepare both Machin branch counts from the original precision field.

The sole raw input is `natBits d`.  The fixed codec for three is physically
pushed, the canonical adder computes `d+3`, and a real preserving copy followed
by a transfer returns two reverse count tapes.  No updated or duplicate count
is supplied as input, and all other stacks and local registers are cleared.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinCountPreparation

inductive Slot where
  | work (k : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Slot) | temp | copied | second
  deriving DecidableEq, Fintype
inductive Label where
  | start | addition (l : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Label) | copy (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label)
  | transfer (l : Fin 1) | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.start⟩
abbrev Local := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Local × Symbol
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev rawSlot : Slot := .work .raw
abbrev firstSlot : Slot := .work .output
abbrev secondSlot : Slot := .second
def getIO (v : Local) := v.2
def putIO (v : Local) (w : Symbol) : Local := (v.1, w)
def copyCode : Fin 3 → Slot | 0 => firstSlot | 1 => .temp | _ => .copied
def transferCode : Fin 2 → Slot | 0 => .copied | _ => secondSlot
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .start => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits rawSlot (natBits 3) (.goto (fun _ => .addition (.start 0)))
  | .addition l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.work Label.addition (.copy .emit)
      Prod.fst (fun v w => (w, v.2)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.program l)
  | .copy l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt copyCode Label.copy (.transfer 0) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l)
  | .transfer l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer .done getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .done => .load (fun _ => default) .halt
def state (raw first copied second : Bits) : Slot → Bits
  | .work .raw => raw | .work .output => first | .work _ => []
  | .temp => [] | .copied => copied | .second => second
def input (d : ℕ) : Bits := natBits d
def initial (d : ℕ) : Config := TM2.init rawSlot (input d).reverse
def finalState (d : ℕ) : Slot → Bits :=
  Function.update (Function.update (fun _ => []) firstSlot (natBits (d + 3)).reverse)
    secondSlot (natBits (d + 3)).reverse
def budget (d : ℕ) : ℕ :=
  let n := (natBits d).length
  let c := (natBits 3).length
  let p := (natBits (d + 3)).length
  (1 + c * (2 * n + c + 2)) + 10000 * (1 + (natBits d ++ natBits 3).length) ^ 2 +
    25 * (1 + p) ^ 2 + 20 * (1 + p) ^ 2 + 1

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

private theorem copyCode_inj : Function.Injective copyCode := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [copyCode, firstSlot]
private theorem transferCode_inj : Function.Injective transferCode := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [transferCode, secondSlot]

theorem start_call (d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial d)
      ⟨some (.addition (.start 0)), default, state (natBits d ++ natBits 3).reverse [] [] []⟩
      (1 + (natBits 3).length * (2 * (natBits d).length + (natBits 3).length + 2)) := by
  have hi : initial d = ⟨some .start, default, state (natBits d).reverse [] [] []⟩ := by
    change (⟨some .start, default, Function.update (fun _ => []) rawSlot (natBits d).reverse⟩ : Config) = _
    congr 1
    funext k
    cases k with
    | work k => cases k <;> simp [state, rawSlot]
    | _ => simp [state, rawSlot]
  rw [hi]
  refine ⟨1, ?_, ?_⟩
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one]
    simp only [TM2.step, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step, TM2.stepAux]
    congr 2
    funext k
    cases k with
    | work k => cases k <;> simp [state, rawSlot, List.reverse_append]
    | _ => simp [state, rawSlot]
  · change 1 + Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (program .start) default (state (natBits d).reverse [] [] []) ≤ _
    rw [program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock]
    simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, state]

theorem addition_call (d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.addition (.start 0)), default, state (natBits d ++ natBits 3).reverse [] [] []⟩
      ⟨some (.copy .emit), default, state [] (natBits (d + 3)).reverse [] []⟩
      (10000 * (1 + (natBits d ++ natBits 3).length) ^ 2) := by
  refine lift Slot.work (fun _ _ h => Slot.work.inj h) Label.addition (.copy .emit)
    Prod.fst (fun v w => (w, v.2)) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.program (fun _ => rfl) default _ _ _ _ _ _ _
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.source_exec d 3) ?_ ?_ ?_
  · intro k; cases k <;> simp [state]
  · intro k; cases k <;> rfl
  · intro j hj
    cases j with
    | work k => exact (hj k rfl).elim
    | _ => rfl

theorem copy_call (bits : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.copy .emit), default, state [] bits.reverse [] []⟩
      ⟨some (.transfer 0), default, state [] bits.reverse bits []⟩
      (25 * (1 + bits.length) ^ 2) := by
  have e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program
      ⟨some .emit, getIO default, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple bits.reverse [] []⟩
      ⟨none, none, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple bits.reverse [] bits⟩ (25 * (1 + bits.length) ^ 2) := by
    refine ⟨2 * bits.reverse.length + 3, ?_, ?_⟩
    · simpa only [List.reverse_reverse, List.append_nil] using
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_complete bits.reverse [] (getIO default)).1
    · simpa only [List.length_reverse, List.length_nil, Nat.add_zero] using
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_clock_bound bits.reverse [] (getIO default)
  refine lift copyCode copyCode_inj Label.copy (.transfer 0) getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program (fun _ => rfl)
    default _ _ _ _ _ _ _ e ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj
    cases j with
    | work k => cases k <;> rfl
    | copied => exact (hj 2 rfl).elim
    | _ => rfl

theorem transfer_call (bits : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.transfer 0), default, state [] bits.reverse bits []⟩
      ⟨some .done, default, state [] bits.reverse [] bits.reverse⟩
      (20 * (1 + bits.length) ^ 2) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits [] (getIO default)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits [] (getIO default)
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at hr hc
  refine lift transferCode transferCode_inj Label.transfer .done getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl)
    default _ _ _ _ _ _ _ ⟨bits.length + 1, hr, hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj
    cases j with
    | work k => cases k <;> rfl
    | copied => exact (hj 0 rfl).elim
    | second => exact (hj 1 rfl).elim
    | temp => rfl

theorem source_exec (d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial d) ⟨none, default, finalState d⟩ (budget d) := by
  have e0 := start_call d
  have e1 := addition_call d
  have e2 := copy_call (natBits (d + 3))
  have e3 := transfer_call (natBits (d + 3))
  have hf : state [] (natBits (d + 3)).reverse [] (natBits (d + 3)).reverse = finalState d := by
    funext k
    cases k with
    | work k => cases k <;> simp [state, finalState, firstSlot, secondSlot]
    | _ => simp [state, finalState, firstSlot, secondSlot]
  have e4 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .done, default, state [] (natBits (d + 3)).reverse [] (natBits (d + 3)).reverse⟩
      ⟨none, default, state [] (natBits (d + 3)).reverse [] (natBits (d + 3)).reverse⟩ 1 :=
    ⟨1, rfl, le_rfl⟩
  simpa only [hf, budget] using (((e0.trans e1).trans e2).trans e3).trans e4

theorem count_length_bound (d : ℕ) : (natBits (d + 3)).length ≤ (natBits d).length + 6 := by
  have h := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.sum_bits_length d 3
  have hthree : (3 : ℕ).bits.length = 2 := rfl
  simp only [natBits_length]
  omega

def budgetCoefficient : ℕ := 400000
theorem budget_bound (d : ℕ) : budget d ≤ budgetCoefficient * (1 + (input d).length) ^ 2 := by
  let n := (natBits d).length
  let p := (natBits (d + 3)).length
  have hp : p ≤ n + 6 := count_length_bound d
  have hsum : 1 + n + (natBits 3).length ≤ 6 * (1 + n) := by change 1 + n + 5 ≤ _; omega
  have hp1 : 1 + p ≤ 7 * (1 + n) := by omega
  have hsum2 := Nat.pow_le_pow_left hsum 2
  have hp2 := Nat.pow_le_pow_left hp1 2
  have hn1 : 1 + n ≤ (1 + n) ^ 2 := Nat.le_pow (by decide)
  simp only [budget, List.length_append]
  change (1 + 5 * (2 * n + 5 + 2)) + 10000 * (1 + (n + 5)) ^ 2 +
    25 * (1 + p) ^ 2 + 20 * (1 + p) ^ 2 + 1 ≤ 400000 * (1 + n) ^ 2
  nlinarith only [hsum2, hp2, hn1, Nat.one_le_pow 2 (1 + n) (by omega)]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinCountPreparation
