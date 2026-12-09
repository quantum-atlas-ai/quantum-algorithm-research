import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.CanonicalNatMultiplication
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantGridTable
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantMachinRecurrence
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-!
# A physical Machin-term codec from power, odd index and one sign bit

The input supplies the two canonical natural fields and a trailing sign bit.
One fixed finite program reads that bit, multiplies the fields, emits the sign
unit and zero denominator field, and clears all scratch. It does not compute
the supplied power/odd index or update the atan accumulator.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinTerm
abbrev MulSlot := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Slot
inductive Slot where
  | work (k : MulSlot) | temp | output
  deriving DecidableEq, Fintype
inductive Label where
  | start | multiply (l : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Label) | signPrefix
  | copy1 (l : Fin 1) | copy2 (l : Fin 1) | suffix | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.start⟩
abbrev Local := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Local × Bool
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
def store (raw product temp output : Bits) : Slot → Bits
  | .work .raw => raw | .work .output => product | .work _ => []
  | .temp => temp | .output => output
def signPrefix (negative : Bool) : Bits :=
  natBits (if negative then 0 else 1) ++ natBits (if negative then 1 else 0)
def input (power odd : ℕ) (negative : Bool) : Bits :=
  (natBits power ++ natBits odd) ++ [negative]
def output (power odd : ℕ) (negative : Bool) : Bits :=
  signPrefix negative ++ natBits (power * odd) ++ natBits 0
def getIO (v : Local) : Symbol := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.getIO v.1
def putIO (v : Local) (w : Symbol) : Local :=
  (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.putIO v.1 w, v.2)
def copy1Code : Fin 2 → Slot | 0 => .work .output | _ => .temp
def copy2Code : Fin 2 → Slot | 0 => .temp | _ => .output
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .start => .pop (.work .raw) (fun v bit => (v.1, bit.getD false))
      (.goto (fun _ => .multiply (.start 0)))
  | .multiply l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.work Label.multiply .signPrefix Prod.fst
      (fun v w => (w, v.2)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.program l)
  | .signPrefix => .branch Prod.snd
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits .output (signPrefix true) (.goto (fun _ => .copy1 0)))
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits .output (signPrefix false) (.goto (fun _ => .copy1 0)))
  | .copy1 l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt copy1Code Label.copy1 (.copy2 0)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .copy2 l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt copy2Code Label.copy2 .suffix
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .suffix => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits .output (natBits 0) (.goto (fun _ => .done))
  | .done => .load (fun _ => default) .halt

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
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

theorem prefix_length (negative : Bool) : (signPrefix negative).length = 4 := by
  cases negative <;> rfl

theorem start_call (raw : Bits) (negative : Bool) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init (.work .raw) (negative :: raw.reverse))
      ⟨some (.multiply (.start 0)), (default, negative), store raw.reverse [] [] []⟩
      (2 * raw.length + 4) := by
  have hi : (TM2.init (.work .raw) (negative :: raw.reverse) : Config) =
      ⟨some .start, default, store (negative :: raw.reverse) [] [] []⟩ := by
    change (⟨some .start, default, Function.update (fun _ => []) (.work .raw)
      (negative :: raw.reverse)⟩ : Config) = _
    congr 1
    funext k
    cases k with
    | work k => cases k <;> simp [store]
    | temp => simp [store]
    | output => simp [store]
  rw [hi]
  refine ⟨1, ?_, ?_⟩
  · simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux, store,
      List.head?_cons, Option.getD_some, List.tail_cons]
    congr 2
    funext k
    cases k with
    | work k => cases k <;> simp [store]
    | temp => simp [store]
    | output => simp [store]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, store]
    omega

theorem multiply_call (power odd : ℕ) (negative : Bool) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.multiply (.start 0)), (default, negative),
        store (natBits power ++ natBits odd).reverse [] [] []⟩
      ⟨some .signPrefix, (default, negative), store [] (natBits (power * odd)).reverse [] []⟩
      (20000 * (1 + (natBits power ++ natBits odd).length) ^ 3) := by
  refine lift Slot.work (fun _ _ h => Slot.work.inj h) Label.multiply .signPrefix
    Prod.fst (fun v w => (w, v.2)) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ => rfl) Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.program (fun _ => rfl)
    (default, negative) _ _ _ _ _ _ _ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.source_exec power odd)
    ?_ ?_ ?_
  · intro k; cases k <;> simp [store]
  · intro k; cases k <;> rfl
  · intro j hj
    cases j with
    | work k => exact (hj k rfl).elim
    | temp => rfl
    | output => rfl

theorem prefix_call (product : Bits) (negative : Bool) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .signPrefix, (default, negative), store [] product [] []⟩
      ⟨some (.copy1 0), (default, negative), store [] product [] (signPrefix negative).reverse⟩ 25 := by
  refine ⟨1, ?_, ?_⟩
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one]
    cases negative <;>
      simp [TM2.step, program, TM2.stepAux, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step]
    all_goals
      funext k
      cases k with
      | work k => cases k <;> simp [store]
      | temp => simp [store]
      | output => simp [store]
  · cases negative <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock, store, signPrefix, natBits]

private theorem copyCode_inj (which : Bool) :
    Function.Injective (if which then copy2Code else copy1Code) := by
  cases which <;> intro x y h <;> fin_cases x <;> fin_cases y <;>
    simp_all [copy1Code, copy2Code]

theorem copy1_call (product out : Bits) (negative : Bool) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.copy1 0), (default, negative), store [] product [] out⟩
      ⟨some (.copy2 0), (default, negative), store [] [] product.reverse out⟩
      (20 * (1 + product.length) ^ 2) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run product [] (getIO (default, negative))
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock product [] (getIO (default, negative))
  simp only [List.length_nil, Nat.add_zero, List.append_nil] at hr hc
  refine lift copy1Code (copyCode_inj false) Label.copy1 (.copy2 0)
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) (default, negative) _ _ _ _ _ _ _
    ⟨product.length + 1, hr, hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj
    cases j with
    | work k => cases k <;> first | rfl | exact (hj 0 rfl).elim
    | temp => exact (hj 1 rfl).elim
    | output => rfl

theorem copy2_call (product out : Bits) (negative : Bool) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.copy2 0), (default, negative), store [] [] product out⟩
      ⟨some .suffix, (default, negative), store [] [] [] (product.reverse ++ out)⟩
      (20 * (1 + product.length + out.length) ^ 2) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run product out (getIO (default, negative))
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock product out (getIO (default, negative))
  refine lift copy2Code (copyCode_inj true) Label.copy2 .suffix
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) (default, negative) _ _ _ _ _ _ _
    ⟨product.length + 1, hr, hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj
    cases j with
    | work k => cases k <;> rfl
    | temp => exact (hj 0 rfl).elim
    | output => exact (hj 1 rfl).elim

theorem suffix_call (out : Bits) (negative : Bool) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .suffix, (default, negative), store [] [] [] out⟩
      ⟨some .done, (default, negative), store [] [] [] ((natBits 0).reverse ++ out)⟩
      (2 * out.length + 4) := by
  refine ⟨1, ?_, ?_⟩
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one]
    simp [TM2.step, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step, TM2.stepAux]
    funext k
    cases k with
    | work k => cases k <;> simp [store]
    | temp => simp [store]
    | output => simp [store]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, store, natBits]
    omega

def budget (power odd : ℕ) : ℕ :=
  let n := (natBits power ++ natBits odd).length
  let p := (natBits (power * odd)).length
  (2 * n + 4) + 20000 * (1 + n) ^ 3 + 25 +
    20 * (1 + p) ^ 2 + 20 * (1 + p + 4) ^ 2 + (2 * (p + 4) + 4) + 1

theorem source_exec (power odd : ℕ) (negative : Bool) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init (.work .raw) (input power odd negative).reverse)
      ⟨none, default, Function.update (fun _ => []) .output
        (output power odd negative).reverse⟩ (budget power odd) := by
  have e0 := start_call (natBits power ++ natBits odd) negative
  have e1 := multiply_call power odd negative
  have e2 := prefix_call (natBits (power * odd)).reverse negative
  have e3 := copy1_call (natBits (power * odd)).reverse (signPrefix negative).reverse negative
  have e4 := copy2_call (natBits (power * odd)) (signPrefix negative).reverse negative
  have e5 := suffix_call ((natBits (power * odd)).reverse ++ (signPrefix negative).reverse) negative
  have e6 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .done, (default, negative),
        store [] [] [] ((natBits 0).reverse ++
          ((natBits (power * odd)).reverse ++ (signPrefix negative).reverse))⟩
      ⟨none, default, store [] [] [] (output power odd negative).reverse⟩ 1 := by
    refine ⟨1, ?_, le_rfl⟩
    simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, program, TM2.step, TM2.stepAux, output, List.reverse_append]
  have ee := (((((e0.trans e1).trans e2).trans e3).trans
    (by simpa only [List.reverse_reverse] using e4)).trans e5).trans e6
  have hf (bits : Bits) : store [] [] [] bits = Function.update (fun _ => []) .output bits := by
    funext k
    cases k with
    | work k => cases k <;> simp [store]
    | temp => simp [store]
    | output => simp [store]
  simpa only [input, output, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.length_reverse, List.length_append, prefix_length,
    budget, hf] using ee

theorem output_length (power odd : ℕ) (negative : Bool) :
    (output power odd negative).length ≤ 3 * (input power odd negative).length + 6 := by
  have hp := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.product_bits_length power odd
  simp only [output, input, List.length_append, List.length_singleton, prefix_length, natBits_length]
  change _ + (2 * (power * odd).bits.length + 1) + (2 * 0 + 1) ≤ _
  omega

theorem budget_bound (power odd : ℕ) (negative : Bool) :
    budget power odd ≤ 100000 * (1 + (input power odd negative).length) ^ 3 := by
  let n := (natBits power ++ natBits odd).length
  let p := (natBits (power * odd)).length
  have hp : p ≤ 2 * n + 1 := by
    have hm := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.product_bits_length power odd
    simp only [n, p, List.length_append, natBits_length]
    omega
  have h1 : 1 + p ≤ 2 * (n + 2) := by omega
  have h2 : 1 + p + 4 ≤ 6 * (n + 2) := by omega
  have h1sq := Nat.pow_le_pow_left h1 2
  have h2sq := Nat.pow_le_pow_left h2 2
  have hcube : (1 + n) ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hn : (input power odd negative).length = n + 1 := by
    simp only [input, List.length_append, List.length_singleton, n]
  rw [hn]
  change (2 * n + 4) + 20000 * (1 + n) ^ 3 + 25 +
    20 * (1 + p) ^ 2 + 20 * (1 + p + 4) ^ 2 + (2 * (p + 4) + 4) + 1 ≤ _
  nlinarith only [hp, h1sq, h2sq, hcube, Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 2), Nat.zero_le n]

/-- The sign is read from the input tape; this is one machine for both signs
and all natural fields. Positive denominator is only needed for the Frac bridge. -/
theorem raw_term :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧
      ∀ (power odd : ℕ) (negative : Bool),
        Runs M (input power odd negative) (output power odd negative)
          (coef * (1 + (input power odd negative).length) ^ 3)
          (coef * (1 + (input power odd negative).length) ^ 3) := by
  obtain ⟨q, M, C, hC, hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program (.work .raw) .output
  refine ⟨q, 101000 * C, M, Nat.mul_pos (by decide) hC, ?_⟩
  intro power odd negative
  obtain ⟨steps, hr, hc⟩ := source_exec power odd negative
  have hh := hM (input power odd negative) (output power odd negative) steps default hr
  have hout : 1 + (output power odd negative).length ≤
      7 * (1 + (input power odd negative).length) := by
    have h := output_length power odd negative
    omega
  have hs := Nat.pow_le_pow_left hout 2
  have h23 := Nat.pow_le_pow_right
    (show 0 < 1 + (input power odd negative).length by omega) (by decide : 2 ≤ 3)
  have hb := budget_bound power odd negative
  have htotal : (1 + (input power odd negative).length) ^ 2 +
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program steps
        (TM2.init (.work .raw) (input power odd negative).reverse) +
      (1 + (output power odd negative).length) ^ 2 ≤
      101000 * (1 + (input power odd negative).length) ^ 3 := by
    nlinarith only [hc, hb, hs, h23]
  have hm := Nat.mul_le_mul_left C htotal
  rw [show C * (101000 * (1 + (input power odd negative).length) ^ 3) =
      101000 * C * (1 + (input power odd negative).length) ^ 3 by ring] at hm
  exact runs_mono hh hm hm

theorem output_termData (power odd : ℕ) (negative : Bool) (hp : 0 < power) (ho : 0 < odd) :
    output power odd negative = RedundantGridTable.encode
      (RedundantMachinRecurrence.termData negative power odd hp ho) := by
  cases negative <;> rfl

theorem output_originalTerm (v L : ℕ) (hv : 0 < v) :
    output (v ^ (2 * L + 1)) (2 * L + 1) (RedundantMachinRecurrence.parity L) =
      RedundantGridTable.encode (RedundantMachinRecurrence.originalTerm v L) := by
  rw [← RedundantMachinRecurrence.term_eq v L hv]
  exact output_termData _ _ _ (pow_pos hv _) (by omega)

/-- Same physical execution specialized to the exact term used by the original
atan definition. The exponent, odd value and sign remain supplied input data. -/
theorem source_originalTerm (v L : ℕ) (hv : 0 < v) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      (TM2.init (.work .raw) (input (v ^ (2 * L + 1)) (2 * L + 1)
        (RedundantMachinRecurrence.parity L)).reverse)
      ⟨none, default, Function.update (fun _ => []) .output
        (RedundantGridTable.encode (RedundantMachinRecurrence.originalTerm v L)).reverse⟩
      (budget (v ^ (2 * L + 1)) (2 * L + 1)) := by
  simpa only [output_originalTerm v L hv] using
    source_exec (v ^ (2 * L + 1)) (2 * L + 1) (RedundantMachinRecurrence.parity L)

theorem raw_originalTerm :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧
      ∀ (v L : ℕ) (_hv : 0 < v),
        Runs M (input (v ^ (2 * L + 1)) (2 * L + 1) (RedundantMachinRecurrence.parity L))
          (RedundantGridTable.encode (RedundantMachinRecurrence.originalTerm v L))
          (coef * (1 + (input (v ^ (2 * L + 1)) (2 * L + 1)
            (RedundantMachinRecurrence.parity L)).length) ^ 3)
          (coef * (1 + (input (v ^ (2 * L + 1)) (2 * L + 1)
            (RedundantMachinRecurrence.parity L)).length) ^ 3) := by
  obtain ⟨q, coef, M, hc, hM⟩ := raw_term
  refine ⟨q, coef, M, hc, ?_⟩
  intro v L hv
  simpa only [output_originalTerm v L hv] using
    hM (v ^ (2 * L + 1)) (2 * L + 1) (RedundantMachinRecurrence.parity L)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinTerm
