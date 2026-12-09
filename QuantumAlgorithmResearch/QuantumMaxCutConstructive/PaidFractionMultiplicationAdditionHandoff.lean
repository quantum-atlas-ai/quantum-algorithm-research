import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionMultiplicationSemantics
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Physical handoff from two paid multiplier outputs to paid fraction addition.

Each multiplier leaves its canonical four-field output reversed on an output
stack.  Four paid transfers reverse both outputs and concatenate them in the
order expected by `PaidFractionAdditionFullPipeline`.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionMultiplicationAdditionHandoff
open PaidFractionMultiplication
open PaidFractionAdditionFullPipeline

inductive Slot where
  | first | second | tempFirst | tempSecond | input
  deriving DecidableEq, Fintype

inductive Stage where
  | firstToTemp | tempToInput | secondToTemp | tempSecondToInput
  deriving DecidableEq, Fintype

inductive Label where
  | transfer (s : Stage) (l : Fin 1)
  | done
  deriving DecidableEq, Fintype

instance : Inhabited Label := ⟨.transfer .firstToTemp 0⟩
abbrev Local := Option Bool
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local

def state (first second tempFirst tempSecond input : Bits) : Slot → Bits
  | .first => first
  | .second => second
  | .tempFirst => tempFirst
  | .tempSecond => tempSecond
  | .input => input

def code : Stage → Fin 2 → Slot
  | .firstToTemp, 0 => .first
  | .firstToTemp, _ => .tempFirst
  | .tempToInput, 0 => .tempFirst
  | .tempToInput, _ => .input
  | .secondToTemp, 0 => .second
  | .secondToTemp, _ => .tempSecond
  | .tempSecondToInput, 0 => .tempSecond
  | .tempSecondToInput, _ => .input

def next : Stage → Label
  | .firstToTemp => .transfer .tempToInput 0
  | .tempToInput => .transfer .secondToTemp 0
  | .secondToTemp => .transfer .tempSecondToInput 0
  | .tempSecondToInput => .done

def getIO (v : Local) := v
def putIO (_ : Local) (x : Option Bool) := x

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .transfer s l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (code s)
      (fun k => .transfer s k) (next s) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .done => .load (fun _ => default) .halt

private theorem code_inj (s : Stage) : Function.Injective (code s) := by
  cases s <;> intro x y h <;> fin_cases x <;> fin_cases y <;>
    simp [code] at h ⊢

private theorem frame_eq {K : Type} [DecidableEq K] (c : K → Slot)
    (hc : Function.Injective c) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (c k) = data k)
    (ho : ∀ j, (∀ k, c k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame c S data = T := by
  classical
  funext j
  by_cases h : ∃ k, c k = j
  · obtain ⟨k, rfl⟩ := h
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at c S data hc k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside c S data j (by simpa using h)]
    exact (ho j (by simpa using h)).symm

private theorem lift {K Λ σ : Type} [DecidableEq K]
    (c : K → Slot) (hc : Function.Injective c) (labels : Λ → Label)
    (ret : Label) (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v x, get (put v x) = x) (hp : ∀ v x y, put (put v x) y = put v y)
    (hs : ∀ v, put v (get v) = v)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt c labels ret get put (M l))
    (v : Local) (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ)
    (budget : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l, get v, s⟩ ⟨none, last, t⟩ budget)
    (hS : ∀ k, S (c k) = s k) (hT : ∀ k, T (c k) = t k)
    (hout : ∀ j, (∀ k, c k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), v, S⟩
      ⟨some ret, put v last, T⟩ budget := by
  obtain ⟨ticks, hr, hc0⟩ := e
  obtain ⟨hn, hnc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution c labels ret get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame c S) (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at c S data hc k)
    (fun data k b => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update c S data hc k b)
    hg hp M program hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same c S s hc hS
  have hf := frame_eq c hc S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some,
      Option.map_none, Option.getD_none, hs, hi, hf] using hn
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi]
      using hnc.trans_le hc0

private theorem done_step (S : Slot → Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, v, S⟩
      ⟨none, default, S⟩ 1 := ⟨1, rfl, le_rfl⟩

def handoffBudget (first second : Bits) : ℕ :=
  first.length * (2 * first.length + 5) + 3 +
    first.length * (2 * first.length + 5) + 3 +
    second.length * (2 * second.length + 5) + 3 +
    second.length * (2 * (second.length + first.length) + 5) + 3 + 1

theorem handoffBudget_bound {m n L : ℕ} (hm : m ≤ L) (hn : n ≤ L) :
    m * (2 * m + 5) + 3 +
        m * (2 * m + 5) + 3 +
        n * (2 * n + 5) + 3 +
        n * (2 * (n + m) + 5) + 3 + 1 ≤
      100 * (1 + L) ^ 2 := by
  have hm1 : m * (2 * m + 5) ≤ L * (2 * L + 5) := by
    exact Nat.mul_le_mul hm (by omega)
  have hn1 : n * (2 * n + 5) ≤ L * (2 * L + 5) := by
    exact Nat.mul_le_mul hn (by omega)
  have hn2 : n * (2 * (n + m) + 5) ≤ L * (4 * L + 5) := by
    exact Nat.mul_le_mul hn (by omega)
  nlinarith

theorem handoffBudget_bound_lengths {L : ℕ} (first second : Bits)
    (hfirst : first.length ≤ L) (hsecond : second.length ≤ L) :
    handoffBudget first second ≤ 100 * (1 + L) ^ 2 := by
  exact handoffBudget_bound hfirst hsecond

theorem source_exec (first second : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.transfer .firstToTemp 0), default,
        state first second [] [] []⟩
      ⟨none, default, state [] [] [] [] (second ++ first)⟩
      (handoffBudget first second) := by
  let S0 := state first second [] [] []
  let S1 := state [] second first.reverse [] []
  let S2 := state [] second [] [] first
  let S3 := state [] [] [] second.reverse first
  let S4 := state [] [] [] [] (second ++ first)
  have e0 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run first [] none
  have c0 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock first [] none
  have e0' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram
      ⟨some 0, none, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair first []⟩
      ⟨none, none, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] first.reverse⟩
      (first.length * (2 * first.length + 5) + 3) := by
    refine ⟨first.length + 1, ?_, ?_⟩
    · simpa only [List.append_nil] using e0
    · simpa only [List.length_nil, Nat.add_zero] using c0.le
  have h0 := lift (code .firstToTemp) (code_inj .firstToTemp)
    (fun l => .transfer .firstToTemp l) (next .firstToTemp)
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) default S0 S1
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair first [])
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] first.reverse)
    0 default (first.length * (2 * first.length + 5) + 3)
    e0'
    (by intro k; fin_cases k <;> rfl)
    (by intro k; fin_cases k <;> rfl)
    (by
      intro j hj
      fin_cases j
      · exact (hj 0 rfl).elim
      · rfl
      · exact (hj 1 rfl).elim
      · rfl
      · rfl)
  have e1 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run first.reverse [] none
  have c1 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock first.reverse [] none
  have hlen1 : first.reverse.length = first.length := by simp
  rw [hlen1] at e1 c1
  have e1' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram
      ⟨some 0, none, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair first.reverse []⟩
      ⟨none, none, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] first⟩
      (first.length * (2 * first.length + 5) + 3) := by
    refine ⟨first.length + 1, ?_, ?_⟩
    · simpa only [List.reverse_reverse, List.append_nil] using e1
    · simpa only [List.length_reverse, List.length_nil, Nat.add_zero] using c1.le
  have h1 := lift (code .tempToInput) (code_inj .tempToInput)
    (fun l => .transfer .tempToInput l) (next .tempToInput)
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) none S1 S2
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair first.reverse [])
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] first)
    0 default (first.length * (2 * first.length + 5) + 3)
    e1'
    (by intro k; fin_cases k <;> rfl)
    (by intro k; fin_cases k <;> rfl)
    (by
      intro j hj
      fin_cases j
      · rfl
      · rfl
      · exact (hj 0 rfl).elim
      · rfl
      · exact (hj 1 rfl).elim)
  have e2 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run second [] none
  have c2 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock second [] none
  have e2' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram
      ⟨some 0, none, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair second []⟩
      ⟨none, none, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] second.reverse⟩
      (second.length * (2 * second.length + 5) + 3) := by
    refine ⟨second.length + 1, ?_, ?_⟩
    · simpa only [List.append_nil] using e2
    · simpa only [List.length_nil, Nat.add_zero] using c2.le
  have h2 := lift (code .secondToTemp) (code_inj .secondToTemp)
    (fun l => .transfer .secondToTemp l) (next .secondToTemp)
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) none S2 S3
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair second [])
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] second.reverse)
    0 default (second.length * (2 * second.length + 5) + 3)
    e2'
    (by intro k; fin_cases k <;> rfl)
    (by intro k; fin_cases k <;> rfl)
    (by
      intro j hj
      fin_cases j
      · rfl
      · exact (hj 0 rfl).elim
      · rfl
      · exact (hj 1 rfl).elim
      · rfl)
  have e3 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run second.reverse first none
  have c3 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock second.reverse first none
  have hlen3 : second.reverse.length = second.length := by simp
  rw [hlen3] at e3 c3
  have e3' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram
      ⟨some 0, none, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair second.reverse first⟩
      ⟨none, none, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] (second ++ first)⟩
      (second.length * (2 * (second.length + first.length) + 5) + 3) := by
    refine ⟨second.length + 1, ?_, ?_⟩
    · simpa only [List.reverse_reverse] using e3
    · simpa only [List.length_reverse] using c3.le
  have h3 := lift (code .tempSecondToInput) (code_inj .tempSecondToInput)
    (fun l => .transfer .tempSecondToInput l) (next .tempSecondToInput)
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) none S3 S4
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair second.reverse first)
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] (second ++ first))
    0 default (second.length * (2 * (second.length + first.length) + 5) + 3)
    e3'
    (by intro k; fin_cases k <;> rfl)
    (by intro k; fin_cases k <;> rfl)
    (by
      intro j hj
      fin_cases j
      · rfl
      · rfl
      · rfl
      · exact (hj 0 rfl).elim
      · exact (hj 1 rfl).elim)
  have hall := ((h0.trans h1).trans h2).trans h3
  have hall' := hall.trans (done_step S4 default)
  rcases hall' with ⟨ticks, hr, hc⟩
  refine ⟨ticks, ?_, ?_⟩
  · simpa [S0, S1, S2, S3, S4] using hr
  · exact hc

theorem multiplication_outputs_exec (x₁ y₁ x₂ y₂ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.transfer .firstToTemp 0), default,
        state
          (PaidFractionMultiplication.output
            x₁.num.1 x₁.num.2 x₁.den.1 x₁.den.2
            y₁.num.1 y₁.num.2 y₁.den.1 y₁.den.2).reverse
          (PaidFractionMultiplication.output
            x₂.num.1 x₂.num.2 x₂.den.1 x₂.den.2
            y₂.num.1 y₂.num.2 y₂.den.1 y₂.den.2).reverse [] [] []⟩
      ⟨none, default, state [] [] [] []
        (PaidFractionAdditionFullPipeline.inputOfFractions
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x₁ y₁)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x₂ y₂))⟩
      (handoffBudget
        (PaidFractionMultiplication.output
          x₁.num.1 x₁.num.2 x₁.den.1 x₁.den.2
          y₁.num.1 y₁.num.2 y₁.den.1 y₁.den.2).reverse
        (PaidFractionMultiplication.output
          x₂.num.1 x₂.num.2 x₂.den.1 x₂.den.2
          y₂.num.1 y₂.num.2 y₂.den.1 y₂.den.2).reverse) := by
  have h := source_exec
    (PaidFractionMultiplication.output
      x₁.num.1 x₁.num.2 x₁.den.1 x₁.den.2
      y₁.num.1 y₁.num.2 y₁.den.1 y₁.den.2).reverse
    (PaidFractionMultiplication.output
      x₂.num.1 x₂.num.2 x₂.den.1 x₂.den.2
      y₂.num.1 y₂.num.2 y₂.den.1 y₂.den.2).reverse
  simpa only [PaidFractionMultiplication.output_pair_add_input, List.reverse_append] using h

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionMultiplicationAdditionHandoff
