import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionMultiplicationSemantics
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidPairMultiplication
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! A real unary square producer from one reversed fraction codec.

Two readonly copies and a paid transfer construct the multiplier's eight-field
input from a single four-field source. The source is preserved, and the output
has the same reversed codec direction as the existing arithmetic producers.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionSquare

abbrev Slot := PaidFractionMultiplication.Slot ⊕ Fin 3
inductive Label where
  | copy (second : Bool) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label)
  | transfer (l : Fin 1)
  | reset
  | multiply (l : PaidFractionMultiplication.Label)
  | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.copy false .emit⟩
abbrev Local := PaidFractionMultiplication.Local × Symbol
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local

def getIO (v : Local) : Symbol := v.2
def putIO (v : Local) (bit : Symbol) : Local := (v.1, bit)
def getMultiply (v : Local) := v.1
def putMultiply (v : Local) (w : PaidFractionMultiplication.Local) : Local := (w, v.2)
def rawSlot : PaidFractionMultiplication.Slot := .work (.work .raw)
def childInput (bits : Bits) : PaidFractionMultiplication.Slot → Bits :=
  Function.update (fun _ => []) rawSlot bits
def state (source restore staging : Bits)
    (child : PaidFractionMultiplication.Slot → Bits) : Slot → Bits
  | .inl k => child k
  | .inr i => if i = 0 then source else if i = 1 then restore else staging
def copyCode : Fin 3 → Slot
  | 0 => .inr 0
  | 1 => .inr 1
  | _ => .inr 2
def transferCode : Fin 2 → Slot
  | 0 => .inr 2
  | _ => .inl rawSlot
def afterCopy (second : Bool) : Label :=
  if second then .transfer 0 else .copy true .emit

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .copy second l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt copyCode (Label.copy second) (afterCopy second)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l)
  | .transfer l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer .reset
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .reset => .load (fun _ => default) (.goto (fun _ => .multiply (.start 0)))
  | .multiply l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Sum.inl Label.multiply .done
      getMultiply putMultiply (PaidFractionMultiplication.program l)
  | .done => .load (fun _ => default) .halt

private theorem copyCode_inj : Function.Injective copyCode := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [copyCode] at h ⊢
private theorem transferCode_inj : Function.Injective transferCode := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [transferCode] at h ⊢

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases h : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := h
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using h)]
    exact (ho j (by simpa using h)).symm

private theorem lift {K Λ σ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label)
    (ret : Label) (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v x, get (put v x) = x) (hp : ∀ v x y, put (put v x) y = put v y)
    (hs : ∀ v, put v (get v) = v)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (v : Local) (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ)
    (fee : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l, get v, s⟩ ⟨none, last, t⟩ fee)
    (hS : ∀ k, S (code k) = s k) (hT : ∀ k, T (code k) = t k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), v, S⟩
      ⟨some ret, put v last, T⟩ fee := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S) (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bit => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bit)
    hg hp M program hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some,
      Option.map_none, Option.getD_none, hs, hi, hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi]
      using hC.trans_le hc

def copyBudget (bits output : Bits) : ℕ :=
  bits.length * (5 * bits.length + 2 * output.length + 12) + 7
def prepareBudget (bits : Bits) : ℕ :=
  copyBudget bits [] + copyBudget bits bits.reverse +
    ((bits.reverse ++ bits.reverse).length *
      (2 * (bits.reverse ++ bits.reverse).length + 5) + 3)

theorem prepareBudget_closed_form (bits : Bits) :
    prepareBudget bits = 20 * bits.length ^ 2 + 34 * bits.length + 17 := by
  simp only [prepareBudget, copyBudget, List.length_nil, List.length_reverse,
    List.length_append]
  ring

theorem copy_call (second : Bool) (bits output : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.copy second .emit), v, state bits [] output (childInput [])⟩
      ⟨some (afterCopy second), putIO v none,
        state bits [] (bits.reverse ++ output) (childInput [])⟩
      (copyBudget bits output) := by
  have e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program
      ⟨some .emit, getIO v, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple bits [] output⟩
      ⟨none, none, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple bits [] (bits.reverse ++ output)⟩
      (copyBudget bits output) :=
    ⟨2 * bits.length + 3, (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_complete bits output (getIO v)).1,
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_complete bits output (getIO v)).2.le⟩
  refine lift copyCode copyCode_inj (Label.copy second) (afterCopy second)
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program (fun _ => rfl) v _ _ _ _ _ _ _ e ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj
    cases j with
    | inl _ => rfl
    | inr i =>
        fin_cases i
        · exact (hj 0 rfl).elim
        · exact (hj 1 rfl).elim
        · exact (hj 2 rfl).elim

theorem prepare_exec (bits : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.copy false .emit), default, state bits [] [] (childInput [])⟩
      ⟨some .reset, default, state bits [] [] (childInput (bits ++ bits))⟩
      (prepareBudget bits) := by
  let word := bits.reverse ++ bits.reverse
  have e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram
      ⟨some 0, none, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair word []⟩
      ⟨none, none, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] (bits ++ bits)⟩
      (word.length * (2 * word.length + 5) + 3) := by
    refine ⟨word.length + 1, ?_, ?_⟩
    · simpa only [word, List.reverse_append, List.reverse_reverse, List.append_nil]
        using Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run word [] none
    · simpa only [List.length_nil, Nat.add_zero] using
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock word [] none).le
  have transfer := lift transferCode transferCode_inj Label.transfer .reset
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) default
    (state bits [] word (childInput [])) (state bits [] [] (childInput (bits ++ bits)))
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair word []) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] (bits ++ bits)) 0 none _ e
    (by intro k; fin_cases k <;> simp [state, transferCode, childInput, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair])
    (by intro k; fin_cases k <;> simp [state, transferCode, childInput, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair])
    (by
      intro j hj
      cases j with
      | inl k =>
          have h : k ≠ rawSlot := by intro h; subst k; exact hj 1 rfl
          simp [state, childInput, Function.update_of_ne h]
      | inr i =>
          fin_cases i
          · rfl
          · rfl
          · exact (hj 0 rfl).elim)
  have c0 := copy_call false bits [] default
  have c1 := copy_call true bits bits.reverse default
  simp only [List.append_nil] at c0
  have hdefault : putIO (default : Local) none = default := rfl
  simpa only [copyBudget, prepareBudget, afterCopy, Bool.false_eq_true, if_false,
    if_true, hdefault, List.append_nil, word] using (c0.trans c1).trans transfer

def initial (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Config :=
  ⟨some (.copy false .emit), default,
    state (RedundantGridTable.encode x).reverse [] [] (childInput [])⟩
def finalState (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot → Bits :=
  state (RedundantGridTable.encode x).reverse [] []
    (Function.update (fun _ => []) .output
      (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x)).reverse)
def budget (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : ℕ :=
  prepareBudget (RedundantGridTable.encode x).reverse + 1 +
    5000000 * (1 + 2 * (RedundantGridTable.encode x).length) ^ 3 + 1

theorem budget_bound {b : ℕ} {x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac}
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b x) :
    budget x ≤ 5100000 * (16 * b + 25) ^ 3 := by
  let n := (RedundantGridTable.encode x).length
  have hl := RedundantGridTable.encode_length hx
  have hbase : 1 + 2 * n ≤ 16 * b + 25 := by dsimp [n]; omega
  have hsmall : 20 * n ^ 2 + 34 * n + 19 ≤ 100000 * (1 + 2 * n) ^ 3 := by
    nlinarith [Nat.zero_le (n ^ 3)]
  calc
    budget x = 5000000 * (1 + 2 * n) ^ 3 + (20 * n ^ 2 + 34 * n + 19) := by
      simp only [budget, prepareBudget_closed_form, List.length_reverse]
      dsimp [n]
      ring
    _ ≤ 5100000 * (1 + 2 * n) ^ 3 := by omega
    _ ≤ 5100000 * (16 * b + 25) ^ 3 := by
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)

theorem square_input (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    (PaidFractionMultiplication.input x.num.1 x.num.2 x.den.1 x.den.2
      x.num.1 x.num.2 x.den.1 x.den.2).reverse =
      (RedundantGridTable.encode x).reverse ++ (RedundantGridTable.encode x).reverse := by
  simp [PaidFractionMultiplication.input, RedundantGridTable.encode,
    List.reverse_append, List.append_assoc]

theorem source_exec (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial x) ⟨none, default, finalState x⟩ (budget x) := by
  let bits := (RedundantGridTable.encode x).reverse
  let S := state bits [] [] (childInput (bits ++ bits))
  have reset : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .reset, default, S⟩
      ⟨some (.multiply (.start 0)), default, S⟩ 1 := ⟨1, rfl, le_rfl⟩
  have m := PaidFractionMultiplication.source_exec
    x.num.1 x.num.2 x.den.1 x.den.2 x.num.1 x.num.2 x.den.1 x.den.2
  have hInput : (TM2.init (.work (.work .raw))
      (PaidFractionMultiplication.input x.num.1 x.num.2 x.den.1 x.den.2
        x.num.1 x.num.2 x.den.1 x.den.2).reverse : PaidFractionMultiplication.Config) =
      ⟨some (.start 0), default, childInput (bits ++ bits)⟩ := by
    rw [square_input]
    rfl
  rw [hInput] at m
  have mul := lift Sum.inl (fun _ _ h => Sum.inl.inj h) Label.multiply .done
    getMultiply putMultiply (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidFractionMultiplication.program (fun _ => rfl) (default : Local)
    S (finalState x) _ _ (.start 0) default _ m
    (by intro k; rfl)
    (by
      intro k
      cases k with
      | arg i => fin_cases i <;> simp [finalState, state, PaidFractionMultiplication.state,
          PaidFractionMultiplication.operands]
      | output => simp [finalState, state, PaidFractionMultiplication.state,
          PaidFractionMultiplication.output_encode_mul]
      | work k =>
          cases k with
          | arg i => simp [finalState, state, PaidFractionMultiplication.state]
          | output => simp [finalState, state, PaidFractionMultiplication.state]
          | work k => cases k <;> simp [finalState, state, PaidFractionMultiplication.state])
    (by
      intro j hj
      cases j with
      | inl k => exact (hj k rfl).elim
      | inr i => rfl)
  have done : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, default, finalState x⟩
      ⟨none, default, finalState x⟩ 1 := ⟨1, rfl, le_rfl⟩
  have hlen :
      (PaidFractionMultiplication.input x.num.1 x.num.2 x.den.1 x.den.2
        x.num.1 x.num.2 x.den.1 x.den.2).length =
        2 * (RedundantGridTable.encode x).length := by
    have h := congrArg List.length (square_input x)
    simp only [List.length_reverse, List.length_append] at h
    omega
  simpa only [initial, budget, S, bits, getIO, putIO, getMultiply, putMultiply, hlen]
    using (((prepare_exec bits).trans reset).trans mul).trans done

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionSquare
