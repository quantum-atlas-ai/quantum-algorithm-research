import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionProducts
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionTapeReader
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidPairMultiplication
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidSumProducts
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! One finite outer shell for product generation followed by tape reading.

The producer's output stack is the reader's raw input stack in the same
parent slot space.  The producer and reader remain separately verified
components, but this shell pays the physical handoff and calls them in one
finite program.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionPipeline
open PaidFractionAdditionProducts
open PaidFractionAdditionTapeReader
open PaidFractionAdditionAddBridge

inductive Slot where
  | tape
  | product (k : PaidFractionAdditionProducts.Slot)
  | reader (k : PaidFractionAdditionTapeReader.Slot)
  deriving DecidableEq, Fintype

inductive Label where
  | product (l : PaidFractionAdditionProducts.Label)
  | afterProduct
  | reader (l : PaidFractionAdditionTapeReader.Label)
  | done
  deriving DecidableEq, Fintype

instance : Inhabited Label := ⟨.product (.start 0)⟩
abbrev Local := PaidFractionAdditionProducts.Local × PaidFractionAdditionTapeReader.Local
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local

def productCode : PaidFractionAdditionProducts.Slot → Slot
  | .output => .tape
  | k => .product k

def readerCode : PaidFractionAdditionTapeReader.Slot → Slot
  | .raw => .tape
  | k => .reader k

def state (tape : Bits)
    (p : PaidFractionAdditionProducts.Slot → Bits)
    (r : PaidFractionAdditionTapeReader.Slot → Bits) : Slot → Bits
  | .tape => tape
  | .product .output => []
  | .product k => p k
  | .reader .raw => []
  | .reader k => r k

def finalState (a b c d e f g h : ℕ) : Slot → Bits :=
  state []
    (PaidFractionAdditionProducts.state
      (PaidFractionAdditionProducts.operands [] [] [] [] [] [] [] [])
      [] [] [] (PaidFractionAdditionProducts.output a b c d e f g h).reverse)
    (PaidFractionAdditionTapeReader.state [] [] [] []
      (PaidFractionAdditionTapeReader.operands [] [] [] []
        (c * g + d * h).bits (c * h + d * g).bits)
      (PaidFractionAdditionTapeReader.fieldsOutput
        (leftFirst a b c d e f g h)
        (leftSecond a b c d e f g h)
        (rightFirst a b c d e f g h)
        (rightSecond a b c d e f g h)
        (c * g + d * h) (c * h + d * g)))

def fourFieldOutput (a b c d e f g h : ℕ) : Fin 4 → Bits
  | 0 => (natBits
      (leftFirst a b c d e f g h + rightFirst a b c d e f g h)).reverse
  | 1 => (natBits
      (leftSecond a b c d e f g h + rightSecond a b c d e f g h)).reverse
  | 2 => (c * g + d * h).bits
  | _ => (c * h + d * g).bits

def finalField (S : Slot → Bits) : Fin 4 → Bits
  | 0 => S (.reader (.consumer (.child (.leftWork .output))))
  | 1 => S (.reader (.consumer (.child (.rightWork .output))))
  | 2 => S (.reader (.arg 4))
  | _ => S (.reader (.arg 5))

theorem finalState_fourField (a b c d e f g h : ℕ) :
    finalField (finalState a b c d e f g h) =
      fourFieldOutput a b c d e f g h := by
  funext i
  fin_cases i
  · change
      PaidFourFieldPairAdditionProgram.state
          (PaidFourFieldPairRouting.operands [] [] [] []) [] []
          (natBits
            (leftFirst a b c d e f g h + rightFirst a b c d e f g h)).reverse
          (natBits
            (leftSecond a b c d e f g h + rightSecond a b c d e f g h)).reverse
          (.leftWork .output) =
        (natBits
          (leftFirst a b c d e f g h + rightFirst a b c d e f g h)).reverse
    rfl
  · change
      PaidFourFieldPairAdditionProgram.state
          (PaidFourFieldPairRouting.operands [] [] [] []) [] []
          (natBits
            (leftFirst a b c d e f g h + rightFirst a b c d e f g h)).reverse
          (natBits
            (leftSecond a b c d e f g h + rightSecond a b c d e f g h)).reverse
          (.rightWork .output) =
        (natBits
          (leftSecond a b c d e f g h + rightSecond a b c d e f g h)).reverse
    rfl
  · change
      (PaidFractionAdditionTapeReader.operands [] [] [] []
        (c * g + d * h).bits (c * h + d * g).bits) 4 =
        (c * g + d * h).bits
    rfl
  · change
      (PaidFractionAdditionTapeReader.operands [] [] [] []
        (c * g + d * h).bits (c * h + d * g).bits) 5 =
        (c * h + d * g).bits
    rfl

def productBudget (a b c d e f g h : ℕ) : ℕ :=
  10000000 *
    (1 + (PaidFractionAdditionProducts.input a b c d e f g h).length) ^ 3

def readerBudget (a b c d e f g h : ℕ) : ℕ :=
  1003080 *
    (1 +
      (PaidFractionAdditionFieldsProgram.productInput a b c d e f g h).length) ^ 3 + 2

def pipelineBudget (a b c d e f g h : ℕ) : ℕ :=
  productBudget a b c d e f g h + readerBudget a b c d e f g h + 2

def globalBudget (a b c d e f g h : ℕ) : ℕ :=
  523576960 *
    (1 + (PaidFractionAdditionProducts.input a b c d e f g h).length) ^ 3 + 4

theorem pipelineBudget_le_global (a b c d e f g h : ℕ) :
    pipelineBudget a b c d e f g h ≤ globalBudget a b c d e f g h := by
  have houtput :
      (PaidFractionAdditionFieldsProgram.productInput a b c d e f g h).length ≤
        8 * (PaidFractionAdditionProducts.input a b c d e f g h).length + 6 := by
    rw [← PaidFractionAdditionFieldsProgram.product_output_eq_input]
    exact PaidFractionAdditionProducts.output_length a b c d e f g h
  have hlen :
      1 + (PaidFractionAdditionFieldsProgram.productInput a b c d e f g h).length ≤
        8 * (1 + (PaidFractionAdditionProducts.input a b c d e f g h).length) := by
    omega
  have hreader :
      readerBudget a b c d e f g h ≤
        513576960 *
            (1 + (PaidFractionAdditionProducts.input a b c d e f g h).length) ^ 3 + 2 := by
    calc
      readerBudget a b c d e f g h ≤
          1003080 *
              (8 * (1 + (PaidFractionAdditionProducts.input a b c d e f g h).length)) ^ 3 + 2 := by
        exact Nat.add_le_add_right
          (Nat.mul_le_mul_left 1003080 (Nat.pow_le_pow_left hlen 3)) 2
      _ = 513576960 *
            (1 + (PaidFractionAdditionProducts.input a b c d e f g h).length) ^ 3 + 2 := by
        simp [readerBudget]
        ring
  unfold pipelineBudget globalBudget productBudget
  omega

def getProduct (v : Local) := v.1
def putProduct (v : Local) (x : PaidFractionAdditionProducts.Local) : Local := (x, v.2)
def getReader (v : Local) := v.2
def putReader (v : Local) (x : PaidFractionAdditionTapeReader.Local) : Local := (v.1, x)

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .product l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt productCode Label.product .afterProduct
      getProduct putProduct (PaidFractionAdditionProducts.program l)
  | .afterProduct => .goto (fun _ => .reader (.start 0))
  | .reader l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt readerCode Label.reader .done
      getReader putReader (PaidFractionAdditionTapeReader.program l)
  | .done => .load (fun _ => default) .halt

private theorem productCode_inj : Function.Injective productCode := by
  intro x y h
  cases x with
  | arg i =>
    cases y with
    | arg j => cases h; rfl
    | work k | output => cases h
  | work k =>
    cases y with
    | arg j | output => cases h
    | work l => cases h; rfl
  | output =>
    cases y with
    | output => rfl
    | arg i | work k => cases h

private theorem readerCode_inj : Function.Injective readerCode := by
  intro x y h
  cases x with
  | raw =>
    cases y with
    | raw => rfl
    | reader | markers | payload | encoded | temp | arg _ | consumer _ => cases h
  | reader =>
    cases y with
    | raw => cases h
    | reader => rfl
    | markers | payload | encoded | temp | arg _ | consumer _ => cases h
  | markers =>
    cases y with
    | markers => rfl
    | raw | reader | payload | encoded | temp | arg _ | consumer _ => cases h
  | payload =>
    cases y with
    | payload => rfl
    | raw | reader | markers | encoded | temp | arg _ | consumer _ => cases h
  | encoded =>
    cases y with
    | encoded => rfl
    | raw | reader | markers | payload | temp | arg _ | consumer _ => cases h
  | temp =>
    cases y with
    | temp => rfl
    | raw | reader | markers | payload | encoded | arg _ | consumer _ => cases h
  | arg i =>
    cases y with
    | arg j => cases h; rfl
    | raw | reader | markers | payload | encoded | temp | consumer _ => cases h
  | consumer k =>
    cases y with
    | consumer l => cases h; rfl
    | raw | reader | markers | payload | encoded | temp | arg _ => cases h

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
    (budget : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l, get v, s⟩ ⟨none, last, t⟩ budget)
    (hS : ∀ k, S (code k) = s k) (hT : ∀ k, T (code k) = t k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), v, S⟩
      ⟨some ret, put v last, T⟩ budget := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hn, hnc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k b => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k b)
    hg hp M program hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hs, hi, hf] using hn
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi]
      using hnc.trans_le hc

private theorem after_product_step (S : Slot → Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .afterProduct, v, S⟩
      ⟨some (.reader (.start 0)), v, S⟩ 1 := ⟨1, rfl, le_rfl⟩

private theorem done_step (S : Slot → Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, v, S⟩
      ⟨none, default, S⟩ 1 := ⟨1, rfl, le_rfl⟩

theorem source_exec (a b c d e f g h : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      (TM2.init
        (.product (PaidFractionAdditionProducts.Slot.work
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw)))
        (PaidFractionAdditionProducts.input a b c d e f g h).reverse)
      ⟨none, default,
        state []
          (PaidFractionAdditionProducts.state
            (PaidFractionAdditionProducts.operands [] [] [] [] [] [] [] [])
            [] [] [] (PaidFractionAdditionProducts.output a b c d e f g h).reverse)
          (PaidFractionAdditionTapeReader.state [] [] [] []
            (PaidFractionAdditionTapeReader.operands [] [] [] []
              (c * g + d * h).bits (c * h + d * g).bits)
            (PaidFractionAdditionTapeReader.fieldsOutput
              (leftFirst a b c d e f g h)
              (leftSecond a b c d e f g h)
              (rightFirst a b c d e f g h)
              (rightSecond a b c d e f g h)
              (c * g + d * h) (c * h + d * g)))⟩
      (pipelineBudget a b c d e f g h) := by
  let pInput := PaidFractionAdditionProducts.input a b c d e f g h
  let pOutput := PaidFractionAdditionProducts.output a b c d e f g h
  let pS := PaidFractionAdditionProducts.state
    (PaidFractionAdditionProducts.operands [] [] [] [] [] [] [] [])
    pInput.reverse [] [] []
  let pT := PaidFractionAdditionProducts.state
    (PaidFractionAdditionProducts.operands [] [] [] [] [] [] [] [])
    [] [] [] pOutput.reverse
  let r0 : PaidFractionAdditionTapeReader.Slot → Bits := fun _ => []
  let rT := PaidFractionAdditionTapeReader.state [] [] [] []
    (PaidFractionAdditionTapeReader.operands [] [] [] []
      (c * g + d * h).bits (c * h + d * g).bits)
    (PaidFractionAdditionTapeReader.fieldsOutput
      (leftFirst a b c d e f g h)
      (leftSecond a b c d e f g h)
      (rightFirst a b c d e f g h)
      (rightSecond a b c d e f g h)
      (c * g + d * h) (c * h + d * g))
  let rS := PaidFractionAdditionTapeReader.state pOutput.reverse [] [] []
    (fun _ => []) (fun _ => [])
  let S1 := state [] pS r0
  let T1 := state pOutput.reverse pT r0
  let S2 := state pOutput.reverse pT r0
  let T2 := state [] pT rT
  have pe := PaidFractionAdditionProducts.source_exec a b c d e f g h
  have phi : (TM2.init
      (PaidFractionAdditionProducts.Slot.work
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw))
      pInput.reverse : PaidFractionAdditionProducts.Config) =
      ⟨some (.start 0), default, pS⟩ := by
    change (⟨some (.start 0), default,
      Function.update (fun _ => [])
        (PaidFractionAdditionProducts.Slot.work
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw))
        pInput.reverse⟩ : PaidFractionAdditionProducts.Config) = _
    congr 1
    funext j
    cases j with
    | arg i => fin_cases i <;> rfl
    | output => simp [pS, PaidFractionAdditionProducts.state]
    | work k =>
      cases k with
      | arg i => fin_cases i <;> rfl
      | output => simp [pS, PaidFractionAdditionProducts.state]
      | work k => cases k <;> rfl
  rw [phi] at pe
  have ep := lift productCode productCode_inj Label.product .afterProduct
    getProduct putProduct (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidFractionAdditionProducts.program (fun _ => rfl) default S1 T1 pS pT
      (.start 0) default
      (10000000 * (1 + pInput.length) ^ 3) pe
    (by
      intro k
      cases k with
      | arg i => simp [S1, state, productCode]
      | output => rfl
      | work k => simp [S1, state, productCode])
    (by
      intro k
      cases k with
      | arg i => simp [T1, state, productCode]
      | output => rfl
      | work k => simp [T1, state, productCode])
    (by
      intro j hj
      cases j with
      | tape => exact (hj .output rfl).elim
      | product k =>
        cases k with
        | arg i => exact (hj (.arg i) rfl).elim
        | work k => exact (hj (.work k) rfl).elim
        | output => rfl
      | reader k => cases k <;> rfl)
  have ep' := ep.trans (after_product_step T1 (putProduct default default))
  let rInput := PaidFractionAdditionFieldsProgram.productInput a b c d e f g h
  have re :=
    PaidFractionAdditionTapeReader.product_source_exec a b c d e f g h
  have rphi :
      (TM2.init PaidFractionAdditionTapeReader.Slot.raw rInput.reverse :
        PaidFractionAdditionTapeReader.Config) =
        ⟨some (.start 0), default,
          PaidFractionAdditionTapeReader.state rInput.reverse [] [] []
            (fun _ => []) (fun _ => [])⟩ := by
    change (⟨some (.start 0), default,
      Function.update (fun _ => []) PaidFractionAdditionTapeReader.Slot.raw
        rInput.reverse⟩ : PaidFractionAdditionTapeReader.Config) = _
    congr 1
    funext j
    cases j with
    | raw => rfl
      | reader | markers | payload | encoded | temp | arg _ => rfl
      | consumer k => cases k <;> rfl
  rw [rphi] at re
  have hout : pOutput = rInput :=
    PaidFractionAdditionFieldsProgram.product_output_eq_input a b c d e f g h
  rw [← hout] at re
  have er := lift readerCode readerCode_inj Label.reader .done
    getReader putReader (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidFractionAdditionTapeReader.program (fun _ => rfl)
    (putProduct default default) S2 T2 rS rT (.start 0) default
      (readerBudget a b c d e f g h) re
    (by
      intro k
      cases k with
      | raw => rfl
      | reader | markers | payload | encoded | temp | arg _ =>
        simp [S2, state, readerCode, rS, r0,
          PaidFractionAdditionTapeReader.state]
      | consumer k => cases k <;> rfl)
    (by
      intro k
      cases k with
      | raw => rfl
      | reader | markers | payload | encoded | temp | arg _ =>
        simp [T2, state, readerCode, rT,
          PaidFractionAdditionTapeReader.state]
      | consumer k => cases k <;> rfl)
    (by
      intro j hj
      cases j with
      | tape => exact (hj .raw rfl).elim
      | product k => cases k <;> rfl
      | reader k =>
        cases k with
        | raw => rfl
        | reader => exact (hj .reader rfl).elim
        | markers => exact (hj .markers rfl).elim
        | payload => exact (hj .payload rfl).elim
        | encoded => exact (hj .encoded rfl).elim
        | temp => exact (hj .temp rfl).elim
        | arg i => exact (hj (.arg i) rfl).elim
        | consumer k => exact (hj (.consumer k) rfl).elim)
  have er' := er.trans (done_step T2 (putReader (putProduct default default) default))
  have hall := ep'.trans er'
  have hi : (TM2.init
      (.product (PaidFractionAdditionProducts.Slot.work
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw)))
      pInput.reverse : Config) =
      ⟨some (.product (.start 0)), default,
        state [] pS r0⟩ := by
    change (⟨some (.product (.start 0)), default,
      Function.update (fun _ => [])
        (.product (PaidFractionAdditionProducts.Slot.work
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw)))
        pInput.reverse⟩ : Config) = _
    congr 1
    funext j
    cases j with
    | tape => rfl
    | product k =>
      cases k with
      | arg i => fin_cases i <;> rfl
      | output => simp [pS, state, PaidFractionAdditionProducts.state]
      | work k =>
        cases k with
        | arg i => fin_cases i <;> rfl
        | output => rfl
        | work k => cases k <;> simp [pS, state,
            PaidFractionAdditionProducts.state,
            PaidFractionAdditionProducts.operands, Function.update]
    | reader k => cases k <;> rfl
  rw [hi]
  have hbudget :
      productBudget a b c d e f g h + 1 +
          (readerBudget a b c d e f g h + 1) =
        pipelineBudget a b c d e f g h := by
    simp [pipelineBudget]
    omega
  rw [← hbudget]
  simpa [pOutput, pInput, rInput, S1, T1, S2, T2, pS, pT, r0, rT, state,
    productBudget, readerBudget, pipelineBudget] using hall

theorem source_exec_global (a b c d e f g h : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      (TM2.init
        (.product (PaidFractionAdditionProducts.Slot.work
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw)))
        (PaidFractionAdditionProducts.input a b c d e f g h).reverse)
      ⟨none, default,
        finalState a b c d e f g h⟩
      (globalBudget a b c d e f g h) := by
  exact (source_exec a b c d e f g h).mono
    (pipelineBudget_le_global a b c d e f g h)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionPipeline
