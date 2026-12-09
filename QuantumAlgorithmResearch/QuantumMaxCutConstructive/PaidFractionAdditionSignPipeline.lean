import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionFullPipeline
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantSign
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidPairMultiplication
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidSumProducts
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! One finite shell for the paid score-difference arithmetic followed by sign.

The full arithmetic pipeline leaves its canonical output on the same physical
stack that the sign reader calls `raw`.  This shell therefore pays the
arithmetic→sign handoff in one `StackCall` frame instead of treating the two
machines as unrelated executions.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionSignPipeline
open PaidFractionAdditionFullPipeline
open PaidRedundantSign

inductive Slot where
  | full (k : PaidFractionAdditionFullPipeline.Slot)
  | sign (k : PaidRedundantSign.Slot)
  deriving DecidableEq, Fintype

inductive Label where
  | full (l : PaidFractionAdditionFullPipeline.Label)
  | afterFull
  | sign (l : PaidRedundantSign.Label)
  | done
  deriving DecidableEq, Fintype

instance : Inhabited Label := ⟨.full (.pipeline (.product (.start 0)))⟩
abbrev Local := PaidFractionAdditionFullPipeline.Local × PaidRedundantSign.Local
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local

def fullCode : PaidFractionAdditionFullPipeline.Slot → Slot
  | .emit .output => .sign .raw
  | k => .full k

def signCode : PaidRedundantSign.Slot → Slot := .sign

def getFull (v : Local) := v.1
def putFull (v : Local) (x : PaidFractionAdditionFullPipeline.Local) : Local := (x, v.2)
def getSign (v : Local) := v.2
def putSign (v : Local) (x : PaidRedundantSign.Local) : Local := (v.1, x)

def fullState (s : PaidFractionAdditionFullPipeline.Slot → Bits) : Slot → Bits
  | .full (.emit .output) => []
  | .full k => s k
  | .sign .raw => s (.emit .output)
  | .sign _ => []

def signState (s : PaidRedundantSign.Slot → Bits) : Slot → Bits
  | .full _ => []
  | .sign k => s k

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .full l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt fullCode Label.full .afterFull
      getFull putFull (PaidFractionAdditionFullPipeline.program l)
  | .afterFull => .goto (fun _ => .sign (.start 0))
  | .sign l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt signCode Label.sign .done
      getSign putSign (PaidRedundantSign.program l)
  | .done => .load (fun _ => default) .halt

private theorem fullCode_inj : Function.Injective fullCode := by
  intro x y h
  cases x with
  | pipe k =>
      cases y with
      | pipe l => cases h; rfl
      | emit f => cases f <;> cases h
  | emit f =>
      cases f with
      | leftRaw =>
          cases y with
          | pipe k => cases h
          | emit g => cases g <;> cases h <;> rfl
      | rightRaw =>
          cases y with
          | pipe k => cases h
          | emit g => cases g <;> cases h <;> rfl
      | den1 =>
          cases y with
          | pipe k => cases h
          | emit g => cases g <;> cases h <;> rfl
      | den2 =>
          cases y with
          | pipe k => cases h
          | emit g => cases g <;> cases h <;> rfl
      | temp =>
          cases y with
          | pipe k => cases h
          | emit g => cases g <;> cases h <;> rfl
      | output =>
          cases y with
          | pipe k => cases h
          | emit g => cases g <;> cases h <;> rfl

private theorem signCode_inj : Function.Injective signCode := by
  intro x y h
  cases h
  rfl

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
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S) (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k b => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k b)
    hg hp M program hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hs, hi, hf] using hn
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi]
      using hnc.trans_le hc

private theorem afterFull_step (S : Slot → Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .afterFull, v, S⟩
      ⟨some (.sign (.start 0)), v, S⟩ 1 := ⟨1, rfl, le_rfl⟩

private theorem done_step (S : Slot → Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, v, S⟩
      ⟨none, default, S⟩ 1 := ⟨1, rfl, le_rfl⟩

def inputState (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot → Bits :=
  fullState (Function.update (fun _ => [])
    (.pipe (.product (PaidFractionAdditionProducts.Slot.work
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw))))
    (inputOfFractions x y))

def outputState (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot → Bits :=
  fullState (outputOfFractions x y)

def signOutputState (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot → Bits
  | .full k => fullState (outputOfFractions x y) (.full k)
  | .sign k => PaidRedundantSign.state [] [] []
      (PaidRedundantSign.operands [] [] [] []) []
      [RedundantOrder.negativeData
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add x y).num.1
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add x y).num.2
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add x y).den.1
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add x y).den.2] k

def combinedBudget (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : ℕ :=
  budgetOfFractions x y +
    1000 * (1 + (canonicalOutputOfAdd x y).length) ^ 2 + 2

theorem source_exec_fractions (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      (TM2.init (Slot.full (PaidFractionAdditionFullPipeline.Slot.pipe (.product (PaidFractionAdditionProducts.Slot.work
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw)))))
        (inputOfFractions x y))
      ⟨none, default, signOutputState x y⟩ (combinedBudget x y) := by
  let bits := outputOfFractions x y (.emit .output)
  let p := (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add x y).num.1
  let n := (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add x y).num.2
  let r := (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add x y).den.1
  let s := (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add x y).den.2
  have heq : bits = (PaidRedundantSign.input p n r s).reverse := by
    simp [bits, p, n, r, s, outputOfFractions_output, canonicalOutputOfAdd,
      PaidRedundantSign.input, RedundantGridTable.encode]
  have pe := PaidFractionAdditionFullPipeline.source_exec_budget_fractions x y
  have phi : (TM2.init
      (.pipe (.product (PaidFractionAdditionProducts.Slot.work
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw))))
      (inputOfFractions x y) : PaidFractionAdditionFullPipeline.Config) =
      ⟨some (.pipeline (.product (.start 0))), default,
        Function.update (fun _ => [])
          (.pipe (.product (PaidFractionAdditionProducts.Slot.work
            (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw))))
          (inputOfFractions x y)⟩ := by rfl
  rw [phi] at pe
  let S := inputState x y
  let T := outputState x y
  have ep := lift fullCode fullCode_inj Label.full .afterFull
    getFull putFull (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidFractionAdditionFullPipeline.program (fun _ => rfl)
    default (inputState x y) (fullState (outputOfFractions x y))
    (Function.update (fun _ => [])
      (.pipe (.product (PaidFractionAdditionProducts.Slot.work
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw))))
      (inputOfFractions x y))
    (outputOfFractions x y)
    (.pipeline (.product (.start 0))) default (budgetOfFractions x y) pe
    (by
      intro k
      cases k with
      | pipe k => rfl
      | emit k => cases k <;> rfl)
    (by
      intro k
      cases k with
      | pipe k => rfl
      | emit k => cases k <;> rfl)
    (by
      intro j hj
      cases j with
      | full k =>
          cases k with
          | pipe k => exact (hj (.pipe k) rfl).elim
          | emit k =>
              cases k <;> rfl
      | sign k =>
          cases k with
          | raw => exact (hj (.emit .output) rfl).elim
          | reader | markers | first | second | third | fourth | temp | output => rfl)
  have ep' := ep.trans (afterFull_step T (putFull default default))
  have es := PaidRedundantSign.source_exec p n r s
  rw [← heq] at es
  have hsi : (TM2.init PaidRedundantSign.Slot.raw bits : PaidRedundantSign.Config) =
      ⟨some (.start 0), default,
        PaidRedundantSign.state bits [] []
          (PaidRedundantSign.operands [] [] [] []) [] []⟩ := by
    change (⟨some (.start 0), default,
      Function.update (fun _ => []) PaidRedundantSign.Slot.raw bits⟩ :
        PaidRedundantSign.Config) = _
    congr 1
    funext j
    cases j <;> simp [PaidRedundantSign.state, PaidRedundantSign.operands]
  rw [hsi] at es
  have hS : ∀ k, T (signCode k) =
      PaidRedundantSign.state bits [] []
        (PaidRedundantSign.operands [] [] [] []) [] [] k := by
    intro k
    cases k <;> simp [T, outputState, fullState, signCode, bits,
      PaidRedundantSign.state, PaidRedundantSign.operands]
  have hT : ∀ k, signOutputState x y (signCode k) =
      PaidRedundantSign.state [] [] []
        (PaidRedundantSign.operands [] [] [] []) []
        [RedundantOrder.negativeData p n r s] k := by
    intro k
    cases k <;> rfl
  have es' := lift signCode signCode_inj Label.sign .done
    getSign putSign (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidRedundantSign.program (fun _ => rfl)
    (putFull default default) T (signOutputState x y)
    (PaidRedundantSign.state bits [] []
      (PaidRedundantSign.operands [] [] [] []) [] [])
    (PaidRedundantSign.state [] [] []
      (PaidRedundantSign.operands [] [] [] []) []
      [RedundantOrder.negativeData p n r s])
    (.start 0) default (1000 * (1 + (PaidRedundantSign.input p n r s).length) ^ 2)
    es hS hT
    (by
      intro j hj
      cases j with
      | full k =>
          cases k with
          | pipe k => simp [T, signOutputState, signState, outputState, fullState]
          | emit k => cases k <;> simp [T, signOutputState, signState, outputState, fullState]
      | sign k => exact (hj k rfl).elim)
  have es'' := es'.trans (done_step (signOutputState x y)
    (putSign (putFull default default) default))
  have hall := ep'.trans es''
  rcases hall with ⟨ticks, hr, hc⟩
  have hi : (TM2.init (Slot.full (PaidFractionAdditionFullPipeline.Slot.pipe (.product (PaidFractionAdditionProducts.Slot.work
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw)))))
      (inputOfFractions x y) : Config) =
      ⟨some (.full (.pipeline (.product (.start 0)))), default,
        inputState x y⟩ := by
    change (⟨some (.full (.pipeline (.product (.start 0)))), default,
      Function.update (fun _ => [])
        (Slot.full (PaidFractionAdditionFullPipeline.Slot.pipe (.product
          (PaidFractionAdditionProducts.Slot.work
            (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw)))))
        (inputOfFractions x y)⟩ : Config) = _
    congr 1
    funext j
    cases j with
    | full k =>
        cases k with
        | pipe k =>
            cases k with
            | tape => rfl
            | product k =>
                cases k with
                | arg i => fin_cases i <;> rfl
                | output => simp [inputState, fullState, Function.update]
                | work k =>
                    cases k with
                    | arg i => fin_cases i <;> rfl
                    | output => rfl
                    | work k => cases k <;> simp [inputState, fullState, Function.update]
            | reader k => cases k <;> rfl
        | emit k => cases k <;> rfl
    | sign k => cases k <;> rfl
  rw [hi]
  refine ⟨ticks, ?_, ?_⟩
  · simpa [outputState, fullState, signOutputState, signState, p, n, r, s,
      Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add] using hr
  · have hlen : (PaidRedundantSign.input p n r s).length =
        (canonicalOutputOfAdd x y).length := by
      simp [canonicalOutputOfAdd, PaidRedundantSign.input, p, n, r, s,
        List.length_reverse, List.length_append]
      omega
    have hb : budgetOfFractions x y + 1 +
        (1000 * (1 + (PaidRedundantSign.input p n r s).length) ^ 2 + 1) ≤
        combinedBudget x y := by
      rw [hlen]
      simp [combinedBudget]
      omega
    exact hc.trans hb

def scoreDifferenceOutputState (k : ℕ)
    (A : RedundantPellSelection.Qubit)
    (i j : PellRationalSelection.Index k) : Slot → Bits
  | .full q => fullState
      (outputOfFractions
        (RedundantPellSelection.scores k A i)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (RedundantPellSelection.scores k A j))) (.full q)
  | .sign q => PaidRedundantSign.state [] [] []
      (PaidRedundantSign.operands [] [] [] []) []
      [decide (PellRationalSelection.scores k
        (RedundantPellSelection.valuesMatrix A)
        (PellGridTable.certifiedTable k) i <
        PellRationalSelection.scores k
          (RedundantPellSelection.valuesMatrix A)
          (PellGridTable.certifiedTable k) j)] q

theorem scoreDifference_outputState_eq (k : ℕ)
    (A : RedundantPellSelection.Qubit)
    (i j : PellRationalSelection.Index k) :
    signOutputState
        (RedundantPellSelection.scores k A i)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (RedundantPellSelection.scores k A j)) =
      scoreDifferenceOutputState k A i j := by
  funext q
  cases q with
  | full q => rfl
  | sign q =>
      cases q with
      | raw | reader | markers | first | second | third | fourth | temp => rfl
      | output =>
          simpa [signOutputState, scoreDifferenceOutputState,
            PaidRedundantSign.state, PaidRedundantSign.operands,
            RedundantPellSelection.difference, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub] using
            (PaidFractionAdditionFullPipeline.scoreDifference_sign_spec k A i j)

theorem scoreDifference_source_exec (k : ℕ)
    (A : RedundantPellSelection.Qubit)
    (i j : PellRationalSelection.Index k) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      (TM2.init (Slot.full (PaidFractionAdditionFullPipeline.Slot.pipe (.product
        (PaidFractionAdditionProducts.Slot.work
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw)))))
        (inputOfFractions
          (RedundantPellSelection.scores k A i)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (RedundantPellSelection.scores k A j))))
      ⟨none, default, scoreDifferenceOutputState k A i j⟩
      (combinedBudget
        (RedundantPellSelection.scores k A i)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (RedundantPellSelection.scores k A j))) := by
  have h := source_exec_fractions
    (RedundantPellSelection.scores k A i)
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (RedundantPellSelection.scores k A j))
  rw [scoreDifference_outputState_eq k A i j] at h
  exact h

theorem scoreDifference_combinedBudget_bound {b : ℕ} (k : ℕ)
    (A : RedundantPellSelection.Qubit)
    (hA : RedundantPellSelection.MatrixBound b A)
    (i j : PellRationalSelection.Index k) :
    combinedBudget
        (RedundantPellSelection.scores k A i)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (RedundantPellSelection.scores k A j)) ≤
      (524000000 * (8 * RedundantPellSelection.scoreBudget b k +
          8 * RedundantPellSelection.scoreBudget b k + 25) ^ 3 + 10) +
        1000 * (8 * (2 * RedundantPellSelection.scoreBudget b k + 2) + 13) ^ 2 + 2 := by
  let x := RedundantPellSelection.scores k A i
  let y := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (RedundantPellSelection.scores k A j)
  have hfull := budgetOfFractions_bound
    (RedundantPellSelection.scores_bound hA i)
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg_bound (RedundantPellSelection.scores_bound hA j))
  have hcanon : canonicalOutputOfAdd x y =
      (RedundantPellSelection.comparisonInput k A i j).reverse := by
    rw [← outputOfFractions_output x y]
    exact PaidFractionAdditionFullPipeline.scoreDifference_output_signRaw k A i j
  have hlen := congrArg List.length hcanon
  simp only [List.length_reverse] at hlen
  have hcomp := RedundantPellSelection.comparisonInput_length hA i j
  have hbound : 1 + (canonicalOutputOfAdd x y).length ≤
      8 * (2 * RedundantPellSelection.scoreBudget b k + 2) + 13 := by
    omega
  have hsign := Nat.mul_le_mul_left 1000
    (Nat.pow_le_pow_left hbound 2)
  dsimp [x, y] at hsign
  dsimp [x, y, combinedBudget]
  omega

def scanComparisonCombinedBudget (b k : ℕ) : ℕ :=
  (PellRationalSelection.indices k).length *
    ((524000000 * (8 * RedundantPellSelection.scoreBudget b k +
        8 * RedundantPellSelection.scoreBudget b k + 25) ^ 3 + 10) +
      1000 * (8 * (2 * RedundantPellSelection.scoreBudget b k + 2) + 13) ^ 2 + 2)

theorem scan_comparison_combined_budget_eq (b k : ℕ) :
    scanComparisonCombinedBudget b k =
      (2 * PellGateParameters.denominator k ^ 3) *
        ((524000000 * (8 * RedundantPellSelection.scoreBudget b k +
            8 * RedundantPellSelection.scoreBudget b k + 25) ^ 3 + 10) +
          1000 * (8 * (2 * RedundantPellSelection.scoreBudget b k + 2) + 13) ^ 2 + 2) := by
  simp only [scanComparisonCombinedBudget, PellRationalSelection.indices_length]

theorem scan_comparison_combined_budget_per_candidate {b : ℕ} (k : ℕ)
    (A : RedundantPellSelection.Qubit)
    (hA : RedundantPellSelection.MatrixBound b A)
    (i j : PellRationalSelection.Index k) :
    combinedBudget
        (RedundantPellSelection.scores k A i)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (RedundantPellSelection.scores k A j)) ≤
      (524000000 * (8 * RedundantPellSelection.scoreBudget b k +
          8 * RedundantPellSelection.scoreBudget b k + 25) ^ 3 + 10) +
        1000 * (8 * (2 * RedundantPellSelection.scoreBudget b k + 2) + 13) ^ 2 + 2 :=
  scoreDifference_combinedBudget_bound k A hA i j

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionSignPipeline
