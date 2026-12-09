import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionSquare
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionMultiplicationAdditionHandoff
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidPairMultiplication
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidSumProducts
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! A single paid program squares two materialized differences and adds them.

The two square workspaces are disjoint. Their output stacks are the handoff's
physical inputs, and its output is the addition pipeline's physical raw input.
Producing the two coordinate differences remains a separate obligation.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidEntryFromDifferences

inductive Slot where
  | square (bank : Bool) (k : PaidFractionSquare.Slot)
  | addition (k : PaidFractionAdditionFullPipeline.Slot)
  | temp (bank : Bool)
  deriving DecidableEq, Fintype
inductive Label where
  | square (bank : Bool) (l : PaidFractionSquare.Label)
  | handoff (l : PaidFractionMultiplicationAdditionHandoff.Label)
  | addition (l : PaidFractionAdditionFullPipeline.Label)
  | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.square false default⟩
abbrev Local := (Bool → PaidFractionSquare.Local) ×
  PaidFractionMultiplicationAdditionHandoff.Local × PaidFractionAdditionFullPipeline.Local
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local

abbrev rawKey : PaidFractionAdditionFullPipeline.Slot :=
  .pipe (.product (PaidFractionAdditionProducts.Slot.work
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw)))
abbrev squareOutput : PaidFractionSquare.Slot := .inl .output
def squareCode (bank : Bool) : PaidFractionSquare.Slot → Slot := .square bank
def handoffCode : PaidFractionMultiplicationAdditionHandoff.Slot → Slot
  | .first => .square false squareOutput
  | .second => .square true squareOutput
  | .tempFirst => .temp false
  | .tempSecond => .temp true
  | .input => .addition rawKey
def afterSquare (bank : Bool) : Label :=
  if bank then .handoff default else .square true default
def getSquare (bank : Bool) (v : Local) := v.1 bank
def putSquare (bank : Bool) (v : Local) (w : PaidFractionSquare.Local) : Local :=
  (Function.update v.1 bank w, v.2)
def getHandoff (v : Local) := v.2.1
def putHandoff (v : Local) (w : PaidFractionMultiplicationAdditionHandoff.Local) : Local :=
  (v.1, w, v.2.2)
def getAddition (v : Local) := v.2.2
def putAddition (v : Local) (w : PaidFractionAdditionFullPipeline.Local) : Local :=
  (v.1, v.2.1, w)

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .square bank l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (squareCode bank) (Label.square bank)
      (afterSquare bank) (getSquare bank) (putSquare bank) (PaidFractionSquare.program l)
  | .handoff l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt handoffCode Label.handoff (.addition default)
      getHandoff putHandoff (PaidFractionMultiplicationAdditionHandoff.program l)
  | .addition l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.addition Label.addition .done
      getAddition putAddition (PaidFractionAdditionFullPipeline.program l)
  | .done => .load (fun _ => default) .halt

def state (squares : Bool → PaidFractionSquare.Slot → Bits)
    (addition : PaidFractionAdditionFullPipeline.Slot → Bits) (temp : Bool → Bits) : Slot → Bits
  | .square bank k => squares bank k
  | .addition k => addition k
  | .temp bank => temp bank
def inputs (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (bank : Bool) : PaidFractionSquare.Slot → Bits :=
  (PaidFractionSquare.initial (if bank then y else x)).stk
def squaresFinal (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (bank : Bool) : PaidFractionSquare.Slot → Bits :=
  PaidFractionSquare.finalState (if bank then y else x)
def squaresCleared (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (bank : Bool) : PaidFractionSquare.Slot → Bits :=
  Function.update (squaresFinal x y bank) squareOutput []
def initial (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Config :=
  ⟨some default, default, state (inputs x y) (fun _ => []) (fun _ => [])⟩
def finalState (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot → Bits :=
  state (squaresCleared x y)
    (PaidFractionAdditionFullPipeline.outputOfFractions
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul y y)) (fun _ => [])
def budget (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : ℕ :=
  PaidFractionSquare.budget x + PaidFractionSquare.budget y +
    PaidFractionMultiplicationAdditionHandoff.handoffBudget
      (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x)).reverse
      (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul y y)).reverse +
    PaidFractionAdditionFullPipeline.budgetOfFractions
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul y y) + 1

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
    (hg : ∀ v w, get (put v w) = w) (hp : ∀ v w z, put (put v w) z = put v z)
    (hs : ∀ v, put v (get v) = v)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (v : Local) (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ)
    (allowance : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l, get v, s⟩ ⟨none, last, t⟩ allowance)
    (hS : ∀ k, S (code k) = s k) (hT : ∀ k, T (code k) = t k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), v, S⟩
      ⟨some ret, put v last, T⟩ allowance := by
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

private theorem squareCode_inj (bank : Bool) : Function.Injective (squareCode bank) := by
  intro a b h
  exact Slot.square.inj h |>.2
private theorem handoffCode_inj : Function.Injective handoffCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [handoffCode]

private theorem putSquare_get (bank : Bool) (v : Local) :
    putSquare bank v (getSquare bank v) = v := by
  simp [putSquare, getSquare]

private theorem putSquare_default (bank : Bool) : putSquare bank default default = default := by
  change (Function.update (fun _ => (default : PaidFractionSquare.Local)) bank default,
    (default : PaidFractionMultiplicationAdditionHandoff.Local ×
      PaidFractionAdditionFullPipeline.Local)) = ((fun _ => default), default)
  congr 1
  funext k
  simp [Function.update]

theorem source_exec (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial x y)
      ⟨none, default, finalState x y⟩ (budget x y) := by
  let X := (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x)).reverse
  let Y := (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul y y)).reverse
  let p := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x
  let q := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul y y
  let S0 := state (inputs x y) (fun _ => []) (fun _ => [])
  let S1 := state (fun bank => if bank then inputs x y true else squaresFinal x y false)
    (fun _ => []) (fun _ => [])
  let S2 := state (squaresFinal x y) (fun _ => []) (fun _ => [])
  let S3 := state (squaresCleared x y)
    (Function.update (fun _ => []) rawKey (PaidFractionAdditionFullPipeline.inputOfFractions p q))
    (fun _ => [])
  let S4 := finalState x y
  have ex := lift (squareCode false) (squareCode_inj false) (Label.square false)
    (afterSquare false) (getSquare false) (putSquare false)
    (by intros; simp [getSquare, putSquare])
    (by intros; simp [putSquare]) (putSquare_get false)
    PaidFractionSquare.program (fun _ => rfl) default S0 S1
    (PaidFractionSquare.initial x).stk (PaidFractionSquare.finalState x) default default
    (PaidFractionSquare.budget x) (PaidFractionSquare.source_exec x)
    (by intro k; rfl) (by intro k; rfl)
    (by
      intro j hj
      cases j with
      | square bank k =>
          cases bank
          · exact (hj k rfl).elim
          · rfl
      | addition _ | temp _ => rfl)
  have ey := lift (squareCode true) (squareCode_inj true) (Label.square true)
    (afterSquare true) (getSquare true) (putSquare true)
    (by intros; simp [getSquare, putSquare])
    (by intros; simp [putSquare]) (putSquare_get true)
    PaidFractionSquare.program (fun _ => rfl) default S1 S2
    (PaidFractionSquare.initial y).stk (PaidFractionSquare.finalState y) default default
    (PaidFractionSquare.budget y) (PaidFractionSquare.source_exec y)
    (by intro k; rfl) (by intro k; rfl)
    (by
      intro j hj
      cases j with
      | square bank k =>
          cases bank
          · rfl
          · exact (hj k rfl).elim
      | addition _ | temp _ => rfl)
  have ex' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.square false default), default, S0⟩
      ⟨some (.square true default), default, S1⟩ (PaidFractionSquare.budget x) := by
    simpa only [afterSquare, Bool.false_eq_true, if_false, putSquare_default] using ex
  have ey' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.square true default), default, S1⟩
      ⟨some (.handoff default), default, S2⟩ (PaidFractionSquare.budget y) := by
    simpa only [afterSquare, if_true, putSquare_default] using ey
  have hout : Y ++ X = PaidFractionAdditionFullPipeline.inputOfFractions p q := by
    simp [X, Y, p, q, PaidFractionAdditionFullPipeline.inputOfFractions, List.reverse_append]
  have eh := lift handoffCode handoffCode_inj Label.handoff (.addition default)
    getHandoff putHandoff (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidFractionMultiplicationAdditionHandoff.program (fun _ => rfl) default S2 S3
    (PaidFractionMultiplicationAdditionHandoff.state X Y [] [] [])
    (PaidFractionMultiplicationAdditionHandoff.state [] [] [] [] (Y ++ X))
    default default _ (PaidFractionMultiplicationAdditionHandoff.source_exec X Y)
    (by
      intro k
      cases k <;> simp [S2, state, handoffCode, squaresFinal, squareOutput,
        PaidFractionSquare.finalState, PaidFractionSquare.state, X, Y,
        PaidFractionMultiplicationAdditionHandoff.state])
    (by
      intro k
      cases k <;> simp [S3, state, handoffCode, squaresCleared, squareOutput, hout,
        PaidFractionMultiplicationAdditionHandoff.state])
    (by
      intro j hj
      cases j with
      | square bank k =>
          have hk : k ≠ squareOutput := by
            intro h
            subst k
            cases bank
            · exact hj .first rfl
            · exact hj .second rfl
          simp [S2, S3, state, squaresCleared, Function.update_of_ne hk]
      | addition k =>
          have hk : k ≠ rawKey := by intro h; subst k; exact hj .input rfl
          simp [S2, S3, state, Function.update_of_ne hk]
      | temp bank => cases bank <;> rfl)
  have ea := lift Slot.addition (by intro a b h; cases h; rfl) Label.addition .done
    getAddition putAddition (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidFractionAdditionFullPipeline.program (fun _ => rfl) default S3 S4
    (Function.update (fun _ => []) rawKey (PaidFractionAdditionFullPipeline.inputOfFractions p q))
    (PaidFractionAdditionFullPipeline.outputOfFractions p q) default default _
    (PaidFractionAdditionFullPipeline.source_exec_budget_fractions p q)
    (by intro k; rfl) (by intro k; rfl)
    (by intro j hj; cases j with
      | square _ _ | temp _ => rfl
      | addition k => exact (hj k rfl).elim)
  have done : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, default, S4⟩
      ⟨none, default, S4⟩ 1 := ⟨1, rfl, le_rfl⟩
  have hlabel : (default : Label) = .square false default := rfl
  simpa [initial, budget, S0, S4, putHandoff, hlabel,
    putAddition, X, Y, p, q] using (((ex'.trans ey').trans eh).trans ea).trans done

theorem output (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    finalState x y (.addition (.emit .output)) =
      (RedundantGridTable.encode
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul y y))).reverse :=
  PaidFractionAdditionFullPipeline.outputOfFractions_encode_add _ _

def inputBudget (b : ℕ) : ℕ :=
  10200000 * (16 * b + 25) ^ 3 + 100 * (16 * b + 21) ^ 2 +
    524000000 * (32 * b + 41) ^ 3 + 11

theorem budget_bound {b : ℕ} {x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac}
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b x) (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b y) :
    budget x y ≤ inputBudget b := by
  have hsx := PaidFractionSquare.budget_bound hx
  have hsy := PaidFractionSquare.budget_bound hy
  have hp := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hx hx
  have hq := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hy hy
  have hpx := RedundantGridTable.encode_length hp
  have hqy := RedundantGridTable.encode_length hq
  have hh := PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths
    (L := 16 * b + 20)
    (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x)).reverse
    (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul y y)).reverse
    (by simpa only [List.length_reverse] using (hpx.trans (by omega)))
    (by simpa only [List.length_reverse] using (hqy.trans (by omega)))
  have ha := PaidFractionAdditionFullPipeline.budgetOfFractions_bound hp hq
  have he : 8 * (b + b + 1) + 8 * (b + b + 1) + 25 = 32 * b + 41 := by omega
  rw [he] at ha
  dsimp only [budget, inputBudget]
  have he' : 1 + (16 * b + 20) = 16 * b + 21 := by omega
  rw [he'] at hh
  omega

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidEntryFromDifferences
