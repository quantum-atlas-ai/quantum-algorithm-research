import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionSignPipeline
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidPairMultiplication
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidSumProducts
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! A paid comparison updates the active incumbent bank in the same finite program.

The two index tapes are preserved. The inactive bank contains the challenger;
the sign bit of challenger minus incumbent determines whether to flip the active
bank. Preparing scores, refreshing the inactive bank and the scan loop are separate
obligations. No index, score or unbounded counter is stored in finite control.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellIncumbentStep

abbrev Slot := PaidFractionAdditionSignPipeline.Slot ⊕ Bool
inductive Label where
  | compare (l : PaidFractionAdditionSignPipeline.Label)
  | choose
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.compare default⟩

abbrev Local := PaidFractionAdditionSignPipeline.Local × Bool × Symbol
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local

def getCompare (v : Local) := v.1
def putCompare (v : Local) (w : PaidFractionAdditionSignPipeline.Local) : Local :=
  (w, v.2)
def flagKey : Slot := .inl (.sign .output)
def putFlag (v : Local) (bit : Symbol) : Local := (v.1, v.2.1, bit)
def chooseBank (active improve : Bool) : Bool := if improve then !active else active

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .compare l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Sum.inl Label.compare .choose
      getCompare putCompare (PaidFractionAdditionSignPipeline.program l)
  | .choose => .pop flagKey putFlag
      (.load (fun v => (default, chooseBank v.2.1 (v.2.2.getD false), none)) .halt)

def childInput (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : PaidFractionAdditionSignPipeline.Config :=
  TM2.init
    (.full (.pipe (.product (PaidFractionAdditionProducts.Slot.work
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw)))))
    (PaidFractionAdditionFullPipeline.inputOfFractions x (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg y))

def initial (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (active : Bool) (banks : Bool → Bits) : Config :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg Label.compare .choose putCompare (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.leftFrame banks)
    (default, active, none) (childInput x y)

def comparedState (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (banks : Bool → Bits) : Slot → Bits :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.leftFrame banks
    (PaidFractionAdditionSignPipeline.signOutputState x (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg y))

def finalState (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (banks : Bool → Bits) : Slot → Bits :=
  Function.update (comparedState x y banks) flagKey []

def improves (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Bool :=
  RedundantOrder.negativeData
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub x y).num.1 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub x y).num.2
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub x y).den.1 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub x y).den.2

theorem compared_flag (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (banks : Bool → Bits) :
    comparedState x y banks flagKey = [improves x y] := rfl

theorem choose_exec (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (active : Bool) (banks : Bool → Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .choose, (default, active, none), comparedState x y banks⟩
      ⟨none, (default, chooseBank active (improves x y), none), finalState x y banks⟩ 4 := by
  refine ⟨1, ?_, ?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun, TM2.step, TM2.stepAux, program, putFlag,
      compared_flag, finalState]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, TM2.step, TM2.stepAux,
      program, putFlag, compared_flag]

theorem source_exec (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (active : Bool) (banks : Bool → Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial x y active banks)
      ⟨none, (default, chooseBank active (improves x y), none), finalState x y banks⟩
      (PaidFractionAdditionSignPipeline.combinedBudget x (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg y) + 4) := by
  obtain ⟨ticks, hr, hc⟩ := PaidFractionAdditionSignPipeline.source_exec_fractions
    x (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg y)
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution Sum.inl Label.compare .choose
    getCompare putCompare
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.leftFrame banks) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.leftFrame_at banks) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.leftFrame_update banks)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    PaidFractionAdditionSignPipeline.program program (fun _ => rfl)
    (default, active, none) ticks _ _ hr
  have e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial x y active banks)
      ⟨some .choose, (default, active, none), comparedState x y banks⟩
      (PaidFractionAdditionSignPipeline.combinedBudget x (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg y)) := by
    refine ⟨ticks, ?_, hC.trans_le hc⟩
    simpa only [initial, childInput, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, comparedState,
      Option.map_none, Option.getD_none, putCompare] using hR
  exact e.trans (choose_exec x y active banks)

theorem final_bank (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (banks : Bool → Bits) (bank : Bool) :
    finalState x y banks (.inr bank) = banks bank := by
  simp [finalState, flagKey, comparedState, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.leftFrame]

theorem improves_spec (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    improves x y = decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x < Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y) := by
  change RedundantOrder.negative (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub x y) = _
  exact RedundantOrder.lt_spec x y

theorem selected_bank {α : Type} (score : α → Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
    (encode : α → Bits) (incumbent candidate : α) (active : Bool)
    (banks : Bool → Bits) (hi : banks active = encode incumbent)
    (hc : banks (!active) = encode candidate) :
    finalState (score candidate) (score incumbent) banks
        (.inr (chooseBank active (improves (score candidate) (score incumbent)))) =
      encode (RedundantOrder.scanStep score incumbent candidate) := by
  rw [final_bank]
  change banks (chooseBank active (RedundantOrder.lt (score candidate) (score incumbent))) = _
  cases h : RedundantOrder.lt (score candidate) (score incumbent) <;>
    simp [chooseBank, RedundantOrder.scanStep, h, hi, hc]

theorem source_exec_selects {α : Type} (score : α → Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
    (encode : α → Bits) (incumbent candidate : α) (active : Bool)
    (banks : Bool → Bits) (hi : banks active = encode incumbent)
    (hc : banks (!active) = encode candidate) :
    ∃ last : Config,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
        (initial (score candidate) (score incumbent) active banks) last
        (PaidFractionAdditionSignPipeline.combinedBudget
          (score candidate) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (score incumbent)) + 4) ∧
      last.l = none ∧
      last.stk (.inr last.var.2.1) =
        encode (RedundantOrder.scanStep score incumbent candidate) ∧
      last.stk flagKey = [] ∧
      (∀ bank, last.stk (.inr bank) = banks bank) := by
  refine ⟨⟨none,
      (default, chooseBank active (improves (score candidate) (score incumbent)), none),
      finalState (score candidate) (score incumbent) banks⟩,
    source_exec _ _ active banks, rfl, selected_bank score encode incumbent candidate active banks hi hc,
    ?_, final_bank (score candidate) (score incumbent) banks⟩
  simp [finalState]

theorem tie_keeps_bank (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (active : Bool)
    (h : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x = Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y) :
    chooseBank active (improves x y) = active := by
  rw [improves_spec, h]
  simp [chooseBank]

def comparisonBudget (b k : ℕ) : ℕ :=
  (524000000 * (8 * RedundantPellSelection.scoreBudget b k +
      8 * RedundantPellSelection.scoreBudget b k + 25) ^ 3 + 10) +
    1000 * (8 * (2 * RedundantPellSelection.scoreBudget b k + 2) + 13) ^ 2 + 6

theorem candidate_source_exec {b : ℕ} (k : ℕ) (A : RedundantPellSelection.Qubit)
    (hA : RedundantPellSelection.MatrixBound b A)
    (incumbent candidate : PellRationalSelection.Index k)
    (active : Bool) (banks : Bool → Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      (initial (RedundantPellSelection.scores k A candidate)
        (RedundantPellSelection.scores k A incumbent) active banks)
      ⟨none,
        (default, chooseBank active
          (improves (RedundantPellSelection.scores k A candidate)
            (RedundantPellSelection.scores k A incumbent)), none),
        finalState (RedundantPellSelection.scores k A candidate)
          (RedundantPellSelection.scores k A incumbent) banks⟩
      (comparisonBudget b k) := by
  apply (source_exec _ _ active banks).mono
  have h := PaidFractionAdditionSignPipeline.scoreDifference_combinedBudget_bound
    k A hA candidate incumbent
  dsimp [comparisonBudget]
  omega

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellIncumbentStep
