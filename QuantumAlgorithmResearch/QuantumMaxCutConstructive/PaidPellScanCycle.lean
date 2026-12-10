import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellIncumbentStep
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidIncumbentBankRefresh
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! One finite comparison-and-refresh cycle.

The refresh call uses the comparison's actual final active bit. Its two bank
slots alias the comparison's physical bank slots; the next tape is supplied on
a separate stack. This does not yet produce scores or enumerate the next index.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScanCycle

abbrev Slot := PaidPellIncumbentStep.Slot ⊕ Fin 2
inductive Label where
  | step (l : PaidPellIncumbentStep.Label)
  | afterStep
  | refresh (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.Label)
  | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.step default⟩
abbrev Local := PaidPellIncumbentStep.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.Local
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local

def getStep (v : Local) := v.1
def putStep (v : Local) (w : PaidPellIncumbentStep.Local) : Local := (w, v.2)
def getRefresh (v : Local) := v.2
def putRefresh (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.Local) : Local := (v.1, w)
def refreshCode : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.Slot → Slot
  | .bank b => .inl (.inr b)
  | .incoming => .inr 0
  | .temp => .inr 1
def extras (incoming temp : Bits) : Fin 2 → Bits
  | 0 => incoming
  | _ => temp

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .step l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Sum.inl Label.step .afterStep
      getStep putStep (PaidPellIncumbentStep.program l)
  | .afterStep => .load (fun v => (v.1, (v.1.2.1, none)))
      (.goto (fun _ => .refresh .start))
  | .refresh l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt refreshCode Label.refresh .done
      getRefresh putRefresh (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.program l)
  | .done => .load (fun v => ((default, v.2.1, none), v.2)) .halt

def activeAfter (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (active : Bool) : Bool :=
  PaidPellIncumbentStep.chooseBank active (PaidPellIncumbentStep.improves x y)
def initial (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (active : Bool)
    (banks : Bool → Bits) (incoming : Bits) : Config :=
  let child := PaidPellIncumbentStep.initial x y active banks
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg Label.step .afterStep putStep (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.leftFrame (extras incoming []))
    (child.var, default) child
def afterStepState (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (banks : Bool → Bits)
    (incoming : Bits) : Slot → Bits :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.leftFrame (extras incoming []) (PaidPellIncumbentStep.finalState x y banks)
def finalState (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (active : Bool)
    (banks : Bool → Bits) (incoming : Bits) : Slot → Bits :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.leftFrame (extras [] [])
    (PaidPellIncumbentStep.finalState x y
      (Function.update banks (!(activeAfter x y active)) incoming))
def finalLocal (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (active : Bool) : Local :=
  ((default, activeAfter x y active, none), (activeAfter x y active, none))
def budget (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (active : Bool)
    (banks : Bool → Bits) (incoming : Bits) : ℕ :=
  PaidFractionAdditionSignPipeline.combinedBudget x (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg y) + 4 + 1 +
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.budget (banks (!(activeAfter x y active))) incoming + 1

private theorem refreshCode_inj : Function.Injective refreshCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [refreshCode]

private theorem frame_eq (S T : Slot → Bits) (data : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.Slot → Bits)
    (hi : ∀ k, T (refreshCode k) = data k)
    (ho : ∀ j, (∀ k, refreshCode k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame refreshCode S data = T := by
  classical
  funext j
  by_cases h : ∃ k, refreshCode k = j
  · obtain ⟨k, rfl⟩ := h
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at refreshCode S data refreshCode_inj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside refreshCode S data j (by simpa using h)]
    exact (ho j (by simpa using h)).symm

theorem source_exec (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (active : Bool)
    (banks : Bool → Bits) (incoming : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial x y active banks incoming)
      ⟨none, finalLocal x y active, finalState x y active banks incoming⟩
      (budget x y active banks incoming) := by
  let a := activeAfter x y active
  let vStep : PaidPellIncumbentStep.Local := (default, a, none)
  let S := afterStepState x y banks incoming
  let T := finalState x y active banks incoming
  let v0 : Local := ((PaidPellIncumbentStep.initial x y active banks).var, default)
  obtain ⟨n, hr, hc⟩ := PaidPellIncumbentStep.source_exec x y active banks
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution Sum.inl Label.step .afterStep getStep putStep
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.leftFrame (extras incoming []))
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.leftFrame_at (extras incoming []))
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.leftFrame_update (extras incoming []))
    (fun _ _ => rfl) (fun _ _ _ => rfl) PaidPellIncumbentStep.program program
    (fun _ => rfl) v0 n _ _ hr
  have eStep : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial x y active banks incoming)
      ⟨some .afterStep, (vStep, default), S⟩
      (PaidFractionAdditionSignPipeline.combinedBudget x (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg y) + 4) := by
    refine ⟨n, ?_, hC.trans_le hc⟩
    simpa only [initial, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_none, Option.getD_none,
      putStep, S, vStep, a, activeAfter, afterStepState] using hR
  have prepare : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .afterStep, (vStep, default), S⟩
      ⟨some (.refresh .start), (vStep, (a, none)), S⟩ 1 := ⟨1, rfl, le_rfl⟩
  let childS := Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.state banks incoming []
  let childT := Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.state (Function.update banks (!a) incoming) [] []
  have hS : ∀ k, S (refreshCode k) = childS k := by
    intro k
    cases k with
    | bank b => exact PaidPellIncumbentStep.final_bank x y banks b
    | incoming => rfl
    | temp => rfl
  have hT : ∀ k, T (refreshCode k) = childT k := by
    intro k
    cases k with
    | bank b =>
        change PaidPellIncumbentStep.finalState x y
            (Function.update banks (!a) incoming) (.inr b) =
          (Function.update banks (!a) incoming) b
        exact PaidPellIncumbentStep.final_bank x y (Function.update banks (!a) incoming) b
    | incoming => rfl
    | temp => rfl
  have hout : ∀ j, (∀ k, refreshCode k ≠ j) → T j = S j := by
    intro j hj
    cases j with
    | inl j =>
        cases j with
        | inl _ => rfl
        | inr b => exact (hj (.bank b) rfl).elim
    | inr j =>
        fin_cases j
        · exact (hj .incoming rfl).elim
        · exact (hj .temp rfl).elim
  obtain ⟨m, er, ec⟩ := Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.source_exec a banks incoming
  obtain ⟨rR, rC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution refreshCode Label.refresh .done getRefresh putRefresh
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame refreshCode S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at refreshCode S data refreshCode_inj k)
    (fun data k bit => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update refreshCode S data refreshCode_inj k bit)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.program program
    (fun _ => rfl) (vStep, (a, none)) m _ _ er
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same refreshCode S childS refreshCode_inj hS
  have hf := frame_eq S T childT hT hout
  dsimp only [childS] at hi
  dsimp only [childT] at hf
  have eRefresh : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.refresh .start), (vStep, (a, none)), S⟩
      ⟨some .done, (vStep, (a, none)), T⟩
      (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.budget (banks (!a)) incoming) := by
    refine ⟨m, ?_, ?_⟩
    · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some,
        Option.map_none, Option.getD_none, putRefresh, hi, hf] using rR
    · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some,
        putRefresh, hi] using rC.trans_le ec
  have done : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, (vStep, (a, none)), T⟩
      ⟨none, finalLocal x y active, T⟩ 1 := ⟨1, rfl, le_rfl⟩
  exact ((eStep.trans prepare).trans eRefresh).trans done

theorem selected_bank {α : Type} (score : α → Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
    (encode : α → Bits) (incumbent candidate : α) (active : Bool)
    (banks : Bool → Bits) (incoming : Bits)
    (hi : banks active = encode incumbent) (hc : banks (!active) = encode candidate) :
    finalState (score candidate) (score incumbent) active banks incoming
        (.inl (.inr (activeAfter (score candidate) (score incumbent) active))) =
      encode (RedundantOrder.scanStep score incumbent candidate) := by
  change PaidPellIncumbentStep.finalState (score candidate) (score incumbent)
      (Function.update banks (!(activeAfter (score candidate) (score incumbent) active)) incoming)
      (.inr (activeAfter (score candidate) (score incumbent) active)) = _
  rw [PaidPellIncumbentStep.final_bank]
  have hkeep := Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.active_preserved
    (activeAfter (score candidate) (score incumbent) active) banks incoming
  change (Function.update banks (!(activeAfter (score candidate) (score incumbent) active)) incoming)
      (activeAfter (score candidate) (score incumbent) active) = _ at hkeep
  rw [hkeep]
  rw [← PaidPellIncumbentStep.final_bank (score candidate) (score incumbent) banks]
  exact PaidPellIncumbentStep.selected_bank score encode incumbent candidate active banks hi hc

theorem next_candidate (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (active : Bool)
    (banks : Bool → Bits) (incoming : Bits) :
    finalState x y active banks incoming (.inl (.inr (!(activeAfter x y active)))) = incoming := by
  change PaidPellIncumbentStep.finalState x y
      (Function.update banks (!(activeAfter x y active)) incoming)
      (.inr (!(activeAfter x y active))) = incoming
  rw [PaidPellIncumbentStep.final_bank, Function.update_self]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScanCycle
