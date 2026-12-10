import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerLoopTermination
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerReferenceRate
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerSetupResources
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerPositive
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerEventLedger
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Papers.QAOAScaling23.BudgetPrefix.Executor
open Qatlib.Papers.QAOAScaling23.BudgetPrefix
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! Independent full-type consumers of true original-input termination and
the concrete capped reference. The reference probability theorem remains
separate from the paid controller until its whole observation law is proved.
These consumers do not certify G110's uniform fuel, dataflow or legality.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace Qatlib.Tests.NativeControllerLoop
open Matrix Turing
open QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController

open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators ComplexOrder

/-- The original five-field input is consumed by the fixed program. Every
actual retained leaf, including all X=0 leaves, is terminal and has empty
classical banks. A nonempty result excludes vacuous deletion of the tree.
-/
def OriginalTerminationExpected : Prop :=
  ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n)
      (B : Matrix (Reg n) (Reg n) ℂ) (X : Operator (HybridController.Dimension n)),
    ∃ (budget : ℕ)
      (receipts : List (HybridController.Execution (Fintype.card Label) (Fintype.card Bank) n)),
      receipts≠[] ∧
      (∀ fuel : ℕ,budget ≤ fuel → HybridController.run lowered B fuel
        (HybridController.initial lowered (HybridController.inputBits A Ω T E Z n p q i₀) n X)=receipts) ∧
      ∀ e∈receipts,(e.last.stop=.success ∨ e.last.stop=.failure) ∧
        ∀ bank,e.last.classical.stk bank=[]

theorem original_termination_expected : OriginalTerminationExpected := by
  intro A Ω T E Z hA hAΩ hE hE1 hZ hZ1 n p q i₀ B X
  obtain ⟨budget,receipts,hRun,hGood⟩ := LoopTermination.original_input_stabilizes
    A Ω T E Z hA hAΩ hE hE1 hZ hZ1 n p q i₀ B X
  obtain ⟨e,he⟩ := HybridController.Space.run_has_leaf lowered B budget
    (HybridController.initial lowered (HybridController.inputBits A Ω T E Z n p q i₀) n X)
  rw [hRun budget le_rfl] at he
  refine ⟨budget,receipts,?_,hRun,hGood⟩
  intro hnil
  rw [hnil] at he
  exact List.not_mem_nil he

def PositivityExpected : Prop :=
  ∀ (pc bankCount n : ℕ) (P : HybridController.Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (ticks : ℕ)
    (c : HybridController.Configuration pc bankCount n),c.quantum.PosSemidef →
    ∀ e∈HybridController.run P B ticks c,e.last.quantum.PosSemidef

theorem positivity_expected : PositivityExpected := by
  intro pc bankCount n P B ticks c hX e he
  exact HybridController.Positive.run_positive P B ticks c hX e he

def MeasurementLedgerExpected : Prop :=
  ∀ (pc bankCount n : ℕ) (P : HybridController.Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (ticks : ℕ)
    (c : HybridController.Configuration pc bankCount n),
    ∀ e∈HybridController.run P B ticks c,
      (HybridController.measurementEvents e.events).length=e.charge.measurements

theorem measurement_ledger_expected : MeasurementLedgerExpected := by
  intro pc bankCount n P B ticks c e he
  exact HybridController.EventLedger.run_measurements P B ticks c e he

def ReferenceMassExpected : Prop :=
  ∀ (A Ω T E Z : BinaryRationalInput),0<A.value → A.value<Ω.value →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n)
      (B : Matrix (Reg n) (Reg n) ℂ),B ∈ Matrix.unitaryGroup (Reg n) ℂ →
    ∀ (cap : ℕ) (ρ : NativeInitialized.Density n),
      (∀ e∈HybridController.reference A Ω T E Z n p q i₀ B cap ρ.val,
        e.quantum.PosSemidef ∧ 0≤(Matrix.trace e.quantum).re) ∧
      ((HybridController.reference A Ω T E Z n p q i₀ B cap ρ.val).map
        (fun e => (Matrix.trace e.quantum).re)).sum=1

theorem reference_mass_expected : ReferenceMassExpected := by
  intro A Ω T E Z hA hAΩ n p q i₀ B hB cap ρ
  exact ReferenceMass.reference_density_mass A Ω T E Z hA hAΩ n p q i₀ B hB cap ρ

def ReferenceSuccessExpected : Prop :=
  ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n)
      (B : Matrix (Reg n) (Reg n) ℂ),B ∈ Matrix.unitaryGroup (Reg n) ℂ →
    regPauliString n p*regPauliString n q=-(regPauliString n q*regPauliString n p) →
    ∀ ρ : NativeInitialized.Density n,
      1-(Z.value:ℝ) ≤
        (((HybridController.reference A Ω T E Z n p q i₀ B
          (computedRawSchedule A Ω T E Z).value.retryFuel ρ.val).map
            (fun (e : HybridController.ReferenceLeaf n) =>
              if e.accepted then Matrix.trace e.quantum else 0)).sum).re

theorem reference_success_expected : ReferenceSuccessExpected := by
  intro A Ω T E Z hA hAΩ hE hE1 hZ hZ1 n p q i₀ B hB hPQ ρ
  exact ReferenceRate.original_capped_success_ge A Ω T E Z hA hAΩ hE hE1 hZ hZ1 n p q i₀ B hB hPQ ρ

def SetupCostExpected : Prop :=
  ∀ C : ℕ,∃ K : ℕ,0<K ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n),
      setupBudget C A Ω T E Z n p q i₀ ≤
        K*(1+NativeWord.budgetParameter A Ω T E Z n p q i₀
          (2^(computedRawSchedule A Ω T E Z).value.windowBits-1))^3

theorem setup_cost_expected : SetupCostExpected := by
  intro C
  exact SetupResources.setup_cost_uniform C

#print axioms original_termination_expected
#print axioms positivity_expected
#print axioms measurement_ledger_expected
#print axioms reference_mass_expected
#print axioms reference_success_expected
#print axioms setup_cost_expected
end Qatlib.Tests.NativeControllerLoop
