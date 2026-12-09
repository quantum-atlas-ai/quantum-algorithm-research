import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerWholeController
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Full independent frozen G110 consumer, including the paid parser and
all original-input controller clauses. The expected type is copied verbatim
from canonical Contracts.lean at 10cee899, not aliased to an implementation. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace Qatlib.Tests.NativeControllerG110
open Matrix
open QuantumAlgorithmResearch.LCHSCommutatorScaling
open scoped Matrix.Norms.L2Operator ENNReal ComplexOrder

def G110Expected : Prop :=
  (
    ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ) (ops : List NativeWord.Opcode),
        let input := NativeWord.encode n ops
        let output := NativeChronology.Parser.chronologicalBytes n ops
        let B := 1 + input.length
        ∃ (ticks : ℕ) (v : NativeChronology.Parser.Local),
          0 < ticks ∧ ticks ≤ C * B ^ 3 ∧ v.accepted = true ∧
          Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeChronology.Parser.program ticks (NativeChronology.Parser.initial input) = some (NativeChronology.Parser.final output v) ∧
          Turing.TM2.step NativeChronology.Parser.program (NativeChronology.Parser.final output v) = none ∧
          (∀ j < ticks, ∃ cfg : NativeChronology.Parser.Config,
            Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeChronology.Parser.program j (NativeChronology.Parser.initial input) = some cfg ∧ cfg.l ≠ none) ∧
          (∀ extra, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeChronology.Parser.program (ticks + 1 + extra) (NativeChronology.Parser.initial input) = none) ∧
          Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock NativeChronology.Parser.program ticks (NativeChronology.Parser.initial input) ≤ C * B ^ 3 ∧
          Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock NativeChronology.Parser.program ticks (NativeChronology.Parser.initial input) ≤ C * B ∧
          Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight NativeChronology.Parser.program ticks (NativeChronology.Parser.initial input) ≤ C * B ∧
          output.length = input.length ∧
          NativeWord.decode output = some (n, ops.reverse) ∧
          NativeChronology.Parser.dispatchedRecords n output = ops.reverse
  ) ∧
  (let P := NativeController.lowered
   ∃ C : ℕ,0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
       0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
       0<Z.value → Z.value<1 →
       ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n)
         (B : Matrix (Reg n) (Reg n) ℂ),
       B ∈ Matrix.unitaryGroup (Reg n) ℂ →
       regPauliString n p*regPauliString n q=-(regPauliString n q*regPauliString n p) →
       let schedule := (computedRawSchedule A Ω T E Z).value
       let w := schedule.windowBits
       let cap := schedule.retryFuel
       let M := 2^w
       let H := NativeWord.budgetParameter A Ω T E Z n p q i₀ (M-1)+1
       let fuel := C*(cap+1)*H^16
       (∀ X : Operator (HybridController.Dimension n),
         let xs := HybridController.run P B fuel (HybridController.initial P (HybridController.inputBits A Ω T E Z n p q i₀) n X)
         let ys := HybridController.reference A Ω T E Z n p q i₀ B cap X
         (∀ o,HybridController.outputOperator xs o=HybridController.referenceOutput ys o) ∧
         (∀ e ∈ xs,e.last.stop=.success ∨ e.last.stop=.failure) ∧
         (∀ e ∈ xs,∀ k,e.last.classical.stk k=[]) ∧
         (∀ e ∈ xs,HybridController.legalEvents n e.events) ∧
         (∀ e ∈ xs,HybridController.paidDataFlow A Ω T E Z n p q i₀ e.events) ∧
         (∀ e ∈ xs,e.charge.classical≤C*(cap+1)*H^16)) ∧
       (∀ (X : Operator (HybridController.Dimension n)) (j : ℕ),j≤fuel →
         ∀ e ∈ HybridController.run P B j (HybridController.initial P (HybridController.inputBits A Ω T E Z n p q i₀) n X),
           HybridController.storedBits e.last.classical≤C*H^16) ∧
       (∀ ρ : HybridController.Density n,
         let xs := HybridController.run P B fuel (HybridController.initial P (HybridController.inputBits A Ω T E Z n p q i₀) n ρ.val)
         HybridController.physicalMass xs .success≥1-(Z.value:ℝ) ∧
         HybridController.expectedClassical xs≤(C*(H^16):ℕ))
  )


theorem g110_expected : G110Expected := by
  exact NativeController.WholeController.whole_controller_specification

#print axioms g110_expected
end Qatlib.Tests.NativeControllerG110
