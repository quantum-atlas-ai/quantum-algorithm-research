import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordStackExecution
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordRaw
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordSemantics
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! The complete original-input native compiler: the same fixed stack trace
supplies the checkpoints, the raw implementation and the quantum semantics. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
open Turing

attribute [local irreducible] computedRawSchedule numericTapes

private theorem budget_positive_aux (a b c : ℕ) : 1≤1+a+b+c := by omega

/-- One fixed finite program consumes the original rational data and quantum
metadata and emits the exact native word, with all frozen checkpoints and
uniform bounds. Trial selection, measurement and retries are separate tasks. -/
theorem native_word : NativeWordSpecification := by
  obtain ⟨Cs,hCs,hStack⟩ := stack_execution
  obtain ⟨q₀,N,K,_,hRaw⟩ := raw_implementation
  let C := Cs+K*(Cs+2*Cs^2)
  have hC : 0<C := lt_of_lt_of_le hCs (Nat.le_add_right _ _)
  have hCsC : Cs≤C := Nat.le_add_right _ _
  have hKC : K*(Cs+2*Cs^2)≤C := Nat.le_add_left _ _
  refine ⟨q₀,N,C,hC,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1 n p q i₀ rounds
  dsimp only
  let H := budgetParameter A Ω T E Z n p q i₀ rounds
  obtain ⟨numericSteps,builderSteps,emitterSteps,steps,numericVar,finalVar,
      builderCfg,emitterCfg,hNumericPos,hNumericBuilder,hBuilderEmitter,
      hEmitterStop,hSteps,hNumeric,hBuilder,hBuilderLabel,hBuffers,
      hNumericTapes,hMetadata,hEmitter,hEmitterLabel,hEmitterTapes,hFinal,
      hStop,hActive,hExtra,hClock,hMaxClock,hMaxHeight,hIO⟩ :=
    hStack A Ω T E Z ha haw he he1 hz hz1 n p q i₀ rounds
  have hH : 1≤H := budget_positive_aux _ _ _
  have hRawRun := hRaw (combinedInput A Ω T E Z n p q i₀ rounds)
    (expectedOutput A Ω T E Z n p q i₀ rounds) steps finalVar H Cs Cs hH
    hFinal hClock hMaxClock hIO
  have hCost : Cs*H^12≤C*H^12 := Nat.mul_le_mul_right _ hCsC
  have hRawCost : K*(Cs+2*Cs^2)*H^12≤C*H^12 :=
    Nat.mul_le_mul_right _ hKC
  refine ⟨numericSteps,builderSteps,emitterSteps,steps,numericVar,finalVar,
    builderCfg,emitterCfg,hNumericPos,hNumericBuilder,hBuilderEmitter,
    hEmitterStop,hSteps.trans hCost,hNumeric,hBuilder,hBuilderLabel,hBuffers,
    hNumericTapes,hMetadata,hEmitter,hEmitterLabel,hEmitterTapes,hFinal,
    hStop,hActive,hExtra,hClock.trans hCost,hMaxClock.trans hCost,
    hMaxHeight.trans hCost,hIO.trans (Nat.mul_le_mul_right H hCsC),
    runs_mono hRawRun hRawCost hRawCost,?_⟩
  exact generated_semantics A Ω T E Z ha haw n p q i₀ rounds

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
