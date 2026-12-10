import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachineExecution
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordResources
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordPlan
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordBuilderCompletion
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordNumericSemantics
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Emitter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.EmitterCore
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TableGet
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! The original-input trace is assembled here from the actual finite
subprogram runs. All intermediate bounds are discharged from the original
input before the exported Stack endpoint is used. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine
open Turing

attribute [local irreducible] computedRawSchedule

def parameterList (params : Fin 8 → List Bool) : List (List Bool) :=
  [params 0,params 1,params 2,params 3,params 4,params 5,params 6,params 7]

theorem pack_to_emitter_input (params : Fin 8 → List Bool) (v : Local)
    (builder : NativeWordBuilder.Bank → List Bool) (metadata : Fin 5 → List Bool)
    (hsource : ∀ i,postEmitterStore builder metadata [] (parameterSource i)=(params i).reverse) :
    let S := postEmitterStore builder metadata []
    let packed := (parameterList params).flatMap Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed++[false]
    let v' := putIO v none
    let middle := (⟨some .prefix,v',Function.update S .packed packed⟩ : NativeWord.StackConfig)
    let input := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emitterInput NativeWord.fixedPlan (parameterList params) 0
    ∃ ticks,0<ticks ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some .seed,v,S⟩=
        some ⟨some (.emitter (.start 0)),v',emitterPreparedStore builder metadata input⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some .seed,v,S⟩≤
        packInputCost params+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1 middle+
          (input.length*(2*input.length+5)+3) := by
  dsimp only
  let S := postEmitterStore builder metadata []
  let packed := (parameterList params).flatMap Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed++[false]
  let v' := putIO v none
  let Spack := Function.update S .packed packed
  let input := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emitterInput NativeWord.fixedPlan (parameterList params) 0
  let Spre := Function.update Spack .packed (fixedPrefix++packed)
  obtain ⟨packTicks,hPack,hPackClock⟩ := pack_eight params v S hsource (fun _ => rfl) rfl
  have ePack : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .seed,v,S⟩
      ⟨some .prefix,v',Spack⟩ (packInputCost params) := ⟨packTicks,hPack,hPackClock⟩
  have hPrefix := prefix_run v' Spack
  have ePrefix : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .prefix,v',Spack⟩
      ⟨some (.toEmitter 0),v',Spre⟩
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1 ⟨some .prefix,v',Spack⟩) :=
    ⟨1,hPrefix,le_rfl⟩
  have hraw : fixedPrefix++packed=input := by
    simp [fixedPrefix,packed,input,parameterList,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emitterInput,List.append_assoc,
      show Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 0=[false] from rfl]
  have hselected : Spre .packed=input := by
    simpa only [Spre,Function.update_self] using hraw
  have hempty : Spre emitterInputBank=[] := by
    simp [Spre,Spack,S,emitterInputBank,postEmitterStore]
  obtain ⟨hTransfer,hTransferClock⟩ := to_emitter_call v' Spre input hselected hempty
  have hclear : Function.update Spre .packed []=S := by
    change Function.update (Function.update (Function.update S .packed packed)
      .packed (fixedPrefix++packed)) .packed []=S
    rw [Function.update_idem,Function.update_idem]
    exact Function.update_eq_self .packed S
  have hlast : Function.update (Function.update Spre .packed []) emitterInputBank input.reverse=
      emitterPreparedStore builder metadata input := by
    rw [hclear]
    rfl
  rw [hlast] at hTransfer
  have eTransfer : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.toEmitter 0),v',Spre⟩
      ⟨some (.emitter (.start 0)),v',emitterPreparedStore builder metadata input⟩
      (input.length*(2*input.length+5)+3) := by
    exact ⟨input.length+1,hTransfer,hTransferClock.le⟩
  obtain ⟨ticks,hr,hc⟩ := (ePack.trans ePrefix).trans eTransfer
  have ht : 0<ticks := run_positive_of_label_ne ticks _ _ hr (by
    intro h
    exact Label.noConfusion (Option.some.inj h))
  exact ⟨ticks,ht,hr,hc⟩

private theorem eight_cubic_sum (B : ℕ) (x : Fin 8 → ℕ)
    (hB : 1≤B) (hx : ∀ i,x i≤3*B) :
    4+10000*(x 7)^3+10000*(x 6)^3+10000*(x 5)^3+10000*(x 4)^3+
      10000*(x 3)^3+10000*(x 2)^3+10000*(x 1)^3+10000*(x 0)^3≤3000000*B^3 := by
  have hCube (i : Fin 8) : (x i)^3≤27*B^3 := by
    simpa only [Nat.mul_pow,show (3 : ℕ)^3=27 from rfl] using Nat.pow_le_pow_left (hx i) 3
  have h0 := hCube 0
  have h1 := hCube 1
  have h2 := hCube 2
  have h3 := hCube 3
  have h4 := hCube 4
  have h5 := hCube 5
  have h6 := hCube 6
  have h7 := hCube 7
  have hOne : 1≤B^3 := Nat.one_le_pow 3 B hB
  omega

theorem pack_input_cost_le (params : Fin 8 → List Bool) (B : ℕ)
    (hTable : ((parameterList params).flatMap Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed).length+1≤B) :
    packInputCost params≤3000000*B^3 := by
  let out0 : List Bool := [false]
  let out1 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 7)++out0
  let out2 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 6)++out1
  let out3 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 5)++out2
  let out4 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 4)++out3
  let out5 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 3)++out4
  let out6 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 2)++out5
  let out7 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (params 1)++out6
  let X : Fin 8 → ℕ :=
    ![1+(params 0).length+out7.length,1+(params 1).length+out6.length,
      1+(params 2).length+out5.length,1+(params 3).length+out4.length,
      1+(params 4).length+out3.length,1+(params 5).length+out2.length,
      1+(params 6).length+out1.length,1+(params 7).length+out0.length]
  have hB : 1≤B := by omega
  have hf0 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TableGet.framed_length_ge (params 0)
  have hf1 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TableGet.framed_length_ge (params 1)
  have hf2 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TableGet.framed_length_ge (params 2)
  have hf3 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TableGet.framed_length_ge (params 3)
  have hf4 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TableGet.framed_length_ge (params 4)
  have hf5 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TableGet.framed_length_ge (params 5)
  have hf6 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TableGet.framed_length_ge (params 6)
  have hf7 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TableGet.framed_length_ge (params 7)
  simp only [parameterList,List.flatMap_cons,List.flatMap_nil,
    List.length_append,List.length_nil,Nat.add_zero] at hTable
  have hX : ∀ i,X i≤3*B := by
    intro i
    fin_cases i
    · change 1+(params 0).length+out7.length≤3*B
      dsimp only [out7,out6,out5,out4,out3,out2,out1,out0]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · change 1+(params 1).length+out6.length≤3*B
      dsimp only [out6,out5,out4,out3,out2,out1,out0]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · change 1+(params 2).length+out5.length≤3*B
      dsimp only [out5,out4,out3,out2,out1,out0]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · change 1+(params 3).length+out4.length≤3*B
      dsimp only [out4,out3,out2,out1,out0]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · change 1+(params 4).length+out3.length≤3*B
      dsimp only [out3,out2,out1,out0]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · change 1+(params 5).length+out2.length≤3*B
      dsimp only [out2,out1,out0]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · change 1+(params 6).length+out1.length≤3*B
      dsimp only [out1,out0]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · change 1+(params 7).length+out0.length≤3*B
      dsimp only [out0]
      simp only [List.length_cons,List.length_nil]
      omega
  exact eight_cubic_sum B X hB hX

theorem pack_input_cost_emitter_budget (params : Fin 8 → List Bool) :
    packInputCost params≤3000000*
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.EmitterCore.inputBudget NativeWord.fixedPlan (parameterList params) 0)^3 := by
  apply pack_input_cost_le
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.EmitterCore.inputBudget,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emitterInput,List.length_append]
  omega

theorem generated_tail_complete (params : Fin 8 → List Bool) (v : Local)
    (builder : NativeWordBuilder.Bank → List Bool) (metadata : Fin 5 → List Bool)
    (hsource : ∀ i,postEmitterStore builder metadata [] (parameterSource i)=(params i).reverse)
    (H : ℕ)
    (hH : ∀ bank,(postEmitterStore builder metadata
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emit (parameterList params) 0 [] NativeWord.fixedPlan) bank).length≤H) :
    let S := postEmitterStore builder metadata []
    let packed := (parameterList params).flatMap Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed++[false]
    let v' := putIO v none
    let middle := (⟨some .prefix,v',Function.update S .packed packed⟩ : NativeWord.StackConfig)
    let input := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emitterInput NativeWord.fixedPlan (parameterList params) 0
    let out := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emit (parameterList params) 0 [] NativeWord.fixedPlan
    ∃ emitterTicks steps last,
      0<emitterTicks ∧ emitterTicks<steps ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program emitterTicks ⟨some .seed,v,S⟩=
        some ⟨some (.emitter (.start 0)),v',emitterPreparedStore builder metadata input⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program steps ⟨some .seed,v,S⟩=some (final out last) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program steps ⟨some .seed,v,S⟩≤
        packInputCost params+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1 middle+
          (input.length*(2*input.length+5)+3)+
          3000000000000000*(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.EmitterCore.inputBudget NativeWord.fixedPlan (parameterList params) 0)^12+
          (cleanupBanks.length*(H^2+3*H+3)+1) := by
  dsimp only
  let S := postEmitterStore builder metadata []
  let packed := (parameterList params).flatMap Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed++[false]
  let v' := putIO v none
  let middle : NativeWord.StackConfig := ⟨some .prefix,v',Function.update S .packed packed⟩
  let input := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emitterInput NativeWord.fixedPlan (parameterList params) 0
  let out := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emit (parameterList params) 0 [] NativeWord.fixedPlan
  let emitterCfg : NativeWord.StackConfig :=
    ⟨some (.emitter (.start 0)),v',emitterPreparedStore builder metadata input⟩
  obtain ⟨emitterTicks,hPositive,hInput,hInputClock⟩ :=
    pack_to_emitter_input params v builder metadata hsource
  obtain ⟨emitTicks,emitLast,hEmit,hEmitClock⟩ :=
    emitter_prepared_call (parameterList params) v' builder metadata
  let cleanupCfg : NativeWord.StackConfig :=
    ⟨some cleanupEntry,putEmitter v' emitLast,postEmitterStore builder metadata out⟩
  obtain ⟨cleanTicks,last,hClean,hCleanClock⟩ :=
    cleanup_and_stop (putEmitter v' emitLast) builder metadata out H hH
  have hCleanPositive : 0<cleanTicks := run_positive_of_label_ne cleanTicks _ _ hClean (by
    intro h
    change some cleanupEntry=none at h
    cases h)
  have hBoth : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (emitterTicks+emitTicks) ⟨some .seed,v,S⟩=
      some cleanupCfg := by
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hInput,Option.bind_some,hEmit]
  have hAll : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (emitterTicks+emitTicks+cleanTicks) ⟨some .seed,v,S⟩=
      some (final out last) := by
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hBoth,Option.bind_some,hClean]
  have hStrict : emitterTicks<emitterTicks+emitTicks+cleanTicks :=
    (Nat.le_add_right emitterTicks emitTicks).trans_lt (Nat.lt_add_of_pos_right hCleanPositive)
  refine ⟨emitterTicks,emitterTicks+emitTicks+cleanTicks,last,hPositive,hStrict,hInput,hAll,?_⟩
  rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.clock_add program (emitterTicks+emitTicks) cleanTicks _ cleanupCfg hBoth,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.clock_add program emitterTicks emitTicks _ emitterCfg hInput]
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program emitTicks emitterCfg≤_ at hEmitClock
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program cleanTicks cleanupCfg≤_ at hCleanClock
  exact Nat.add_le_add (Nat.add_le_add hInputClock hEmitClock) hCleanClock

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine


namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
open Turing Matrix


def StackExecutionSpecification : Prop :=
  ∃ C : ℕ,
    0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ),
    let H := budgetParameter A Ω T E Z n p q i₀ rounds
    let first := NativeWordMachine.initial A Ω T E Z n p q i₀ rounds
    let output := expectedOutput A Ω T E Z n p q i₀ rounds
    ∃ (numericSteps builderSteps emitterSteps steps : ℕ)
      (numericVar finalVar : NativeWordMachine.Local)
      (builderCfg emitterCfg : StackConfig),
      0<numericSteps ∧ numericSteps<builderSteps ∧ builderSteps<emitterSteps ∧
      emitterSteps<steps ∧ steps≤C*H^12 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program numericSteps first=
        some (numericCheckpoint A Ω T E Z n p q i₀ rounds numericVar) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program builderSteps first=some builderCfg ∧
      builderCfg.l=some .seed ∧
      (∀ i : Fin 7,builderCfg.stk (.builder (NativeWordBuilder.outputBank i))=
        (expectedBuffer A Ω T E Z n p q i₀ rounds i).reverse) ∧
      (∀ i : Fin 191,builderCfg.stk (.builder (.numeric i))=numericTapes A Ω T E Z i) ∧
      (∀ i : Fin 5,builderCfg.stk (.builder (.meta i))=metadata n p q i₀ rounds i ∧
        builderCfg.stk (.metadataReverse i)=(metadata n p q i₀ rounds i).reverse) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program emitterSteps first=some emitterCfg ∧
      emitterCfg.l=some (.emitter (.start 0)) ∧
      (∀ s : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Emitter.Slot,emitterCfg.stk (.emitter s)=
        (Function.update (fun _ => []) (.inl .tag)
          (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emitterInput fixedPlan (expectedParameters A Ω T E Z n p q i₀ rounds) 0).reverse) s) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program steps first=
        some (NativeWordMachine.final output finalVar) ∧
      TM2.step NativeWordMachine.program (NativeWordMachine.final output finalVar)=none ∧
      (∀ j<steps,∃ cfg : StackConfig,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program j first=some cfg ∧ cfg.l≠none) ∧
      (∀ extra,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program (steps+1+extra) first=none) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock NativeWordMachine.program steps first≤C*H^12 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock NativeWordMachine.program steps first≤C*H^12 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight NativeWordMachine.program steps first≤C*H^12 ∧
      1+(combinedInput A Ω T E Z n p q i₀ rounds).length+output.length≤C*H

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord


namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord

attribute [local irreducible] computedRawSchedule

/-- Every metadata tape is part of the paid external framed stream, including
leading zeroes in Pauli and basis strings. -/
theorem metadata_length_le_input (A Ω T E Z : BinaryRationalInput)
    (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) (i : Fin 5) :
    (metadata n p q i₀ rounds i).length≤
      (combinedInput A Ω T E Z n p q i₀ rounds).length := by
  have h := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TableGet.entry_length
    [rawScheduleInputStream A Ω T E Z,n.bits,pauliBits p,pauliBits q,basisBits i₀,rounds.bits]
    (i.val+1)
  fin_cases i <;> simpa [metadata,combinedInput,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TableGet.stream] using h

theorem original_budget_bounds (A Ω T E Z : BinaryRationalInput)
    (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) :
    let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+
      (computedRawSchedule A Ω T E Z).value.frequencyBits+1
    let H := budgetParameter A Ω T E Z n p q i₀ rounds
    1≤H ∧ (combinedInput A Ω T E Z n p q i₀ rounds).length≤H ∧ W^5≤H ∧ n≤H := by
  dsimp only
  have hb := budget_algebra
    (combinedInput A Ω T E Z n p q i₀ rounds).length
    ((A.bits+Ω.bits+T.bits+E.bits+Z.bits+
      (computedRawSchedule A Ω T E Z).value.frequencyBits+1)^5)
    n (2*n+3).bits.length rounds
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [budgetParameter,Nat.mul_assoc] using hb.1
  · simpa only [budgetParameter,Nat.mul_assoc] using hb.2.1
  · simpa only [budgetParameter,Nat.mul_assoc] using hb.2.2.1
  · simpa only [budgetParameter,Nat.mul_assoc] using hb.2.2.2.1.trans hb.2.2.2.2.2.2.1

/-- The builder begins with linearly bounded actual numeric and metadata
tapes and empty work. A coarse height bound from the preceding execution
is not substituted for these original-input widths. -/
theorem original_builder_widths : ∃ C : ℕ,0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ),
    ∀ b : NativeWordBuilder.Bank,
      (numericCheckpointStore A Ω T E Z n p q i₀ rounds (.builder b)).length≤
        C*budgetParameter A Ω T E Z n p q i₀ rounds := by
  obtain ⟨K,_,hK⟩ := numeric_tape_widths
  refine ⟨K+1,by omega,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1 n p q i₀ rounds b
  have hb := original_budget_bounds A Ω T E Z n p q i₀ rounds
  have hscale : budgetParameter A Ω T E Z n p q i₀ rounds≤
      (K+1)*budgetParameter A Ω T E Z n p q i₀ rounds := by
    simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right (budgetParameter A Ω T E Z n p q i₀ rounds)
        (show 1≤K+1 by omega)
  cases b with
  | numeric i =>
    exact (hK A Ω T E Z ha haw he he1 hz hz1 i).trans
      ((Nat.mul_le_mul_left K hb.2.2.1).trans
        (Nat.mul_le_mul_right _ (Nat.le_succ K)))
  | «meta» i =>
    exact ((metadata_length_le_input A Ω T E Z n p q i₀ rounds i).trans hb.2.1).trans hscale
  | work w => exact Nat.zero_le _

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord



namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine
open Turing

attribute [local irreducible] computedRawSchedule

private theorem prefix_budget_algebra (I U H C : ℕ)
    (hH : 1≤H) (hI : I≤H) (hU : U≤H) :
    40000*(I+1)^3+C*U^2≤(320000+C)*H^3 := by
  have hI' : I+1≤2*H := by omega
  have hIpow := Nat.pow_le_pow_left hI' 3
  have hUpow := Nat.pow_le_pow_left hU 2
  have hHpow : H^2≤H^3 := by
    calc
      _=H^2*1 := (Nat.mul_one _).symm
      _≤H^2*H := Nat.mul_le_mul_left _ hH
      _=H^3 := (Nat.pow_succ H 2).symm
  have hLeft := Nat.mul_le_mul_left 40000 hIpow
  have hRight := Nat.mul_le_mul_left C (hUpow.trans hHpow)
  nlinarith only [hLeft,hRight]

theorem original_numeric_checkpoint_uniform :
    ∃ C : ℕ,0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ),
    let H := NativeWord.budgetParameter A Ω T E Z n p q i₀ rounds
    ∃ ticks v,0<ticks ∧ ticks≤C*H^3 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks (initial A Ω T E Z n p q i₀ rounds)=
        some (NativeWord.numericCheckpoint A Ω T E Z n p q i₀ rounds v) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (initial A Ω T E Z n p q i₀ rounds)≤C*H^3 ∧
      getBuilder v=default ∧ getEmitter v=default := by
  obtain ⟨C,hC,hPrefix⟩ := original_numeric_checkpoint
  refine ⟨320000+C,by omega,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1 n p q i₀ rounds
  dsimp only
  let I := (NativeWord.combinedInput A Ω T E Z n p q i₀ rounds).length
  let r := (computedRawSchedule A Ω T E Z).value
  let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+r.frequencyBits+1
  let H := NativeWord.budgetParameter A Ω T E Z n p q i₀ rounds
  obtain ⟨ticks,v,ht,hr,hclock,hBuilder,hEmitter⟩ :=
    hPrefix A Ω T E Z ha haw he he1 hz hz1 n p q i₀ rounds
  have hcost := input_prefix_cost_le (rawScheduleInputStream A Ω T E Z)
    (NativeWord.metadata n p q i₀ rounds)
  change inputPrefixCost (rawScheduleInputStream A Ω T E Z)
    (NativeWord.metadata n p q i₀ rounds)≤40000*(I+1)^3 at hcost
  have hBudget := NativeWord.budget_algebra I (W^5) n (2*n+3).bits.length rounds
  have hH : 1≤H := by
    simpa only [H,NativeWord.budgetParameter,I,W,r,Nat.mul_assoc] using hBudget.1
  have hI : I≤H := by
    simpa only [H,NativeWord.budgetParameter,I,W,r,Nat.mul_assoc] using hBudget.2.1
  have hU : W^5≤H := by
    simpa only [H,NativeWord.budgetParameter,I,W,r,Nat.mul_assoc] using hBudget.2.2.1
  have hAlg := prefix_budget_algebra I (W^5) H C hH hI hU
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (initial A Ω T E Z n p q i₀ rounds)≤
    inputPrefixCost (rawScheduleInputStream A Ω T E Z)
      (NativeWord.metadata n p q i₀ rounds)+C*W^10 at hclock
  rw [show W^10=(W^5)^2 from Nat.pow_mul W 5 2] at hclock
  have hTotal : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (initial A Ω T E Z n p q i₀ rounds)≤
      (320000+C)*H^3 :=
    (hclock.trans (Nat.add_le_add_right hcost _)).trans hAlg
  have hTicks := run_steps_le_clock program ticks _ _ hr
  exact ⟨ticks,v,ht,hTicks.trans hTotal,hr,hTotal,hBuilder,hEmitter⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine
open Turing

attribute [local irreducible] computedRawSchedule Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program NativeWordBuilder.program

theorem builder_call (v : Local) (S : Bank → List Bool)
    (f g : NativeWordBuilder.Store) (ticks : ℕ) (w : NativeWordBuilder.Local)
    (hS : ∀ b,S (builderCode b)=f b)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordBuilder.program ticks
      ⟨some NativeWordBuilder.entry,getBuilder v,f⟩=some ⟨none,w,g⟩) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.builder NativeWordBuilder.entry),v,S⟩=
      some ⟨some .seed,putBuilder v w,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame builderCode S g⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.builder NativeWordBuilder.entry),v,S⟩=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock NativeWordBuilder.program ticks
        ⟨some NativeWordBuilder.entry,getBuilder v,f⟩ := by
  have he : (fun b => S (builderCode b))=f := funext hS
  rw [←he] at hr
  obtain ⟨hN,hC⟩ := call_execution builderCode Label.builder .seed getBuilder putBuilder
    builderCode_injective (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    NativeWordBuilder.program (fun _ => by simp only [program]) NativeWordBuilder.entry v S ticks _ hr
  constructor
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_none,Option.getD_none] using hN
  · simpa only [he] using hC


theorem builder_frame (f g : NativeWordBuilder.Store) (metadata : Fin 5 → List Bool) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame builderCode (postEmitterStore f metadata []) g=
      postEmitterStore g metadata [] := by
  funext bank
  cases bank with
  | builder b => exact Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at builderCode _ g builderCode_injective b
  | metadataReverse i =>
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside builderCode _ g _ (by intro b; simp [builderCode])]
    rfl
  | input | reader | packed | copyRestore =>
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside builderCode _ g _ (by intro b; simp [builderCode])]
    rfl
  | parseWork s =>
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside builderCode _ g _ (by intro b; simp [builderCode])]
    rfl
  | frameWork s =>
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside builderCode _ g _ (by intro b; simp [builderCode])]
    rfl
  | emitter s =>
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside builderCode _ g _ (by intro b; simp [builderCode])]
    cases s with
    | inl w => cases w <;> rfl
    | inr w => rfl


private theorem transfer_budget_algebra (H P I : ℕ) (hH : 1≤H) (hI : I≤P*H) :
    I*(2*I+5)+3≤(P*(2*P+5)+3)*H^2 := by
  have hother : 2*I+5≤(2*P+5)*H := by nlinarith only [hI,hH]
  have hm := Nat.mul_le_mul hI hother
  have hpow : 1≤H^2 := Nat.one_le_pow 2 H hH
  nlinarith only [hm,hpow]


private theorem cleanup_budget_algebra (H B count : ℕ) (hH : 1≤H) :
    count*((B*H^5)^2+3*(B*H^5)+3)+1≤
      (count*(B^2+3*B+3)+1)*H^10 := by
  have hpow : H^5≤H^10 := Nat.pow_le_pow_right hH (by decide)
  have hone : 1≤H^10 := Nat.one_le_pow 10 H hH
  have hlow := Nat.mul_le_mul_left (3*B) hpow
  have hsq : (B*H^5)^2=B^2*H^10 := by ring
  rw [hsq]
  have hs : B^2*H^10+3*(B*H^5)+3≤(B^2+3*B+3)*H^10 := by
    nlinarith only [hlow,hone]
  have hsum := Nat.mul_le_mul_left count hs
  nlinarith only [hsum,hone]


private theorem tail_sum_budget (H P B sf nodes count pack prefixCost transfer emit cleanup : ℕ)
    (hH : 1≤H)
    (hpack : pack≤3000000*(P*H)^3)
    (hprefix : prefixCost≤(sf*(B+P+nodes+1))*H^10)
    (htransfer : transfer≤(P*(2*P+5)+3)*H^2)
    (hemit : emit≤3000000000000000*(P*H)^12)
    (hcleanup : cleanup≤(count*((B+P)^2+3*(B+P)+3)+1)*H^10) :
    pack+prefixCost+transfer+emit+cleanup≤
      (3000000*P^3+sf*(B+P+nodes+1)+(P*(2*P+5)+3)+
        3000000000000000*P^12+(count*((B+P)^2+3*(B+P)+3)+1))*H^12 := by
  have h3 : H^3≤H^12 := Nat.pow_le_pow_right hH (by decide)
  have h2 : H^2≤H^12 := Nat.pow_le_pow_right hH (by decide)
  have h10 : H^10≤H^12 := Nat.pow_le_pow_right hH (by decide)
  have hp := Nat.mul_le_mul_left (3000000*P^3) h3
  have hq := Nat.mul_le_mul_left (sf*(B+P+nodes+1)) h10
  have hr := Nat.mul_le_mul_left (P*(2*P+5)+3) h2
  have hc := Nat.mul_le_mul_left (count*((B+P)^2+3*(B+P)+3)+1) h10
  simp only [Nat.mul_pow] at hpack hemit
  nlinarith only [hpack,hprefix,htransfer,hemit,hcleanup,hp,hq,hr,hc]


def tailFactor (B P : ℕ) : ℕ :=
  3000000*P^3+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.sweepFactor program*(B+P+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes program+1)+
    (P*(2*P+5)+3)+3000000000000000*P^12+
      (cleanupBanks.length*((B+P)^2+3*(B+P)+3)+1)

theorem generated_tail_uniform (params : Fin 8 → List Bool) (v : Local)
    (builder : NativeWordBuilder.Store) (metadata : Fin 5 → List Bool)
    (hsource : ∀ i,postEmitterStore builder metadata [] (parameterSource i)=(params i).reverse)
    (H B P : ℕ) (hH : 1≤H)
    (hBuilder : ∀ b,(builder b).length≤B*H^5)
    (hMetadata : ∀ i,(metadata i).length≤B*H^5)
    (hBudget : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.EmitterCore.inputBudget NativeWord.fixedPlan (parameterList params) 0≤P*H) :
    let input := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emitterInput NativeWord.fixedPlan (parameterList params) 0
    let output := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emit (parameterList params) 0 [] NativeWord.fixedPlan
    ∃ emitterTicks steps last,0<emitterTicks ∧ emitterTicks<steps ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program emitterTicks ⟨some .seed,v,postEmitterStore builder metadata []⟩=
        some ⟨some (.emitter (.start 0)),putIO v none,emitterPreparedStore builder metadata input⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program steps ⟨some .seed,v,postEmitterStore builder metadata []⟩=
        some (final output last) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program steps ⟨some .seed,v,postEmitterStore builder metadata []⟩≤
        tailFactor B P*H^12 := by
  dsimp only
  let J := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.EmitterCore.inputBudget NativeWord.fixedPlan (parameterList params) 0
  let input := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emitterInput NativeWord.fixedPlan (parameterList params) 0
  let output := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emit (parameterList params) 0 [] NativeWord.fixedPlan
  let packed := (parameterList params).flatMap Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed++[false]
  let middle : NativeWord.StackConfig := ⟨some .prefix,putIO v none,
    Function.update (postEmitterStore builder metadata []) .packed packed⟩
  have hInput : input.length≤J := by
    change input.length≤1+input.length+output.length+_
    omega
  have hOutput : output.length≤J := by
    change output.length≤1+input.length+output.length+_
    omega
  have hPacked : packed.length≤J := by
    simp only [packed,List.length_append,List.length_cons,List.length_nil]
    dsimp only [J,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.EmitterCore.inputBudget,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emitterInput]
    simp only [List.length_append]
    omega
  have h15 : H≤H^5 := by simpa only [pow_one] using
    (Nat.pow_le_pow_right hH (show 1≤5 by decide))
  have hP5 : P*H≤P*H^5 := Nat.mul_le_mul_left P h15
  have hPost : ∀ bank,(postEmitterStore builder metadata output bank).length≤(B+P)*H^5 := by
    intro bank
    cases bank with
    | builder b =>
      exact (hBuilder b).trans (Nat.mul_le_mul_right _ (Nat.le_add_right B P))
    | metadataReverse i =>
      exact (hMetadata i).trans (Nat.mul_le_mul_right _ (Nat.le_add_right B P))
    | emitter s =>
      cases s with
      | inl w =>
        cases w
        all_goals first
        | exact Nat.zero_le _
        | simpa only [postEmitterStore,List.length_reverse] using hOutput.trans
            ((hBudget.trans hP5).trans (Nat.mul_le_mul_right _ (Nat.le_add_left P B)))
      | inr w => exact Nat.zero_le _
    | input | reader | packed | copyRestore | parseWork s | frameWork s => exact Nat.zero_le _
  have hMiddle : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight middle.stk≤(B+P)*H^5 := by
    apply Finset.sup_le
    intro bank _
    by_cases hp : bank=Bank.packed
    · subst bank
      change packed.length≤_
      exact (hPacked.trans (hBudget.trans hP5)).trans
        (Nat.mul_le_mul_right _ (Nat.le_add_left P B))
    · change (Function.update (postEmitterStore builder metadata []) Bank.packed packed bank).length≤_
      rw [Function.update_of_ne hp]
      cases bank with
      | builder b =>
        exact (hBuilder b).trans (Nat.mul_le_mul_right _ (Nat.le_add_right B P))
      | metadataReverse i =>
        exact (hMetadata i).trans (Nat.mul_le_mul_right _ (Nat.le_add_right B P))
      | emitter s => cases s with
        | inl w => cases w <;> exact Nat.zero_le _
        | inr w => exact Nat.zero_le _
      | input | reader | packed | copyRestore | parseWork s | frameWork s => exact Nat.zero_le _
  obtain ⟨et,ticks,last,het,hlt,hInputRun,hRun,hClock⟩ :=
    generated_tail_complete params v builder metadata hsource ((B+P)*H^5) hPost
  have hpref := fixed_program_quintic_clock program 1 H (B+P) 1 middle hH
    (by simpa only [Nat.one_mul] using Nat.one_le_pow 5 H hH) hMiddle
  simp only [Nat.one_mul,Nat.mul_one] at hpref
  have hpack := pack_input_cost_emitter_budget params
  have hpack' : packInputCost params≤3000000*(P*H)^3 :=
    hpack.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBudget 3))
  have htransfer := transfer_budget_algebra H P input.length hH (hInput.trans hBudget)
  have hemit : 3000000000000000*J^12≤3000000000000000*(P*H)^12 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBudget 12)
  have hclean := cleanup_budget_algebra H (B+P) cleanupBanks.length hH
  have hsum := tail_sum_budget H P B (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.sweepFactor program)
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes program) cleanupBanks.length
    (packInputCost params) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1 middle)
    (input.length*(2*input.length+5)+3) (3000000000000000*J^12)
    (cleanupBanks.length*(((B+P)*H^5)^2+3*((B+P)*H^5)+3)+1)
    hH hpack' hpref htransfer hemit hclean
  exact ⟨et,ticks,last,het,hlt,hInputRun,hRun,hClock.trans hsum⟩


end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine


namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine

theorem numeric_checkpoint_builder_store (A Ω T E Z : BinaryRationalInput)
    (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) :
    NativeWord.numericCheckpointStore A Ω T E Z n p q i₀ rounds=
      postEmitterStore
        (NativeWordBuilder.builderInput (NativeWord.numericTapes A Ω T E Z) n p q i₀ rounds)
        (fun i => (NativeWord.metadata n p q i₀ rounds i).reverse) [] := by
  funext bank
  cases bank with
  | builder b => cases b <;> rfl
  | emitter s =>
    cases s with
    | inl w => cases w <;> rfl
    | inr w => rfl
  | metadataReverse i | input | reader | packed | copyRestore | parseWork s | frameWork s => rfl


end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
open Turing

open NativeWordMachine
attribute [local irreducible] computedRawSchedule NativeWordMachine.program
  NativeWordBuilder.program Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun

def parameterVector (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) : Fin 8 → Bits :=
  ![header n,encodeBlock (expectedW (numericTapes A Ω T E Z) p q),
    encodeBlock (adjoint (expectedW (numericTapes A Ω T E Z) p q)),
    encodeBlock (source i₀),encodeBlock [.mark],encodeBlock [.forward],
    encodeBlock [.backward],rounds.bits]

theorem parameterVector_list (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) :
    parameterList (parameterVector A Ω T E Z n p q i₀ rounds)=
      expectedParameters A Ω T E Z n p q i₀ rounds := rfl

private theorem two_bits_lt_four (bits : Bits) (h : bits.length=2) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits<4 := by
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp h
  cases a <;> cases b <;> decide


theorem original_builder_canonical (A Ω T E Z : BinaryRationalInput)
    (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) :
    NativeWordBuilder.RotationCanonical
      (NativeWordBuilder.builderInput (numericTapes A Ω T E Z) n p q i₀ rounds) := by
  intro j field
  have h := rotation_tape_canonical A Ω T E Z j field
  fin_cases j <;> fin_cases field <;>
    simpa [NativeWordBuilder.builderInput,NativeWordBuilder.rotationBank,rotationPort]
      using h.symm


theorem original_builder_phases (A Ω T E Z : BinaryRationalInput)
    (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) :
    NativeWordBuilder.PhaseSmall
      (NativeWordBuilder.builderInput (numericTapes A Ω T E Z) n p q i₀ rounds) := by
  have h0 := two_bits_lt_four _ (numeric_select_length A Ω T E Z 0)
  have h1 := two_bits_lt_four _ (numeric_select_length A Ω T E Z 1)
  have h2 := two_bits_lt_four _ (numeric_select_length A Ω T E Z 2)
  exact ⟨h0,h1,h2⟩


private theorem fifth_input_algebra (K H n F : ℕ) (hH : 1≤H) (hn : n≤H) :
    F*(K*H+n+1)^5≤(F*(K+2)^5)*H^5 := by
  have hbase : K*H+n+1≤(K+2)*H := by nlinarith only [hn,hH]
  have hp := Nat.mul_le_mul_left F (Nat.pow_le_pow_left hbase 5)
  simpa only [Nat.mul_pow,Nat.mul_assoc] using hp


private theorem final_width_algebra (K H d D ticks : ℕ)
    (hH : 1≤H) (ht : ticks≤D*H^5) :
    K*H+d*ticks≤(K+d*D+1)*H^5 := by
  have h15 : H≤H^5 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right hH (show 1≤5 by decide))
  have hk := Nat.mul_le_mul_left K h15
  have hd := Nat.mul_le_mul_left d ht
  calc
    _≤K*H^5+d*(D*H^5) := Nat.add_le_add hk hd
    _=(K+d*D)*H^5 := by rw [←Nat.mul_assoc,←Nat.add_mul]
    _≤(K+d*D+1)*H^5 := Nat.mul_le_mul_right _ (Nat.le_succ _)


private theorem three_clock_algebra (H C0 C1 C2 x y z : ℕ) (hH : 1≤H)
    (hx : x≤C0*H^3) (hy : y≤C1*H^10) (hz : z≤C2*H^12) :
    x+y+z≤(C0+C1+C2)*H^12 := by
  have h3 := Nat.mul_le_mul_left C0 (Nat.pow_le_pow_right hH (show 3≤12 by decide))
  have h10 := Nat.mul_le_mul_left C1 (Nat.pow_le_pow_right hH (show 10≤12 by decide))
  nlinarith only [hx,hy,hz,h3,h10]


private theorem global_height_algebra (H C I clock : ℕ)
    (hH : 1≤H) (hI : I≤H) (hc : clock≤C*H^12) :
    I+clock≤(C+1)*H^12 := by
  have h112 : H≤H^12 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right hH (show 1≤12 by decide))
  nlinarith only [hI,hc,h112]


private theorem final_constant_inclusions (x P : ℕ) :
    x≤x+P+2 ∧ x+1≤x+P+2 ∧ P≤x+P+2 := by
  omega


private theorem prepared_emitter_tapes (builder : NativeWordBuilder.Store)
    (metadataTapes : Fin 5 → Bits) (raw : Bits) :
    ∀ s : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Emitter.Slot,
      emitterPreparedStore builder metadataTapes raw (.emitter s)=
        (Function.update (fun _ : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Emitter.Slot => [])
          (.inl Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.EmitterCore.Work.tag) raw.reverse) s := by
  intro s
  change emitterPreparedStore builder metadataTapes raw (emitterCode s)=_
  rw [emitter_prepared_projection]
  cases s with
  | inl w => cases w <;> rfl
  | inr w => rfl


private theorem initial_height_le (bits : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight
      ((TM2.init Bank.input bits.reverse : StackConfig).stk) ≤ bits.length := by
  apply Finset.sup_le
  intro bank _
  by_cases hb : bank=Bank.input
  · subst bank
    simpa only [TM2.init,Function.update_self,List.length_reverse] using
      (Nat.le_refl bits.length)
  · simpa only [TM2.init,Function.update_of_ne hb,List.length_nil] using
      (Nat.zero_le bits.length)


/-- All numerical, metadata, native-generation and emitter premises are
discharged from the six actual original framed input fields. -/
theorem stack_execution : StackExecutionSpecification := by
  obtain ⟨C0,hC0,hPrefix⟩ := original_numeric_checkpoint_uniform
  obtain ⟨K,hK,hWidths⟩ := original_builder_widths
  obtain ⟨P,hP,hNative⟩ := original_native_widths
  let d := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes NativeWordBuilder.program
  let sf := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.sweepFactor NativeWordBuilder.program
  let D := NativeWordBuilder.builderFactor d*(K+2)^5
  let B := K+d*D+1
  let C1 := D*sf*(K+d*D+1)
  let C2 := tailFactor B P
  let Csum := C0+C1+C2
  let C := Csum+P+2
  refine ⟨C,Nat.succ_pos _,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1 n p q i₀ rounds
  dsimp only
  let H := budgetParameter A Ω T E Z n p q i₀ rounds
  let input := combinedInput A Ω T E Z n p q i₀ rounds
  let output := expectedOutput A Ω T E Z n p q i₀ rounds
  let numeric := numericTapes A Ω T E Z
  let f := NativeWordBuilder.builderInput numeric n p q i₀ rounds
  let g := NativeWordBuilder.builderFinal numeric n p q i₀ rounds
  let mrev := fun i => (metadata n p q i₀ rounds i).reverse
  let params := parameterVector A Ω T E Z n p q i₀ rounds
  have hHB := original_budget_bounds A Ω T E Z n p q i₀ rounds
  have hH : 1≤H := hHB.1
  have hn : n≤H := hHB.2.2.2
  have hInitial : ∀ b,(f b).length≤K*H := by
    intro b
    have hb := hWidths A Ω T E Z ha haw he he1 hz hz1 n p q i₀ rounds b
    cases b <;> exact hb
  obtain ⟨nt,nv,hnt,hntCap,hNum,hNumClock,_,_⟩ :=
    hPrefix A Ω T E Z ha haw he he1 hz hz1 n p q i₀ rounds
  obtain ⟨bt,bv,hbt,hBuilder⟩ :=
    NativeWordBuilder.builder_complete numeric n p q i₀ rounds (getBuilder nv)
      (original_builder_canonical A Ω T E Z n p q i₀ rounds)
      (original_builder_phases A Ω T E Z n p q i₀ rounds) (K*H) hInitial
  have hbtCap : bt≤D*H^5 := hbt.trans
    (fifth_input_algebra K H n (NativeWordBuilder.builderFactor d) hH hn)
  have hbtPos : 0<bt := by
    cases bt with
    | zero =>
      rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun] at hBuilder
      have hh := congrArg TM2.Cfg.l (Option.some.inj hBuilder)
      cases hh
    | succ bt => exact Nat.succ_pos bt
  have hProjection : ∀ b,numericCheckpointStore A Ω T E Z n p q i₀ rounds (builderCode b)=f b := by
    intro b
    cases b <;> rfl
  obtain ⟨hBuilderOuter,hBuilderClockEq⟩ :=
    builder_call nv (numericCheckpointStore A Ω T E Z n p q i₀ rounds)
      f g bt bv hProjection hBuilder
  have hFrame : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame builderCode
      (numericCheckpointStore A Ω T E Z n p q i₀ rounds) g=
      postEmitterStore g mrev [] := by
    rw [numeric_checkpoint_builder_store,builder_frame]
  rw [hFrame] at hBuilderOuter
  let builderCfg : StackConfig := ⟨some .seed,putBuilder nv bv,postEmitterStore g mrev []⟩
  have hBuilderRun : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program (nt+bt)
      (initial A Ω T E Z n p q i₀ rounds)=some builderCfg := by
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hNum,Option.bind_some]
    exact hBuilderOuter
  have hFirstHeight : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight f≤K*H^5 := by
    apply Finset.sup_le
    intro b _
    have h15 : H≤H^5 := by
      simpa only [pow_one] using (Nat.pow_le_pow_right hH (show 1≤5 by decide))
    exact (hInitial b).trans (Nat.mul_le_mul_left K h15)
  have hBuilderClock := fixed_program_quintic_clock NativeWordBuilder.program bt H K D
    ⟨some NativeWordBuilder.entry,getBuilder nv,f⟩ hH hbtCap hFirstHeight
  have hOuterClock : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock NativeWordMachine.program bt
      (numericCheckpoint A Ω T E Z n p q i₀ rounds nv)≤C1*H^10 := by
    change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock NativeWordMachine.program bt
      ⟨some (.builder NativeWordBuilder.entry),nv,
        numericCheckpointStore A Ω T E Z n p q i₀ rounds⟩≤C1*H^10
    rw [hBuilderClockEq]
    exact hBuilderClock
  have hFinalRaw := fixed_program_final_lengths_le NativeWordBuilder.program bt (K*H)
    ⟨some NativeWordBuilder.entry,getBuilder nv,f⟩ ⟨none,bv,g⟩ hBuilder hInitial
  have hFinalWidth : ∀ b,(g b).length≤B*H^5 := by
    intro b
    exact (hFinalRaw b).trans (final_width_algebra K H d D bt hH hbtCap)
  have hMetaWidth : ∀ i,(mrev i).length≤B*H^5 := by
    intro i
    have hm := (metadata_length_le_input A Ω T E Z n p q i₀ rounds i).trans hHB.2.1
    have h15 : H≤H^5 := by
      simpa only [pow_one] using (Nat.pow_le_pow_right hH (show 1≤5 by decide))
    have hB : 1≤B := Nat.succ_le_succ (Nat.zero_le _)
    have hScale : H^5≤B*H^5 := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (H^5) hB
    simpa only [mrev,List.length_reverse] using hm.trans (h15.trans hScale)
  have hSources : ∀ i,postEmitterStore g mrev [] (parameterSource i)=(params i).reverse := by
    intro i
    fin_cases i
    · change g (NativeWordBuilder.outputBank 0)=
        (expectedBuffer A Ω T E Z n p q i₀ rounds 0).reverse
      exact NativeWordBuilder.builder_final_outputs numeric n p q i₀ rounds 0
    · change g (NativeWordBuilder.outputBank 1)=
        (expectedBuffer A Ω T E Z n p q i₀ rounds 1).reverse
      exact NativeWordBuilder.builder_final_outputs numeric n p q i₀ rounds 1
    · change g (NativeWordBuilder.outputBank 2)=
        (expectedBuffer A Ω T E Z n p q i₀ rounds 2).reverse
      exact NativeWordBuilder.builder_final_outputs numeric n p q i₀ rounds 2
    · change g (NativeWordBuilder.outputBank 3)=
        (expectedBuffer A Ω T E Z n p q i₀ rounds 3).reverse
      exact NativeWordBuilder.builder_final_outputs numeric n p q i₀ rounds 3
    · change g (NativeWordBuilder.outputBank 4)=
        (expectedBuffer A Ω T E Z n p q i₀ rounds 4).reverse
      exact NativeWordBuilder.builder_final_outputs numeric n p q i₀ rounds 4
    · change g (NativeWordBuilder.outputBank 5)=
        (expectedBuffer A Ω T E Z n p q i₀ rounds 5).reverse
      exact NativeWordBuilder.builder_final_outputs numeric n p q i₀ rounds 5
    · change g (NativeWordBuilder.outputBank 6)=
        (expectedBuffer A Ω T E Z n p q i₀ rounds 6).reverse
      exact NativeWordBuilder.builder_final_outputs numeric n p q i₀ rounds 6
    · rfl
  obtain ⟨hIO,_,hEmitterBudget⟩ :=
    hNative A Ω T E Z ha haw he he1 hz hz1 n p q i₀ rounds
  have hBudget : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.EmitterCore.inputBudget fixedPlan (parameterList params) 0≤P*H := by
    rw [parameterVector_list]
    exact hEmitterBudget
  obtain ⟨et,tailTicks,fv,het,hetTail,hEmitter,hFinal,hTailClock⟩ :=
    generated_tail_uniform params (putBuilder nv bv) g mrev hSources H B P
      hH hFinalWidth hMetaWidth hBudget
  have hOutput : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emit (parameterList params) 0 [] fixedPlan=output := by
    rw [parameterVector_list]
    exact fixedPlan_emit n (expectedW numeric p q) (source i₀) rounds 0 []
  let emitterCfg : StackConfig := ⟨some (.emitter (.start 0)),
    putIO (putBuilder nv bv) none,
    emitterPreparedStore g mrev (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emitterInput fixedPlan
      (expectedParameters A Ω T E Z n p q i₀ rounds) 0)⟩
  have hEmitterRun : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program (nt+bt+et)
      (initial A Ω T E Z n p q i₀ rounds)=some emitterCfg := by
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hBuilderRun,Option.bind_some]
    simpa only [params,parameterVector_list] using hEmitter
  have hFinalRun : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program (nt+bt+tailTicks)
      (initial A Ω T E Z n p q i₀ rounds)=some (NativeWordMachine.final output fv) := by
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hBuilderRun,Option.bind_some]
    simpa only [hOutput] using hFinal
  have hTotalClock : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock NativeWordMachine.program (nt+bt+tailTicks)
      (initial A Ω T E Z n p q i₀ rounds)≤Csum*H^12 := by
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.clock_add NativeWordMachine.program (nt+bt) tailTicks _ builderCfg hBuilderRun,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.clock_add NativeWordMachine.program nt bt _ _ hNum]
    exact three_clock_algebra H C0 C1 C2 _ _ _ hH hNumClock hOuterClock hTailClock
  have hCC : Csum≤C := (final_constant_inclusions Csum P).1
  have hCC1 : Csum+1≤C := (final_constant_inclusions Csum P).2.1
  have hPC : P≤C := (final_constant_inclusions Csum P).2.2
  have hClock : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock NativeWordMachine.program (nt+bt+tailTicks)
      (initial A Ω T E Z n p q i₀ rounds)≤C*H^12 :=
    hTotalClock.trans (Nat.mul_le_mul_right _ hCC)
  have hSteps := (run_steps_le_clock NativeWordMachine.program _ _ _ hFinalRun).trans hClock
  have hMax := (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.maxClock_le_clock NativeWordMachine.program _ _).trans hClock
  have hHeight0 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight
      (initial A Ω T E Z n p q i₀ rounds).stk ≤ input.length :=
    initial_height_le input
  have hHeight := (max_height_le_initial_add_clock NativeWordMachine.program _ _).trans
    ((Nat.add_le_add_right hHeight0 _).trans
      ((global_height_algebra H Csum input.length _ hH hHB.2.1 hTotalClock).trans
        (Nat.mul_le_mul_right _ hCC1)))
  refine ⟨nt,nt+bt,nt+bt+et,nt+bt+tailTicks,nv,fv,builderCfg,emitterCfg,?_⟩
  refine And.intro hnt ?_
  refine And.intro (Nat.lt_add_of_pos_right hbtPos) ?_
  refine And.intro (Nat.lt_add_of_pos_right het) ?_
  refine And.intro (Nat.add_lt_add_left hetTail (nt+bt)) ?_
  refine And.intro hSteps ?_
  refine And.intro hNum ?_
  refine And.intro hBuilderRun ?_
  refine And.intro rfl ?_
  refine And.intro (by
    intro i
    exact NativeWordBuilder.builder_final_outputs numeric n p q i₀ rounds i) ?_
  refine And.intro (by
    intro i
    exact NativeWordBuilder.builder_final_numeric numeric n p q i₀ rounds i) ?_
  refine And.intro (by
    intro i
    exact ⟨NativeWordBuilder.builder_final_metadata numeric n p q i₀ rounds i,rfl⟩) ?_
  refine And.intro hEmitterRun ?_
  refine And.intro rfl ?_
  refine And.intro
    (prepared_emitter_tapes g mrev
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emitterInput fixedPlan (expectedParameters A Ω T E Z n p q i₀ rounds) 0)) ?_
  refine And.intro hFinalRun ?_
  refine And.intro rfl ?_
  refine And.intro (run_earlier_active NativeWordMachine.program _ _ _ hFinalRun) ?_
  refine And.intro (run_after_stop NativeWordMachine.program _ _ _ hFinalRun rfl) ?_
  refine And.intro hClock ?_
  refine And.intro hMax ?_
  refine And.intro hHeight ?_
  exact (hIO.trans (Nat.mul_le_mul_right _ hPC))


end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
