import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerSetup
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerExecution
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! The original-input setup execution reaches the real lowered interactive
program, with the same source clock and unchanged operator. This is a live
setupDone boundary, not the complete stopped controller theorem. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController
open Turing


abbrev lowerSourceConfig (l : Label) (v : Local) (S : Store) :=
  NativeControllerAssembly.mapConfig (Fintype.equivFin Bank) (Fintype.equivFin Label)
    (sourceConfig l v S)

theorem setup_projection : NativeControllerAssembly.classicalCode program=setupSource := by
  funext l
  unfold NativeControllerAssembly.classicalCode setupSource
  dsimp only [program]
  cases code l <;> rfl

theorem fields_stream_input (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) :
    fieldsStream (originalFields A Ω T E Z n p q i₀)=
      HybridController.inputBits A Ω T E Z n p q i₀ := by
  simp [fieldsStream,originalFields,HybridController.inputBits,List.ofFn_succ]

theorem setup_original_initial (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (X : Operator (HybridController.Dimension n)) :
    HybridController.initial lowered (HybridController.inputBits A Ω T E Z n p q i₀) n X=
      ⟨lowerSourceConfig (.transfer .boot 0) default
        (setupInputStore (originalFields A Ω T E Z n p q i₀)),X,.running⟩ := by
  simp only [HybridController.initial,lowered,program,NativeControllerAssembly.Program.lower,
    lowerSourceConfig,NativeControllerAssembly.mapConfig,sourceConfig,Option.map_some,
    setupInputStore,NativeControllerAssembly.reindexStore_update,fields_stream_input]
  rfl

def setupBudget (C : ℕ) (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) : ℕ :=
  let fields := originalFields A Ω T E Z n p q i₀
  let r := (computedRawSchedule A Ω T E Z).value
  let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+r.frequencyBits+1
  (((((setupParsingCost fields+(5*(fields 0).length+4)*(12*(fields 0).length+9))+
    C*W^6)+(rawScheduleOutputStream r).length*
    (2*(rawScheduleOutputStream r).length+5)+3)+rawExtractionCost r)+
    setupMetadataCost n r.retryFuel)

/-- No supplied run, schedule, or target state: the fixed lowered program reads
its original input and reaches the exact setup frame with a singleton receipt. -/
theorem setup_hybrid_execution :
    ∃ C : ℕ,0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n)
      (B : Matrix (Reg n) (Reg n) ℂ) (X : Operator (HybridController.Dimension n)),
    let fields := originalFields A Ω T E Z n p q i₀
    let r := (computedRawSchedule A Ω T E Z).value
    ∃ (ticks : ℕ) (v : Local),
      HybridController.run lowered B ticks
        (HybridController.initial lowered (HybridController.inputBits A Ω T E Z n p q i₀) n X)=
          [HybridController.classicalReceipt
            (lowerSourceConfig .setupDone v (setupFrame fields r.windowBits r.retryFuel n))
            X ticks (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks
              (sourceConfig (.transfer .boot 0) default (setupInputStore fields)))] ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks
        (sourceConfig (.transfer .boot 0) default (setupInputStore fields))≤
          setupBudget C A Ω T E Z n p q i₀ := by
  obtain ⟨C,hC,hsetup⟩ := setup_execution
  refine ⟨C,hC,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1 n p q i₀ B X
  obtain ⟨v,ticks,hr,hc⟩ := hsetup A Ω T E Z ha haw he he1 hz hz1 n p q i₀ default
  refine ⟨ticks,v,?_,hc⟩
  rw [setup_original_initial]
  have hr' := hr
  rw [←setup_projection] at hr'
  have h := NativeControllerAssembly.lower_classical_run program n B ticks _ _ X hr' (by simp [sourceConfig])
  simpa only [setup_projection,lowered,lowerSourceConfig] using h

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController
