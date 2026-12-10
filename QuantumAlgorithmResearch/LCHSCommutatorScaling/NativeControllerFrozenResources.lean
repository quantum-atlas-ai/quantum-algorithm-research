import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerLoopResources
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! Resources at the exact larger fuel frozen in G110. The whole-prefix
bound is proved at that larger fuel, using completed real runs and the
same pathwise price bound. No short-fuel prefix theorem is substituted. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.FrozenResources
open Turing Matrix

open scoped Classical BigOperators
attribute [local irreducible] computedRawSchedule NativeWord.expectedOps NativeWord.expectedOutput

theorem original_frozen_resources :
    ∃ C : ℕ,0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
      0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
      0<Z.value → Z.value<1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n)
      (B : Matrix (Reg n) (Reg n) ℂ) (X : Operator (HybridController.Dimension n)),
    let cap := (computedRawSchedule A Ω T E Z).value.retryFuel
    let H := TrialResources.maximalBudget A Ω T E Z n p q i₀
      (NativeInitialized.windowBits A Ω T E Z)
    let fuel := C*(cap+1)*H^16
    let first := HybridController.initial lowered (HybridController.inputBits A Ω T E Z n p q i₀) n X
    (∀ e∈HybridController.run lowered B fuel first,
      LoopContinuation.Finished e.last ∧ e.charge.classical≤C*H^16) ∧
    ∀ j≤fuel,∀ e∈HybridController.run lowered B j first,
      HybridController.storedBits e.last.classical≤C*H^16 := by
  obtain ⟨setupC,trialC,_hSetup,_hTrial,hRun⟩ := LoopResources.original_pathwise_resources
  obtain ⟨K,_hK,hBound⟩ := RetryResources.original_capped_cost_uniform setupC trialC
  obtain ⟨Ko,_hKo,hIO⟩ := SetupResources.setup_io_linear
  refine ⟨K+1,by omega,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1 n p q i₀ B X
  dsimp only
  let cap := (computedRawSchedule A Ω T E Z).value.retryFuel
  let w := NativeInitialized.windowBits A Ω T E Z
  let H := TrialResources.maximalBudget A Ω T E Z n p q i₀ w
  let first := HybridController.initial lowered (HybridController.inputBits A Ω T E Z n p q i₀) n X
  let fuel := (K+1)*(cap+1)*H^16
  let budget := setupC*H^3+trialC*(cap+1)*H^12
  have hH : 1≤H := (TrialResources.sampled_bounds A Ω T E Z n p q i₀ w 0
    (pow_pos (by decide : 0<(2:ℕ)) _)).1
  have hCap : budget≤K*H^16 := hBound A Ω T E Z n p q i₀ w
  have hKcap : K≤(K+1)*(cap+1) := by
    calc
      K≤K+1 := Nat.le_succ _
      _≤(K+1)*(cap+1) := by
        rw [Nat.mul_add,Nat.mul_one]
        omega
  have hFuel : budget≤fuel := hCap.trans (Nat.mul_le_mul_right _ hKcap)
  have hPaths : ∀ e∈HybridController.run lowered B fuel first,
      LoopResources.FinishedWithin budget e :=
    hRun A Ω T E Z ha haw he he1 hz hz1 n p q i₀ B X fuel hFuel
  have hPaid : ∀ e∈HybridController.run lowered B fuel first,
      e.charge.classical≤K*H^16 := fun e he => (hPaths e he).2.trans hCap
  have hEntry : HybridController.storedBits first.classical≤H := by
    change HybridController.storedBits (HybridController.initial lowered
      (HybridController.inputBits A Ω T E Z n p q i₀) n X).classical≤H
    have hInitial : HybridController.storedBits (HybridController.initial lowered
        (HybridController.inputBits A Ω T E Z n p q i₀) n X).classical=
        (HybridController.inputBits A Ω T E Z n p q i₀).length := by
      unfold HybridController.storedBits HybridController.initial
      rw [Finset.sum_eq_single lowered.input]
      · simp
      · intro b _hb hne
        simp [Function.update_of_ne hne]
      · simp
    rw [hInitial,←fields_stream_input]
    exact (hIO A Ω T E Z ha haw n p q i₀ w).1
  constructor
  · intro e he
    exact ⟨(hPaths e he).1,(hPaid e he).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
  · have hp := HybridController.Space.all_prefix_storage_le lowered B fuel (K*H^16) first hPaid
    have h116 : H≤H^16 := Nat.le_pow (by decide : 0<16)
    intro j hj e he
    exact (hp j hj e he).trans (by nlinarith only [hEntry,h116])

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.FrozenResources
