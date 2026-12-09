import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerSetupResources
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialForest
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerLoopTermination
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialStorage
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationSharedDefs
import Qatlib.Papers.SpinFreeSim13.RegisterCount
open Qatlib.Papers.SpinFreeSim13.RegisterCount
open Qatlib.Concepts.SdpDuality.ConeSeparation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Uniform resources of the actual capped loop. The immutable retry cap and
the decreasing remaining counter are kept separate. The stable endpoint
width is reused after each trial, never increased by a per-trial coefficient.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.LoopResources
open Turing Matrix

open scoped Classical BigOperators

attribute [local irreducible] computedRawSchedule NativeWord.expectedOps NativeWord.expectedOutput

theorem bounded_mono (S : Store) (a b : ℕ) (hS : TrialStorage.Bounded S a) (h : a ≤ b) :
    TrialStorage.Bounded S b := fun k => (hS k).trans h

/-- A single constant controls all stable stores. In particular the post-word
snapshots use the true linear native byte theorem, not its H^12 peak. -/
theorem stable_boundaries :
    ∃ k : ℕ,0 < k ∧ ∀ (A Ω T E Z : BinaryRationalInput),
      0 < A.value → A.value < Ω.value → 0 < E.value → E.value ≤ 1 →
      0 < Z.value → Z.value < 1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n),
    let r := (computedRawSchedule A Ω T E Z).value
    let w := NativeInitialized.windowBits A Ω T E Z
    let fields := originalFields A Ω T E Z n p q i₀
    let H := TrialResources.maximalBudget A Ω T E Z n p q i₀ w
    w ≤ k*H ∧ r.retryFuel+1 ≤ k*H ∧
      TrialStorage.Bounded (setupFrame fields w r.retryFuel n) (k*H) ∧
    ∀ left : ℕ,left ≤ r.retryFuel →
      TrialStorage.Bounded (TrialForest.packBase fields w r.retryFuel left n) (k*H) ∧
    ∀ bits ∈ SamplerTree.histories w,∀ active : Bool,
      TrialStorage.Bounded (TrialForest.finalStore A Ω T E Z n p q i₀ w r.retryFuel left bits active)
        (k*H) ∧
    ∀ next : ℕ,next ≤ r.retryFuel →
      TrialStorage.Bounded (TrialBoundary.afterRemaining
        (TrialForest.packBase fields w r.retryFuel left n) bits active
        (NativeWord.expectedOutput A Ω T E Z n p q i₀ (samplerRound bits active))
        (NativeChronology.Parser.chronologicalBytes n
          (NativeWord.expectedOps A Ω T E Z n p q i₀ (samplerRound bits active))) next) (k*H) := by
  obtain ⟨kb,_hkb,hShort⟩ := SetupResources.original_short_frames
  obtain ⟨kw,_hkw,hWindow⟩ := SetupResources.window_linear
  obtain ⟨kc,_hkc,hCap⟩ := RetryResources.retry_cap_linear
  obtain ⟨ko,_hko,hIO⟩ := TrialResources.original_io_bound
  let k := kb+kw+kc+ko+2
  refine ⟨k,by dsimp only [k];omega,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1 n p q i₀
  dsimp only
  let r := (computedRawSchedule A Ω T E Z).value
  let w := NativeInitialized.windowBits A Ω T E Z
  let fields := originalFields A Ω T E Z n p q i₀
  let H := TrialResources.maximalBudget A Ω T E Z n p q i₀ w
  have hH : 1 ≤ H := (TrialResources.sampled_bounds A Ω T E Z n p q i₀ w 0
    (pow_pos (by decide : 0 < (2 : ℕ)) _)).1
  have hk : 1 ≤ k := by dsimp only [k];omega
  have h1 : 1 ≤ k*H := by nlinarith only [hH,hk]
  have hkw : kw ≤ k := by dsimp only [k];omega
  have hkc : kc ≤ k := by dsimp only [k];omega
  have hkb : kb ≤ k := by dsimp only [k];omega
  have hko : ko ≤ k := by dsimp only [k];omega
  have hw : w ≤ k*H :=
    (hWindow A Ω T E Z n p q i₀ w).trans (Nat.mul_le_mul_right H hkw)
  have hc : r.retryFuel+1 ≤ k*H :=
    (hCap A Ω T E Z n p q i₀ w).trans (Nat.mul_le_mul_right H hkc)
  have hInitial := (hShort A Ω T E Z n p q i₀ r.retryFuel le_rfl).1
  refine ⟨hw,hc,bounded_mono _ _ _ hInitial (Nat.mul_le_mul_right H hkb),?_⟩
  intro left hleft
  have hpack : TrialStorage.Bounded (TrialForest.packBase fields w r.retryFuel left n) (k*H) :=
    bounded_mono _ _ _ (hShort A Ω T E Z n p q i₀ left hleft).2.2
      (Nat.mul_le_mul_right H hkb)
  refine ⟨hpack,?_⟩
  intro bits hbits active
  have hlen := SamplerTree.history_length w bits hbits
  have hr := sampling_round_lt w bits active hlen
  have hraw0 := hIO A Ω T E Z ha haw he he1 hz hz1 n p q i₀ w (samplerRound bits active) hr
  change 1+(NativeWord.combinedInput A Ω T E Z n p q i₀ (samplerRound bits active)).length+
    (NativeWord.expectedOutput A Ω T E Z n p q i₀ (samplerRound bits active)).length ≤ ko*H at hraw0
  have hraw : (NativeWord.expectedOutput A Ω T E Z n p q i₀
      (samplerRound bits active)).length ≤ k*H := by
    have ht : (NativeWord.expectedOutput A Ω T E Z n p q i₀
        (samplerRound bits active)).length ≤ ko*H := by omega
    exact ht.trans (Nat.mul_le_mul_right H hko)
  have hchrono : (NativeChronology.Parser.chronologicalBytes n
      (NativeWord.expectedOps A Ω T E Z n p q i₀ (samplerRound bits active))).length ≤ k*H := by
    rw [TrialResources.chronological_length]
    simpa only [NativeWord.expectedOutput] using hraw
  have hround : (samplerRound bits active).bits.length ≤ k*H :=
    (TrialStorage.sampled_round_length w bits active hlen).trans hw
  have hFinal := TrialStorage.after_trial_bounded (TrialForest.packBase fields w r.retryFuel left n)
    bits active _ _ (k*H) h1 hpack hround hraw hchrono
  refine ⟨hFinal,?_⟩
  intro next hnext
  apply TrialStorage.after_remaining_bounded _ bits active _ _ next (k*H) hFinal
  change next ≤ r.retryFuel at hnext
  have hl := SetupResources.bits_length_le_value next
  omega

private theorem copy_bound (x Q : ℕ) (hQ : 1 ≤ Q) (hx : x ≤ Q) :
    (5*x+4)*(12*x+9) ≤ 189*Q^2 := by
  have hm := Nat.mul_le_mul (show 5*x+4 ≤ 9*Q by omega)
    (show 12*x+9 ≤ 21*Q by omega)
  nlinarith only [hm]

/-- Every reset, mask and sampler fee in the proved reentry assembler is
included. This lemma is applied only to genuine short endpoints. -/
theorem reentry_cubic (S : Store) (n w H k : ℕ) (hH : 1 ≤ H)
    (hn : n ≤ k*H) (hw : w ≤ k*H) (hS : TrialStorage.Bounded S (k*H)) :
    TrialReentry.reentryBudget S n w ≤ 1000000*(k+6)^3*H^3 := by
  let Q := (k+6)*H
  have hQ6 : 6 ≤ Q := by dsimp only [Q];nlinarith only [hH]
  have hQ : 1 ≤ Q := by omega
  have hnQ : n+1 ≤ Q := by dsimp only [Q];nlinarith only [hn,hH]
  have hwQ : w+1 ≤ Q := by dsimp only [Q];nlinarith only [hw,hH]
  have h23 : Q^2 ≤ Q^3 := pow_le_pow_right' hQ (by decide : 2 ≤ 3)
  have h13 : 1 ≤ Q^3 := Nat.one_le_pow 3 Q hQ
  have hClean' : trialPrefixCost S trialCleanup.length ≤ 119*Q^3 := by
    have hkQ : k*H ≤ Q := by dsimp only [Q];nlinarith
    have hprice := trial_cleanup_cost_le S Q (fun b _ => (hS b).trans hkQ)
    have hs : Q^2+3*Q+3 ≤ 7*Q^2 := by nlinarith only [hQ]
    have hh : trialPrefixCost S trialCleanup.length ≤ 119*Q^2 := by
      nlinarith only [hprice,hs]
    exact hh.trans (Nat.mul_le_mul_left 119 h23)
  let m := localPhysicalQubits n
  have hmeq : m = 2*n+3 := by dsimp only [m,localPhysicalQubits];omega
  have hm : m ≤ 2*Q := by rw [hmeq];dsimp only [Q];nlinarith only [hn,hH]
  have hmb := SetupResources.bits_length_le_value m
  have hcopy : TrialEntry.copyBudget m ≤ 756*Q^3 := by
    have h2 : 1 ≤ 2*Q := by omega
    have h := copy_bound m.bits.length (2*Q) h2 (hmb.trans hm)
    have h' : TrialEntry.copyBudget m ≤ 756*Q^2 := by
      change (5*m.bits.length+4)*(12*m.bits.length+9) ≤ 756*Q^2
      nlinarith only [h]
    exact h'.trans (Nat.mul_le_mul_left 756 h23)
  have hReset : ResetTree.budget m m.bits.length m ≤ 9600*Q^3 := by
    have hma : m+1 ≤ 3*Q := by omega
    have hinner : m.bits.length+m+2 ≤ 5*Q := by omega
    have hp := Nat.mul_le_mul (Nat.mul_le_mul_left 128 hma)
      (Nat.pow_le_pow_left hinner 2)
    change 128*(m+1)*(m.bits.length+m+2)^2 ≤ 9600*Q^3
    nlinarith only [hp]
  have hMask : 4096*(n+1)^3 ≤ 4096*Q^3 :=
    Nat.mul_le_mul_left 4096 (Nat.pow_le_pow_left hnQ 3)
  have hwb := SetupResources.bits_length_le_value w
  have hCopyW : samplerCopyBudget w ≤ 189*Q^3 :=
    (copy_bound w.bits.length Q hQ (by omega)).trans (Nat.mul_le_mul_left 189 h23)
  have hPotential : SamplerTree.potential w w.bits.length 0 ≤ 160*Q^3 := by
    have hi : w.bits.length+w+0+1 ≤ 2*Q := by omega
    have hp := Nat.mul_le_mul (Nat.mul_le_mul_left 40 hwQ)
      (Nat.pow_le_pow_left hi 2)
    change 40*(w+1)*(w.bits.length+w+0+1)^2 ≤ 160*Q^3
    nlinarith only [hp]
  have hSelect : 300*(1+w)^2 ≤ 300*Q^3 := by
    have hp := Nat.mul_le_mul_left 300 (Nat.pow_le_pow_left (show 1+w ≤ Q by omega) 2)
    exact hp.trans (Nat.mul_le_mul_left 300 h23)
  unfold TrialReentry.reentryBudget TrialReentry.resetBeginBudget TrialReentry.maskSamplingBudget
    samplingExecutionBudget
  change _ ≤ 1000000*(k+6)^3*H^3
  change trialPrefixCost S trialCleanup.length+
    (1+TrialEntry.copyBudget m+ResetTree.budget m m.bits.length m)+
    (4096*(n+1)^3+(samplerCopyBudget w+SamplerTree.potential w w.bits.length 0+4+300*(1+w)^2)) ≤ _
  calc
    _ ≤ 1000000*Q^3 := by
      omega
    _ = _ := by dsimp only [Q];ring

def decisionBudget (bound : ℕ) : ℕ :=
  110*(1+bound)^2+2*bound+3+
    finalCleanup.length*(bound^2+3*bound+3)+4

theorem decision_uniform (H k : ℕ) (hH : 1 ≤ H) :
    decisionBudget (k*H) ≤
      (110*(k+1)^2+2*k+7+finalCleanup.length*(k^2+3*k+3))*H^2 := by
  have h1 : 1 ≤ H^2 := Nat.one_le_pow 2 H hH
  have h2 : H ≤ H^2 := by nlinarith only [hH]
  have hp : 1+k*H ≤ (k+1)*H := by nlinarith only [hH]
  have hpow := Nat.mul_le_mul_left 110 (Nat.pow_le_pow_left hp 2)
  have hclear := Nat.mul_le_mul_left finalCleanup.length (TrialStorage.cleanup_quadratic H k hH)
  have hlinear := Nat.mul_le_mul_left (2*k) h2
  have hconst := Nat.mul_le_mul_left 7 h1
  unfold decisionBudget
  nlinarith only [hpow,hclear,hlinear,hconst]

def FinishedWithin {n : ℕ} (bound : ℕ) (receipt : SamplerTree.Receipt n) : Prop :=
  LoopContinuation.Finished receipt.last ∧ receipt.charge.classical ≤ bound

/-- Exact decision trajectories with a resource-bounded smaller continuation.
The last failed fine operator is retained and really halted. Positive retries
resume with THEIR OWN fuel-ticks, and no assumption pads the live checkpoint.
-/
theorem decision_finished {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (left bound restBound : ℕ) (z : FineLabel.Outcome)
    (hs : S .remaining = (left+1).bits) (ht : S .counterTemporary = [])
    (htrim : S .trim = []) (hS : TrialStorage.Bounded S bound)
    (hNext : 0 < left → ∀ (u : Local) (fuel : ℕ),restBound ≤ fuel →
      ∀ receipt ∈ HybridController.run lowered B fuel
        (samplerConfig trialEntry u (Function.update S .remaining left.bits) X),
        FinishedWithin restBound receipt) :
    ∀ fuel : ℕ,decisionBudget bound+restBound ≤ fuel →
      ∀ receipt ∈ HybridController.run lowered B fuel
        (samplerConfig (if FineLabel.accept z then terminalEntry true else .decrement .remaining .borrow)
          v S X),FinishedWithin (decisionBudget bound+restBound) receipt := by
  have hInput : (left+1).bits.length ≤ bound := by simpa only [hs] using hS .remaining
  have hpow := Nat.mul_le_mul_left 110
    (Nat.pow_le_pow_left (show 1+(left+1).bits.length ≤ 1+bound by omega) 2)
  have hterminal := (TrialStorage.real_cleanup_prices S bound hS).2
  by_cases hz : FineLabel.accept z
  · rw [if_pos hz]
    obtain ⟨ticks,u,price,_ht,hp,hRun⟩ := TrialDecision.terminal_continuation B true v S X
    intro fuel hf receipt he
    have hFuel : terminalPrefixCost S finalCleanup.length+1 ≤ fuel := by
      unfold decisionBudget at hf
      omega
    rw [hRun fuel hFuel,List.mem_singleton] at he
    subst receipt
    refine ⟨LoopContinuation.terminal_finished true u X,?_⟩
    change price+1 ≤ decisionBudget bound+restBound
    unfold decisionBudget
    omega
  · rw [if_neg hz]
    by_cases hzero : left = 0
    · subst left
      obtain ⟨ticks,u,price,_ht,hp,hRun⟩ := TrialDecision.last_failure_halt B v S X
        (1 : ℕ).bits hs ht htrim (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits 1)
      have hCleared : TrialStorage.Bounded (Function.update S .remaining []) bound :=
        TrialResources.update_lengths_le S .remaining [] bound hS (Nat.zero_le _)
      have hterm := (TrialStorage.real_cleanup_prices _ bound hCleared).2
      have hpow1 : 110*(1+(Nat.bits 1).length)^2 ≤ 110*(1+bound)^2 := by
        simpa only [Nat.zero_add] using hpow
      have hCost : TrialDecision.lastFailureCost S (1 : ℕ).bits ≤ decisionBudget bound := by
        unfold TrialDecision.lastFailureCost decisionBudget
        omega
      intro fuel hf receipt he
      rw [hRun fuel (by omega),List.mem_singleton] at he
      subst receipt
      exact ⟨LoopContinuation.terminal_finished false u X,hp.trans (by omega)⟩
    · have hpositive : 0 < left := by omega
      obtain ⟨u,ticks,price,hticks,hprice,hRun⟩ := TrialDecision.retry_continuation B v S X
        (left+1).bits left hs ht htrim (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits _) hpositive
      have hLeftBits : left.bits.length ≤ bound :=
        (NativeControllerResources.bits_length_mono (Nat.le_succ left)).trans hInput
      have hCost : TrialDecision.retryCost (left+1).bits left ≤ decisionBudget bound := by
        unfold TrialDecision.retryCost decisionBudget
        omega
      intro fuel hf receipt he
      rw [hRun fuel (by omega),List.mem_map] at he
      obtain ⟨rest,hrest,rfl⟩ := he
      have hRest := hNext hpositive u (fuel-ticks) (by omega) rest hrest
      refine ⟨hRest.1,?_⟩
      change price+rest.charge.classical ≤ decisionBudget bound+restBound
      exact Nat.add_le_add (hprice.trans hCost) hRest.2

private theorem iteration_room (stage decision total count q fuel elapsed : ℕ)
    (hparts : stage+decision ≤ total) (hf : total*(count+1)*q ≤ fuel)
    (he : elapsed ≤ stage*q) :
    stage*q ≤ fuel ∧ decision*q+total*count*q ≤ fuel-elapsed := by
  have hp := Nat.mul_le_mul_right q hparts
  have hn : total*q+total*count*q = total*(count+1)*q := by ring
  have hWhole : stage*q+decision*q+total*count*q ≤ fuel := by
    nlinarith only [hp,hf,hn]
  constructor <;> omega

private theorem iteration_price (stage decision total count q first rest allowance : ℕ)
    (hparts : stage+decision ≤ total) (hfirst : first ≤ stage*q)
    (hrest : rest ≤ allowance+total*count*q) (hallowance : allowance ≤ decision*q) :
    first+rest ≤ total*(count+1)*q := by
  have hp := Nat.mul_le_mul_right q hparts
  nlinarith only [hp,hfirst,hrest,hallowance]

/-- Uniform actual fuel and path price for every complete retry continuation.
The cap is fixed to its ORIGINAL producer value, while left is independently
bounded by it. No whole-run or termination witness is a premise. The input
store bound is an internal stable-boundary invariant, also proved here for
the original setup and all actually returned retry stores. -/
theorem dirty_loop_resources :
    ∃ (k total : ℕ),0 < k ∧ 0 < total ∧
    ∀ (A Ω T E Z : BinaryRationalInput),
      0 < A.value → A.value < Ω.value → 0 < E.value → E.value ≤ 1 →
      0 < Z.value → Z.value < 1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n)
      (B : Matrix (Reg n) (Reg n) ℂ),
    let cap := (computedRawSchedule A Ω T E Z).value.retryFuel
    let w := NativeInitialized.windowBits A Ω T E Z
    let fields := originalFields A Ω T E Z n p q i₀
    let H := TrialResources.maximalBudget A Ω T E Z n p q i₀ w
    TrialStorage.Bounded (setupFrame fields w cap n) (k*H) ∧
    ∀ (left : ℕ) (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)),
      0 < left → left ≤ cap → TrialReentry.DirtyTrial S fields w cap left n →
      TrialStorage.Bounded S (k*H) →
    ∀ fuel : ℕ,total*left*H^12 ≤ fuel →
      ∀ receipt ∈ HybridController.run lowered B fuel (samplerConfig trialEntry v S X),
        FinishedWithin (total*left*H^12) receipt := by
  obtain ⟨k,hk,hStable⟩ := stable_boundaries
  obtain ⟨D,_hD,hTrial⟩ := TrialForest.trial_forest_execution
  let stage := 1000000*(k+6)^3+D
  let decision := 110*(k+1)^2+2*k+7+finalCleanup.length*(k^2+3*k+3)
  let total := stage+decision+1
  refine ⟨k,total,hk,by dsimp only [total];omega,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1 n p q i₀ B
  dsimp only
  let cap := (computedRawSchedule A Ω T E Z).value.retryFuel
  let w := NativeInitialized.windowBits A Ω T E Z
  let fields := originalFields A Ω T E Z n p q i₀
  let H := TrialResources.maximalBudget A Ω T E Z n p q i₀ w
  obtain ⟨hw,_hCap,hInitial,hBoundary⟩ := hStable A Ω T E Z ha haw he he1 hz hz1 n p q i₀
  have hH : 1 ≤ H := (TrialResources.sampled_bounds A Ω T E Z n p q i₀ w 0
    (pow_pos (by decide : 0 < (2 : ℕ)) _)).1
  have hn0 : n ≤ H := (TrialResources.sampled_bounds A Ω T E Z n p q i₀ w 0
    (pow_pos (by decide : 0 < (2 : ℕ)) _)).2.2.2
  have hn : n ≤ k*H := hn0.trans (by nlinarith only [hk])
  have h312 : H^3 ≤ H^12 := pow_le_pow_right' hH (by decide : 3 ≤ 12)
  have h212 : H^2 ≤ H^12 := pow_le_pow_right' hH (by decide : 2 ≤ 12)
  have hParts : stage+decision ≤ total := by dsimp only [total];omega
  have hDecision : decisionBudget (k*H) ≤ decision*H^12 :=
    (decision_uniform H k hH).trans (Nat.mul_le_mul_left decision h212)
  obtain ⟨e,hTrial⟩ := hTrial n
  refine ⟨hInitial,?_⟩
  intro count
  induction count using Nat.strong_induction_on with
  | h count ih =>
    intro v S X hpositive hcap hDirty hBound fuel hf receipt hreceipt
    obtain ⟨left,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpositive)
    have hReentry : TrialReentry.reentryBudget S n w ≤ 1000000*(k+6)^3*H^12 :=
      (reentry_cubic S n w H k hH hn hw hBound).trans (Nat.mul_le_mul_left _ h312)
    have hStage : TrialReentry.reentryBudget S n w+D*H^12 ≤ stage*H^12 := by
      dsimp only [stage]
      nlinarith only [hReentry]
    obtain ⟨initialU,initialPaths,wordU,wordPaths,_hInitialGood,hGood,hRun⟩ :=
      hTrial A Ω T E Z ha haw he he1 hz hz1 p q i₀ B cap (left+1) v S X hDirty
    have hStageFuel : TrialReentry.reentryBudget S n w+D*H^12 ≤ fuel :=
      hStage.trans (iteration_room stage decision total left (H^12) fuel 0 hParts hf
        (Nat.zero_le _)).1
    rw [hRun fuel hStageFuel] at hreceipt
    simp only [List.mem_flatMap,HybridController.Frontier.resume,List.mem_map] at hreceipt
    obtain ⟨resetBits,hreset,bits,hbits,active,_hactive,z,_hz,rest,hrest,rfl⟩ := hreceipt
    obtain ⟨b,rfl⟩ := TrialInitialization.history_register (localPhysicalQubits n) resetBits hreset
    let path := HybridController.Frontier.appendLeaf (initialPaths (List.ofFn b) bits active)
      (wordPaths (List.ofFn b) bits active z)
    have hg := (hGood b bits hbits active z).2
    have hElapsed : path.elapsed ≤ stage*H^12 := hg.elapsed_le.trans hStage
    have hPrice : path.receipt.charge.classical ≤ stage*H^12 := hg.classical_le.trans hStage
    have hRoom := (iteration_room stage decision total left (H^12) fuel path.elapsed
      hParts hf hElapsed).2
    let P := TrialForest.packBase fields w cap (left+1) n
    let r := samplerRound bits active
    let raw := NativeWord.expectedOutput A Ω T E Z n p q i₀ r
    let chronological := NativeChronology.Parser.chronologicalBytes n
      (NativeWord.expectedOps A Ω T E Z n p q i₀ r)
    let after := TrialBoundary.afterTrial P bits active raw chronological
    let Y := (1/(2:ℂ)^(w+1)) • NativeInitialized.initializedBranch
      A Ω T E Z n p q i₀ B r (e b) z X
    have hP : TrialReentry.DirtyTrial P fields w cap (left+1) n :=
      TrialForest.pack_base_protected fields w cap (left+1) n
    have hFresh := TrialForest.pack_base_fresh fields w cap (left+1) n
    have hCounter : after .counterTemporary = [] :=
      (TrialBoundary.protected_outside P bits active raw chronological hFresh .counterTemporary
        (by decide)).trans (hP .counterTemporary (by decide))
    have hTrim : after .trim = [] :=
      (TrialBoundary.trim_preserved P bits active raw chronological).trans (show P .trim = [] from rfl)
    have hCount : after .remaining = (left+1).bits :=
      (TrialBoundary.remaining_preserved P bits active raw chronological hFresh).trans
        ((hP .remaining (by decide)).trans (TrialReentry.retry_remaining fields w cap (left+1) n))
    have hAfter : TrialStorage.Bounded after (k*H) := (hBoundary (left+1) hcap).2 bits hbits active |>.1
    have hNextBound : TrialStorage.Bounded (Function.update after .remaining left.bits) (k*H) :=
      ((hBoundary (left+1) hcap).2 bits hbits active).2 left (by omega)
    have hNextDirty : TrialReentry.DirtyTrial (Function.update after .remaining left.bits)
        fields w cap left n :=
      TrialBoundary.dirty_trial P bits active raw chronological fields w cap (left+1) left n hFresh hP
    have hDecisionRun := decision_finished B
      (Readout.finalLocal (wordU (List.ofFn b) bits active) z) after Y
      left (k*H) (total*left*H^12) z hCount hCounter hTrim hAfter
      (fun hleft u restFuel hRestFuel restReceipt hRest =>
        ih left (Nat.lt_succ_self left) u _ Y hleft (by omega) hNextDirty hNextBound
          restFuel hRestFuel restReceipt hRest)
    change rest ∈ HybridController.run lowered B (fuel-path.elapsed) path.receipt.last at hrest
    rw [hg.last_eq] at hrest
    have hRest := hDecisionRun (fuel-path.elapsed)
      ((Nat.add_le_add_right hDecision _).trans hRoom) rest hrest
    refine ⟨hRest.1,?_⟩
    change path.receipt.charge.classical+rest.charge.classical ≤ total*(left+1)*H^12
    exact iteration_price stage decision total left (H^12) _ _ (decisionBudget (k*H))
      hParts hPrice hRest.2 hDecision

private theorem original_budget_arithmetic (setup trial cap H : ℕ) (hH : 1 ≤ H) :
    setup*H^3+1+trial*cap*H^12 ≤ (setup+1)*H^3+trial*(cap+1)*H^12 := by
  have h1 : 1 ≤ H^3 := Nat.one_le_pow 3 H hH
  have ht : trial*cap*H^12 ≤ trial*(cap+1)*H^12 :=
    Nat.mul_le_mul_right (H^12) (Nat.mul_le_mul_left trial (Nat.le_succ cap))
  calc
    _ ≤ setup*H^3+H^3+trial*(cap+1)*H^12 :=
      Nat.add_le_add (Nat.add_le_add_left h1 _) ht
    _ = _ := by ring

/-- The full raw-input controller, not merely a prepared retry state. The
actual five-field setup, setupDone note, every failed retry and the terminal
all-bank cleanup are charged on one run. The bound is worst-path, without any
independence assumption between trial cost and quantum acceptance. -/
theorem original_pathwise_resources :
    ∃ (setupC trialC : ℕ),0 < setupC ∧ 0 < trialC ∧
    ∀ (A Ω T E Z : BinaryRationalInput),
      0 < A.value → A.value < Ω.value → 0 < E.value → E.value ≤ 1 →
      0 < Z.value → Z.value < 1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n)
      (B : Matrix (Reg n) (Reg n) ℂ) (X : Operator (HybridController.Dimension n)),
    let cap := (computedRawSchedule A Ω T E Z).value.retryFuel
    let H := TrialResources.maximalBudget A Ω T E Z n p q i₀
      (NativeInitialized.windowBits A Ω T E Z)
    let budget := setupC*H^3+trialC*(cap+1)*H^12
    ∀ fuel : ℕ,budget ≤ fuel →
      ∀ receipt ∈ HybridController.run lowered B fuel
        (HybridController.initial lowered (HybridController.inputBits A Ω T E Z n p q i₀) n X),
        FinishedWithin budget receipt := by
  obtain ⟨C,_hC,hSetup⟩ := setup_execution
  obtain ⟨K,_hK,hSetupCost⟩ := SetupResources.setup_cost_uniform C
  obtain ⟨k,total,_hk,hTotal,hLoop⟩ := dirty_loop_resources
  refine ⟨K+1,total,by omega,hTotal,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1 n p q i₀ B X
  dsimp only
  let cap := (computedRawSchedule A Ω T E Z).value.retryFuel
  let w := NativeInitialized.windowBits A Ω T E Z
  let H := TrialResources.maximalBudget A Ω T E Z n p q i₀ w
  let fields := originalFields A Ω T E Z n p q i₀
  let S := setupFrame fields w cap n
  let budget := (K+1)*H^3+total*(cap+1)*H^12
  have hH : 1 ≤ H := (TrialResources.sampled_bounds A Ω T E Z n p q i₀ w 0
    (pow_pos (by decide : 0 < (2 : ℕ)) _)).1
  obtain ⟨v,ticks,hSource,hClock⟩ := hSetup A Ω T E Z ha haw he he1 hz hz1 n p q i₀ default
  let price := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks
    (sourceConfig (.transfer .boot 0) default (setupInputStore fields))
  have hPrice : price ≤ K*H^3 :=
    hClock.trans (hSetupCost A Ω T E Z ha haw n p q i₀)
  have hTicks : ticks ≤ price := sampler_ticks_le_clock ticks _ _ hSource
  have hRun : HybridController.run lowered B ticks
      (HybridController.initial lowered (HybridController.inputBits A Ω T E Z n p q i₀) n X) =
      [HybridController.classicalReceipt (lowerSourceConfig .setupDone v S) X ticks price] := by
    rw [setup_original_initial]
    exact sampler_classical_exact B ticks (.transfer .boot 0) .setupDone default v
      (setupInputStore fields) S X hSource
  obtain ⟨hBound,hLoopRun⟩ := hLoop A Ω T E Z ha haw he he1 hz hz1 n p q i₀ B
  have hFrame : TrialReentry.retryFrame fields w cap cap n = S := by
    unfold TrialReentry.retryFrame
    exact Function.update_eq_self _ _
  have hDirty : TrialReentry.DirtyTrial S fields w cap cap n := by
    intro bank _
    rw [hFrame]
  have hCapPos : 0 < cap := ReferenceLaw.original_cap_pos A Ω T E Z hz hz1
  have hBudget : K*H^3+1+total*cap*H^12 ≤ budget := original_budget_arithmetic K total cap H hH
  intro fuel hf receipt hreceipt
  change budget ≤ fuel at hf
  have hSetupFuel : ticks ≤ fuel := by omega
  rw [show fuel = ticks+(fuel-ticks) by omega,HybridController.run_add,hRun] at hreceipt
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_map] at hreceipt
  obtain ⟨afterSetup,hAfterSetup,rfl⟩ := hreceipt
  have hNoteFuel : 1 ≤ fuel-ticks := by omega
  change afterSetup ∈ HybridController.run lowered B (fuel-ticks) (samplerConfig .setupDone v S X)
    at hAfterSetup
  rw [show fuel-ticks = 1+((fuel-ticks)-1) by omega,
    HybridController.run_add,setup_done_note] at hAfterSetup
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_map] at hAfterSetup
  obtain ⟨rest,hRest,rfl⟩ := hAfterSetup
  have hLoopFuel : total*cap*H^12 ≤ (fuel-ticks)-1 := by omega
  have hg := hLoopRun cap v S X hCapPos le_rfl hDirty hBound ((fuel-ticks)-1) hLoopFuel rest hRest
  have hgPrice : rest.charge.classical ≤ total*cap*H^12 := hg.2
  refine ⟨hg.1,?_⟩
  change price+(1+rest.charge.classical) ≤ budget
  omega

private theorem initial_storage {pc bankCount n : ℕ} (P : HybridController.Program pc bankCount)
    (bits : Bits) (X : Operator (HybridController.Dimension n)) :
    HybridController.storedBits (HybridController.initial P bits n X).classical = bits.length := by
  classical
  unfold HybridController.storedBits HybridController.initial
  rw [Finset.sum_eq_single P.input]
  · simp
  · intro b _hb hne
    simp [Function.update_of_ne hne]
  · simp

/-- Uniform H^16 actual fuel, true terminal configurations with all banks
empty, worst-path classical price, and every actual prefix's stored bits.
This is a resource/termination result, not the remaining reference-law,
event-legality or paid-dataflow components of the whole G110 specification.
-/
theorem original_uniform_resources :
    ∃ C : ℕ,0 < C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
      0 < A.value → A.value < Ω.value → 0 < E.value → E.value ≤ 1 →
      0 < Z.value → Z.value < 1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n)
      (B : Matrix (Reg n) (Reg n) ℂ) (X : Operator (HybridController.Dimension n)),
    let H := TrialResources.maximalBudget A Ω T E Z n p q i₀
      (NativeInitialized.windowBits A Ω T E Z)
    let first := HybridController.initial lowered (HybridController.inputBits A Ω T E Z n p q i₀) n X
    (∀ receipt ∈ HybridController.run lowered B (C*H^16) first,
      LoopContinuation.Finished receipt.last ∧ receipt.charge.classical ≤ C*H^16) ∧
    ∀ j ≤ C*H^16,∀ receipt ∈ HybridController.run lowered B j first,
      HybridController.storedBits receipt.last.classical ≤ C*H^16 := by
  obtain ⟨setupC,trialC,_hSetupC,_hTrialC,hRun⟩ := original_pathwise_resources
  obtain ⟨C,hC,hBound⟩ := RetryResources.original_capped_cost_uniform setupC trialC
  obtain ⟨Ko,_hKo,hIO⟩ := SetupResources.setup_io_linear
  refine ⟨C+1,by omega,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1 n p q i₀ B X
  dsimp only
  let H := TrialResources.maximalBudget A Ω T E Z n p q i₀
    (NativeInitialized.windowBits A Ω T E Z)
  let first := HybridController.initial lowered (HybridController.inputBits A Ω T E Z n p q i₀) n X
  let cap := (computedRawSchedule A Ω T E Z).value.retryFuel
  let budget := setupC*H^3+trialC*(cap+1)*H^12
  have hH : 1 ≤ H := (TrialResources.sampled_bounds A Ω T E Z n p q i₀
    (NativeInitialized.windowBits A Ω T E Z) 0 (pow_pos (by decide : 0 < (2 : ℕ)) _)).1
  have hCap : budget ≤ C*H^16 := hBound A Ω T E Z n p q i₀ (NativeInitialized.windowBits A Ω T E Z)
  have hFuel : budget ≤ (C+1)*H^16 := hCap.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hPaths : ∀ receipt ∈ HybridController.run lowered B ((C+1)*H^16) first,
      FinishedWithin budget receipt :=
    hRun A Ω T E Z ha haw he he1 hz hz1 n p q i₀ B X ((C+1)*H^16) hFuel
  have hPaid : ∀ receipt ∈ HybridController.run lowered B ((C+1)*H^16) first,
      receipt.charge.classical ≤ C*H^16 := fun receipt hr => (hPaths receipt hr).2.trans hCap
  have hEntry : HybridController.storedBits first.classical ≤ H := by
    change HybridController.storedBits (HybridController.initial lowered
      (HybridController.inputBits A Ω T E Z n p q i₀) n X).classical ≤ H
    rw [initial_storage]
    rw [←fields_stream_input]
    exact (hIO A Ω T E Z ha haw n p q i₀ (NativeInitialized.windowBits A Ω T E Z)).1
  constructor
  · intro receipt hr
    exact ⟨(hPaths receipt hr).1,(hPaid receipt hr).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
  · have hp := HybridController.Space.all_prefix_storage_le lowered B ((C+1)*H^16)
      (C*H^16) first hPaid
    have h116 : H ≤ H^16 := Nat.le_pow (by decide : 0 < 16)
    intro j hj receipt hr
    exact (hp j hj receipt hr).trans (by nlinarith only [hEntry,h116])

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.LoopResources
