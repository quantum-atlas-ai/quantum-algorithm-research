import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralLazyAndRefreshCouplingBridge
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! Strict regression tests for `GeneralLazyAndRefreshCouplingBridge`:
literal type restatements for `twoWaySource`, `twoWayLaw`, `reshuffled_twoWaySource`,
`completelyPositive_twoWaySource`, `weightedLift_twoWaySource`, `survival_one_twoWaySource`,
`twoWaySource_doeblin_one_step_le`, `twoWaySource_doeblin_quantitative_step_complexity`,
`identitySource`, `identityLaw`, `identityGrandRep`, `identitySource_completelyPositive`,
`survival_identitySource`, `weightedLift_identitySource`, `lazySource`, `lazyLaw`,
`weightedLift_lazySource`, `completelyPositive_lazySource`, `survival_one_lazySource_of_ne`,
`lazySource_doeblin_one_step_le`, `lazySource_quantitative_step_complexity`,
`refreshSource`, `refreshLaw`, `completelyPositive_refreshSource`,
`survival_one_refreshSource`, `survival_one_refreshSource_le`,
`survival_refreshSource_le_pow`, `survival_refreshSource_eq_pow_of_no_coalescence`, and
`refreshSource_quantitative_step_complexity`, concrete `Fin 3` evaluations on
`lazySource swapSource3` and `refreshSource swapSource3 swapLaw3`, and `#check` /
`#print axioms` audits. -/
set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearchTests.CouplingCPLazyAndRefreshBridgeRegression

open Matrix
open scoped BigOperators ComplexOrder

open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralLazyAndRefreshCouplingBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ## 1. Literal Type Restatements (Part 1: `twoWaySource` & `twoWayLaw`) -/

example (S₀ S₁ : CouplingSource Ω) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    reshuffled (twoWaySource S₀ S₁ α hα0 hα1) =
      ((1 - α : ℝ) : ℂ) • reshuffled S₀ + (α : ℂ) • reshuffled S₁ :=
  reshuffled_twoWaySource S₀ S₁ α hα0 hα1

example {n : ℕ} (S₀ S₁ : CouplingSource (Fin n)) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (hCP₀ : CompletelyPositive (weightedMap S₀ π₀))
    (hCP₁ : CompletelyPositive (weightedMap S₁ π₁)) :
    CompletelyPositive
      (weightedMap (twoWaySource S₀ S₁ α hα0 hα1) (twoWayLaw S₀ S₁ α hα0 hα1 π₀ π₁ hprob)) :=
  completelyPositive_twoWaySource S₀ S₁ α hα0 hα1 π₀ π₁ hprob hCP₀ hCP₁

example (S₀ S₁ : CouplingSource Ω) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (A : Matrix Ω Ω ℂ) :
    weightedLift (twoWaySource S₀ S₁ α hα0 hα1) (twoWayLaw S₀ S₁ α hα0 hα1 π₀ π₁ hprob) A =
      ((1 - α : ℝ) : ℂ) • weightedLift S₀ π₀ A + (α : ℂ) • weightedLift S₁ π₁ A :=
  weightedLift_twoWaySource S₀ S₁ α hα0 hα1 π₀ π₁ hprob A

example (S₀ S₁ : CouplingSource Ω) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x y : Ω) :
    SourcePair.survival (twoWaySource S₀ S₁ α hα0 hα1) 1 x y =
      (1 - α) * SourcePair.survival S₀ 1 x y + α * SourcePair.survival S₁ 1 x y :=
  survival_one_twoWaySource S₀ S₁ α hα0 hα1 x y

example (S₀ S₁ : CouplingSource Ω) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {γ : ℝ} (hstep₁ : ∀ x y : Ω, x ≠ y → SourcePair.survival S₁ 1 x y ≤ 1 - γ)
    (x y : Ω) (hxy : x ≠ y) :
    SourcePair.survival (twoWaySource S₀ S₁ α hα0 hα1) 1 x y ≤ 1 - α * γ :=
  twoWaySource_doeblin_one_step_le S₀ S₁ α hα0 hα1 hstep₁ x y hxy

example {n : ℕ} (S₀ S₁ : CouplingSource (Fin n)) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (hCP₀ : CompletelyPositive (weightedMap S₀ π₀))
    (hCP₁ : CompletelyPositive (weightedMap S₁ π₁))
    {γ C_dom : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hstep₁ : ∀ x y : Fin n, x ≠ y → SourcePair.survival S₁ 1 x y ≤ 1 - γ)
    {N_ε B_c : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * (α * γ))
    (hC0 : 0 ≤ C_dom) (hCB : C_dom ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ C_dom * π₀.prob x) :
    let S_α := twoWaySource S₀ S₁ α hα0 hα1
    let π_α := twoWayLaw S₀ S₁ α hα0 hα1 π₀ π₁ hprob
    CompletelyPositive (weightedMap S_α π_α) ∧
    (∀ x y : Fin n, x ≠ y → SourcePair.survival S_α 1 x y ≤ 1 - α * γ) ∧
    (∀ (K : ℕ) (A : Operator n), A.PosSemidef → Matrix.trace A = 1 →
      Matrix.traceNorm
          (((weightedLift S_α π_α)^[quantitativeMixingSteps N_ε B_c K]) A -
            sourceTarget π₀) / 2 ≤
        (1 / 2 : ℝ) ^ K ∧
      Matrix.traceNorm
          (((weightedLift S_α π_α)^[quantitativeMixingSteps N_ε B_c (K + 1)]) A -
            sourceTarget π₀) / 2 ≤
        (1 / 2 : ℝ) ^ (K + 1)) :=
  twoWaySource_doeblin_quantitative_step_complexity
    S₀ S₁ α hα0 hα1 π₀ π₁ hprob hCP₀ hCP₁ hγ0 hγ1 hstep₁ hN hC0 hCB hmass

/-! ## 2. Literal Type Restatements (Part 2: `identitySource` & `lazySource`) -/

example {n : ℕ} (π : StationaryLaw (identitySource (Fin n))) :
    CompletelyPositive (weightedMap (identitySource (Fin n)) π) :=
  identitySource_completelyPositive π

example (t : ℕ) (x y : Ω) :
    SourcePair.survival (identitySource Ω) t x y = if x = y then 0 else 1 :=
  survival_identitySource t x y

example (π : StationaryLaw (identitySource Ω)) (A : Matrix Ω Ω ℂ) :
    weightedLift (identitySource Ω) π A = A :=
  weightedLift_identitySource π A

example (S : CouplingSource Ω) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π : StationaryLaw S) (A : Matrix Ω Ω ℂ) :
    weightedLift (lazySource S α hα0 hα1) (lazyLaw S α hα0 hα1 π) A =
      ((1 - α : ℝ) : ℂ) • A + (α : ℂ) • weightedLift S π A :=
  weightedLift_lazySource S α hα0 hα1 π A

example {n : ℕ} (S : CouplingSource (Fin n)) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π : StationaryLaw S) (hCP : CompletelyPositive (weightedMap S π)) :
    CompletelyPositive (weightedMap (lazySource S α hα0 hα1) (lazyLaw S α hα0 hα1 π)) :=
  completelyPositive_lazySource S α hα0 hα1 π hCP

example (S : CouplingSource Ω) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {x y : Ω} (hxy : x ≠ y) :
    SourcePair.survival (lazySource S α hα0 hα1) 1 x y =
      (1 - α) + α * SourcePair.survival S 1 x y :=
  survival_one_lazySource_of_ne S α hα0 hα1 hxy

example {n : ℕ} (S : CouplingSource (Fin n)) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π : StationaryLaw S) (hCP : CompletelyPositive (weightedMap S π))
    {γ C_dom : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hstep : ∀ x y : Fin n, x ≠ y → SourcePair.survival S 1 x y ≤ 1 - γ)
    {N_ε B_c : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * (α * γ))
    (hC0 : 0 ≤ C_dom) (hCB : C_dom ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x) :
    let S_lazy := lazySource S α hα0 hα1
    let π_lazy := lazyLaw S α hα0 hα1 π
    CompletelyPositive (weightedMap S_lazy π_lazy) ∧
    (∀ x y : Fin n, x ≠ y → SourcePair.survival S_lazy 1 x y ≤ 1 - α * γ) ∧
    (∀ (K : ℕ) (A : Operator n), A.PosSemidef → Matrix.trace A = 1 →
      Matrix.traceNorm
          (((weightedLift S_lazy π_lazy)^[quantitativeMixingSteps N_ε B_c K]) A -
            sourceTarget π) / 2 ≤
        (1 / 2 : ℝ) ^ K ∧
      Matrix.traceNorm
          (((weightedLift S_lazy π_lazy)^[quantitativeMixingSteps N_ε B_c (K + 1)]) A -
            sourceTarget π) / 2 ≤
        (1 / 2 : ℝ) ^ (K + 1)) :=
  lazySource_quantitative_step_complexity
    S α hα0 hα1 π hCP hγ0 hγ1 hstep hN hC0 hCB hmass

/-! ## 3. Literal Type Restatements (Part 3: `refreshSource` & `refreshLaw`) -/

example {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hCP : CompletelyPositive (weightedMap S π)) :
    CompletelyPositive (weightedMap (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1)) :=
  completelyPositive_refreshSource S π α hα0 hα1 hCP

example (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x y : Ω) :
    SourcePair.survival (refreshSource S π α hα0 hα1) 1 x y =
      (1 - α) * SourcePair.survival S 1 x y :=
  survival_one_refreshSource S π α hα0 hα1 x y

example (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x y : Ω) :
    SourcePair.survival (refreshSource S π α hα0 hα1) 1 x y ≤ 1 - α :=
  survival_one_refreshSource_le S π α hα0 hα1 x y

example (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ) (x y : Ω) :
    SourcePair.survival (refreshSource S π α hα0 hα1) t x y ≤
      if x = y then 0 else (1 - α) ^ t :=
  survival_refreshSource_le_pow S π α hα0 hα1 t x y

example (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hno : ∀ a x y : Ω, x ≠ y → S.coupling a a x y = 0)
    (t : ℕ) (x y : Ω) :
    SourcePair.survival (refreshSource S π α hα0 hα1) t x y =
      if x = y then 0 else (1 - α) ^ t :=
  survival_refreshSource_eq_pow_of_no_coalescence S π α hα0 hα1 hno t x y

example {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hCP : CompletelyPositive (weightedMap S π))
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {N_ε B_c : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * α)
    {C_dom : ℝ} (hC0 : 0 ≤ C_dom) (hCB : C_dom ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x) :
    let S_ref := refreshSource S π α hα0 hα1
    let π_ref := refreshLaw S π α hα0 hα1
    CompletelyPositive (weightedMap S_ref π_ref) ∧
    (∀ x y : Fin n, x ≠ y → SourcePair.survival S_ref 1 x y ≤ 1 - α) ∧
    (∀ (K : ℕ) (A : Operator n), A.PosSemidef → Matrix.trace A = 1 →
      Matrix.traceNorm
          (((weightedLift S_ref π_ref)^[quantitativeMixingSteps N_ε B_c K]) A -
            sourceTarget π) / 2 ≤
        (1 / 2 : ℝ) ^ K ∧
      Matrix.traceNorm
          (((weightedLift S_ref π_ref)^[quantitativeMixingSteps N_ε B_c (K + 1)]) A -
            sourceTarget π) / 2 ≤
        (1 / 2 : ℝ) ^ (K + 1)) :=
  refreshSource_quantitative_step_complexity S π hCP α hα0 hα1 hN hC0 hCB hmass

/-! ## 4. Namespace Re-Export Checks -/

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.twoWaySource =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.General.twoWaySource := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.lazySource =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.General.lazySource := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.refreshSource =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.General.refreshSource := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.refreshSource_quantitative_step_complexity =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.General.refreshSource_quantitative_step_complexity := rfl

/-! ## 5. Concrete `Fin 3` Evaluations on `lazySource swapSource3` & `refreshSource swapSource3` -/

/-- On `Fin 3`, `lazySource swapSource3 α` is completely positive and has step-1 survival `1`
for all `x ≠ y`, whereas `refreshSource swapSource3 swapLaw3 α` is completely positive and
has exact `t`-step survival `if x = y then 0 else (1 - α) ^ t`. -/
example (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ) (x y : Fin 3) :
    CompletelyPositive
      (weightedMap (lazySource swapSource3 α hα0 hα1)
        (lazyLaw swapSource3 α hα0 hα1 swapLaw3)) ∧
    CompletelyPositive
      (weightedMap (refreshSource swapSource3 swapLaw3 α hα0 hα1)
        (refreshLaw swapSource3 swapLaw3 α hα0 hα1)) ∧
    (x ≠ y → SourcePair.survival (lazySource swapSource3 α hα0 hα1) 1 x y = 1) ∧
    SourcePair.survival (refreshSource swapSource3 swapLaw3 α hα0 hα1) t x y =
      if x = y then 0 else (1 - α) ^ t := by
  refine ⟨completelyPositive_lazySource swapSource3 α hα0 hα1 swapLaw3 swapSource3_completelyPositive,
    completelyPositive_refreshSource swapSource3 swapLaw3 α hα0 hα1 swapSource3_completelyPositive,
    fun hxy => ?_,
    survival_refreshSource_eq_pow_of_no_coalescence
      swapSource3 swapLaw3 α hα0 hα1 swapSource3_no_coalescence t x y⟩
  rw [survival_one_lazySource_of_ne swapSource3 α hα0 hα1 hxy,
    survival_swapSource3 1 x y, ite_eq_right hxy]
  ring

/-- Concrete quantitative step-complexity check for `refreshSource swapSource3 swapLaw3`
at `α = 1 / 4`, `N_ε = 4`, `B_c = 2`, `K = 3` (`quantitativeMixingSteps 4 2 3 = 32`). -/
example (A : Operator 3) (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    Matrix.traceNorm
        (((weightedLift
            (refreshSource swapSource3 swapLaw3 (1 / 4 : ℝ) (by norm_num) (by norm_num))
            (refreshLaw swapSource3 swapLaw3 (1 / 4 : ℝ) (by norm_num) (by norm_num)))^[32]) A -
          sourceTarget swapLaw3) / 2 ≤
      (1 / 2 : ℝ) ^ 3 := by
  have h := refreshSource_quantitative_step_complexity
    swapSource3 swapLaw3 swapSource3_completelyPositive
    (1 / 4 : ℝ) (by norm_num) (by norm_num)
    (N_ε := 4) (B_c := 2) (by norm_num)
    (C_dom := 3) (by norm_num) (by norm_num)
    (fun _ => by norm_num [swapLaw3])
  exact (h.2.2 3 A hA htr).1

/-! ## 6. `#check` & `#print axioms` Audit -/

#check @twoWaySource
#check @twoWayLaw
#check @twoWayLaw_sourceTarget
#check @twoWayLaw_diagonalTarget
#check @reshuffled_twoWaySource
#check @reshuffled_twoWaySource_posSemidef
#check @completelyPositive_twoWaySource
#check @weightedLift_twoWaySource
#check @survival_one_twoWaySource
#check @twoWaySource_doeblin_one_step_le
#check @twoWaySource_doeblin_quantitative_step_complexity
#check @identitySource
#check @identityLaw
#check @identityGrandRep
#check @identitySource_completelyPositive
#check @identitySource_no_coalescence
#check @survival_identitySource
#check @weightedLift_identitySource
#check @lazySource
#check @lazyLaw
#check @weightedLift_lazySource
#check @completelyPositive_lazySource
#check @survival_one_lazySource_of_ne
#check @lazySource_doeblin_one_step_le
#check @lazySource_quantitative_step_complexity
#check @refreshSource
#check @refreshLaw
#check @completelyPositive_refreshSource
#check @survival_one_refreshSource
#check @survival_one_refreshSource_le
#check @survival_refreshSource_le_pow
#check @survival_refreshSource_eq_pow_of_no_coalescence
#check @refreshSource_quantitative_step_complexity

#print axioms twoWaySource
#print axioms twoWayLaw
#print axioms reshuffled_twoWaySource
#print axioms reshuffled_twoWaySource_posSemidef
#print axioms completelyPositive_twoWaySource
#print axioms weightedLift_twoWaySource
#print axioms survival_one_twoWaySource
#print axioms twoWaySource_doeblin_one_step_le
#print axioms twoWaySource_doeblin_quantitative_step_complexity
#print axioms identitySource
#print axioms identityLaw
#print axioms identityGrandRep
#print axioms identitySource_completelyPositive
#print axioms identitySource_no_coalescence
#print axioms survival_identitySource
#print axioms weightedLift_identitySource
#print axioms lazySource
#print axioms lazyLaw
#print axioms weightedLift_lazySource
#print axioms completelyPositive_lazySource
#print axioms survival_one_lazySource_of_ne
#print axioms lazySource_doeblin_one_step_le
#print axioms lazySource_quantitative_step_complexity
#print axioms refreshSource
#print axioms refreshLaw
#print axioms completelyPositive_refreshSource
#print axioms survival_one_refreshSource
#print axioms survival_one_refreshSource_le
#print axioms survival_refreshSource_le_pow
#print axioms survival_refreshSource_eq_pow_of_no_coalescence
#print axioms refreshSource_quantitative_step_complexity

end QuantumAlgorithmResearchTests.CouplingCPLazyAndRefreshBridgeRegression
