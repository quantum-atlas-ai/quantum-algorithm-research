import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalLazyAndRefreshTrajectorySynthesis
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Regression tests for shared-register rational compilation and trajectory precision synthesis for lazy and Doeblin-refresh couplings -/

namespace QuantumAlgorithmResearchTests.CouplingCPSharedRationalLazyAndRefreshRegression

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

#check (twoWayRationalCoupling :
  {n : ℕ} → (Fin n → Fin n → Fin n → Fin n → ℚ) →
    (Fin n → Fin n → Fin n → Fin n → ℚ) → ℚ →
    Fin n → Fin n → Fin n → Fin n → ℚ)

#check (twoWayRationalKernel :
  {n : ℕ} → (Fin n → Fin n → ℚ) → (Fin n → Fin n → ℚ) → ℚ →
    Fin n → Fin n → ℚ)

#check (identityRationalCoupling :
  {n : ℕ} → Fin n → Fin n → Fin n → Fin n → ℚ)

#check (identityRationalKernel :
  {n : ℕ} → Fin n → Fin n → ℚ)

#check (coalescingRationalCoupling :
  {n : ℕ} → (Fin n → ℚ) → Fin n → Fin n → Fin n → Fin n → ℚ)

#check (coalescingRationalKernel :
  {n : ℕ} → (Fin n → ℚ) → Fin n → Fin n → ℚ)

#check (lazyRationalCoupling :
  {n : ℕ} → (Fin n → Fin n → Fin n → Fin n → ℚ) → ℚ →
    Fin n → Fin n → Fin n → Fin n → ℚ)

#check (lazyRationalKernel :
  {n : ℕ} → (Fin n → Fin n → ℚ) → ℚ → Fin n → Fin n → ℚ)

#check (refreshRationalCoupling :
  {n : ℕ} → (Fin n → Fin n → Fin n → Fin n → ℚ) → (Fin n → ℚ) → ℚ →
    Fin n → Fin n → Fin n → Fin n → ℚ)

#check (refreshRationalKernel :
  {n : ℕ} → (Fin n → Fin n → ℚ) → (Fin n → ℚ) → ℚ → Fin n → Fin n → ℚ)

#check (twoWayRationalCoupling_cast :
  ∀ {n : ℕ} (S₀ S₁ : CouplingSource (Fin n))
    (C₀ C₁ : Fin n → Fin n → Fin n → Fin n → ℚ),
    (∀ a b x y, (C₀ a b x y : ℝ) = S₀.coupling a b x y) →
    (∀ a b x y, (C₁ a b x y : ℝ) = S₁.coupling a b x y) →
    ∀ (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
      (a b x y : Fin n),
      (twoWayRationalCoupling C₀ C₁ α_q a b x y : ℝ) =
        (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1).coupling a b x y)

#check (twoWayRationalKernel_cast :
  ∀ {n : ℕ} (S₀ S₁ : CouplingSource (Fin n))
    (P₀ P₁ : Fin n → Fin n → ℚ),
    (∀ a x, (P₀ a x : ℝ) = S₀.kernel a x) →
    (∀ a x, (P₁ a x : ℝ) = S₁.kernel a x) →
    ∀ (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
      (a x : Fin n),
      (twoWayRationalKernel P₀ P₁ α_q a x : ℝ) =
        (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1).kernel a x)

#check (identityRationalCoupling_cast :
  ∀ {n : ℕ} (a b x y : Fin n),
    (identityRationalCoupling a b x y : ℝ) =
      (identitySource (Fin n)).coupling a b x y)

#check (identityRationalKernel_cast :
  ∀ {n : ℕ} (a x : Fin n),
    (identityRationalKernel a x : ℝ) =
      (identitySource (Fin n)).kernel a x)

#check (coalescingRationalCoupling_cast :
  ∀ {n : ℕ} (π : Fin n → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1)
    (π_q : Fin n → ℚ),
    (∀ x, (π_q x : ℝ) = π x) →
    ∀ (a b x y : Fin n),
      (coalescingRationalCoupling π_q a b x y : ℝ) =
        (coalescingSource π hpos hsum).coupling a b x y)

#check (coalescingRationalKernel_cast :
  ∀ {n : ℕ} (π : Fin n → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1)
    (π_q : Fin n → ℚ),
    (∀ x, (π_q x : ℝ) = π x) →
    ∀ (a x : Fin n),
      (coalescingRationalKernel π_q a x : ℝ) =
        (coalescingSource π hpos hsum).kernel a x)

#check (lazyRationalCoupling_cast :
  ∀ {n : ℕ} (S : CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ),
    (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
    ∀ (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
      (a b x y : Fin n),
      (lazyRationalCoupling C α_q a b x y : ℝ) =
        (lazySource S (α_q : ℝ) hα0 hα1).coupling a b x y)

#check (lazyRationalKernel_cast :
  ∀ {n : ℕ} (S : CouplingSource (Fin n))
    (P : Fin n → Fin n → ℚ),
    (∀ a x, (P a x : ℝ) = S.kernel a x) →
    ∀ (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
      (a x : Fin n),
      (lazyRationalKernel P α_q a x : ℝ) =
        (lazySource S (α_q : ℝ) hα0 hα1).kernel a x)

#check (refreshRationalCoupling_cast :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ),
    (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
    ∀ (π_q : Fin n → ℚ),
      (∀ x, (π_q x : ℝ) = π.prob x) →
      ∀ (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
        (a b x y : Fin n),
        (refreshRationalCoupling C π_q α_q a b x y : ℝ) =
          (refreshSource S π (α_q : ℝ) hα0 hα1).coupling a b x y)

#check (refreshRationalKernel_cast :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ),
    (∀ a x, (P a x : ℝ) = S.kernel a x) →
    ∀ (π_q : Fin n → ℚ),
      (∀ x, (π_q x : ℝ) = π.prob x) →
      ∀ (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
        (a x : Fin n),
        (refreshRationalKernel P π_q α_q a x : ℝ) =
          (refreshSource S π (α_q : ℝ) hα0 hα1).kernel a x)

#check (sharedRationalLazyTrajectoryPrecision_synthesis :
  ∀ {R : Type*} [Fintype R] [DecidableEq R]
    {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    CompletelyPositive (weightedMap S π) →
    ∀ (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
      (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
      (∀ a x, (P a x : ℝ) = S.kernel a x) →
      ∀ (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
        {N_ε B_c B_M K k : ℕ},
        trajectoryCompilationPrecision (quantitativeMixingSteps N_ε B_c (K + 1)) B_M K ≤ k →
        ∀ (T : RoundedTargets n)
          (hT : compileTargets n (lazyRationalCoupling C α_q)
            (lazyRationalKernel P α_q) k = some T)
          (s q : ℕ),
          sharedFullBankSelectorBits n T.registerBits k ≤ q →
          s - 1 ≤ sharedReflectWorkCount T.registerBits q →
          n ≤ 2 ^ s →
          ∀ (checked : Fin n → CheckedCompletion (2 ^ T.registerBits)),
            (∀ x : Fin n, compileCheckedBlock T k x = some (checked x)) →
            ∀ {γ C_dom : ℝ}, 0 ≤ γ → γ ≤ 1 →
              (∀ x y : Fin n, x ≠ y → SourcePair.survival S 1 x y ≤ 1 - γ) →
              (1 : ℝ) ≤ (N_ε : ℝ) * ((α_q : ℝ) * γ) →
              0 ≤ C_dom → C_dom ≤ (2 : ℝ) ^ B_c →
              (∀ x : Fin n, 1 ≤ C_dom * π.prob x) →
              ∀ (A : Operator n), A.PosSemidef → Matrix.trace A = 1 →
                ∀ (Enc : Operator n →ₗ[ℂ] Operator D),
                  (∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B) →
                  ∀ (Φ_step : Operator D →ₗ[ℂ] Operator D),
                    (∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X) →
                    ∀ (δ_step : ℝ),
                      (∀ m : ℕ,
                        Matrix.traceNorm
                            (Φ_step
                                (Enc (((weightedLift (lazySource S (α_q : ℝ) hα0 hα1)
                                  (lazyLaw S (α_q : ℝ) hα0 hα1 π))^[m]) A)) -
                              Enc (((weightedLift (lazySource S (α_q : ℝ) hα0 hα1)
                                (lazyLaw S (α_q : ℝ) hα0 hα1 π))^[m + 1]) A)) / 2 ≤
                          δ_step) →
                      δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2)) →
                      let S_lazy := lazySource S (α_q : ℝ) hα0 hα1
                      let π_lazy := lazyLaw S (α_q : ℝ) hα0 hα1 π
                      let r := T.registerBits
                      let hn_r : n ≤ 2 ^ r :=
                        (compileTargets_endpoint n (lazyRationalCoupling C α_q)
                          (lazyRationalKernel P α_q) k T hT).2.2.2.2.1
                      let w := allStatesBankWord s r q checked
                      let U := allStatesBankIdealMatrix s r q checked
                      let t := quantitativeMixingSteps N_ε B_c (K + 1)
                      CompletelyPositive (weightedMap S_lazy π_lazy) ∧
                      (∀ B : Operator n,
                        weightedLift S_lazy π_lazy B =
                          ((1 - (α_q : ℝ) : ℝ) : ℂ) • B +
                            ((α_q : ℝ) : ℂ) • weightedLift S π B) ∧
                      (∀ x y : Fin n, x ≠ y →
                        SourcePair.survival S_lazy 1 x y ≤ 1 - (α_q : ℝ) * γ) ∧
                      finiteWordLegal (sharedWidth s r q) w = true ∧
                      finiteCodeWordMatrix (sharedWidth s r q) w ∈
                        Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
                      U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
                      QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
                      GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
                        n * (2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q) ∧
                      (∀ o' o : Fin (2 ^ s),
                        (t : ℝ) *
                          ((2 : ℝ) ^ B_M *
                            ‖(sharedSectorBlock s r q o'.val o.val
                                (finiteCodeWordMatrix (sharedWidth s r q) w) -
                              sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖) ≤
                          (1 / 2 : ℝ) ^ (K + 1)) ∧
                      (∀ a b x y : Fin n,
                        (t : ℝ) *
                          ((2 : ℝ) ^ B_M *
                            |compiledStepCoupling S_lazy hn_r checked a b x y -
                              S_lazy.coupling a b x y|) ≤
                          (1 / 2 : ℝ) ^ (K + 1)) ∧
                      (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
                      Matrix.traceNorm (((weightedLift S_lazy π_lazy)^[t]) A - sourceTarget π) / 2 ≤
                        (1 / 2 : ℝ) ^ (K + 1) ∧
                      Matrix.traceNorm (((weightedLift S_lazy π_lazy)^[t]) A - sourceTarget π) / 2 +
                          (t : ℝ) * δ_step ≤
                        (1 / 2 : ℝ) ^ K ∧
                      Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
                        (1 / 2 : ℝ) ^ K)

#check (sharedRationalRefreshTrajectoryPrecision_synthesis :
  ∀ {R : Type*} [Fintype R] [DecidableEq R]
    {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    CompletelyPositive (weightedMap S π) →
    ∀ (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
      (π_q : Fin n → ℚ),
      (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
      (∀ a x, (P a x : ℝ) = S.kernel a x) →
      (∀ x, (π_q x : ℝ) = π.prob x) →
      ∀ (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
        {N_ε B_c B_M K k : ℕ},
        trajectoryCompilationPrecision (quantitativeMixingSteps N_ε B_c (K + 1)) B_M K ≤ k →
        ∀ (T : RoundedTargets n)
          (hT : compileTargets n (refreshRationalCoupling C π_q α_q)
            (refreshRationalKernel P π_q α_q) k = some T)
          (s q : ℕ),
          sharedFullBankSelectorBits n T.registerBits k ≤ q →
          s - 1 ≤ sharedReflectWorkCount T.registerBits q →
          n ≤ 2 ^ s →
          ∀ (checked : Fin n → CheckedCompletion (2 ^ T.registerBits)),
            (∀ x : Fin n, compileCheckedBlock T k x = some (checked x)) →
            (1 : ℝ) ≤ (N_ε : ℝ) * (α_q : ℝ) →
            ∀ {C_dom : ℝ}, 0 ≤ C_dom → C_dom ≤ (2 : ℝ) ^ B_c →
              (∀ x : Fin n, 1 ≤ C_dom * π.prob x) →
              ∀ (A : Operator n), A.PosSemidef → Matrix.trace A = 1 →
                ∀ (Enc : Operator n →ₗ[ℂ] Operator D),
                  (∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B) →
                  ∀ (Φ_step : Operator D →ₗ[ℂ] Operator D),
                    (∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X) →
                    ∀ (δ_step : ℝ),
                      (∀ m : ℕ,
                        Matrix.traceNorm
                            (Φ_step
                                (Enc (((weightedLift (refreshSource S π (α_q : ℝ) hα0 hα1)
                                  (refreshLaw S π (α_q : ℝ) hα0 hα1))^[m]) A)) -
                              Enc (((weightedLift (refreshSource S π (α_q : ℝ) hα0 hα1)
                                (refreshLaw S π (α_q : ℝ) hα0 hα1))^[m + 1]) A)) / 2 ≤
                          δ_step) →
                      δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2)) →
                      let S_ref := refreshSource S π (α_q : ℝ) hα0 hα1
                      let π_ref := refreshLaw S π (α_q : ℝ) hα0 hα1
                      let r := T.registerBits
                      let hn_r : n ≤ 2 ^ r :=
                        (compileTargets_endpoint n (refreshRationalCoupling C π_q α_q)
                          (refreshRationalKernel P π_q α_q) k T hT).2.2.2.2.1
                      let w := allStatesBankWord s r q checked
                      let U := allStatesBankIdealMatrix s r q checked
                      let t := quantitativeMixingSteps N_ε B_c (K + 1)
                      CompletelyPositive (weightedMap S_ref π_ref) ∧
                      (∀ x y : Fin n,
                        SourcePair.survival S_ref 1 x y ≤ 1 - (α_q : ℝ)) ∧
                      finiteWordLegal (sharedWidth s r q) w = true ∧
                      finiteCodeWordMatrix (sharedWidth s r q) w ∈
                        Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
                      U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
                      QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
                      GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
                        n * (2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q) ∧
                      (∀ o' o : Fin (2 ^ s),
                        (t : ℝ) *
                          ((2 : ℝ) ^ B_M *
                            ‖(sharedSectorBlock s r q o'.val o.val
                                (finiteCodeWordMatrix (sharedWidth s r q) w) -
                              sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖) ≤
                          (1 / 2 : ℝ) ^ (K + 1)) ∧
                      (∀ a b x y : Fin n,
                        (t : ℝ) *
                          ((2 : ℝ) ^ B_M *
                            |compiledStepCoupling S_ref hn_r checked a b x y -
                              S_ref.coupling a b x y|) ≤
                          (1 / 2 : ℝ) ^ (K + 1)) ∧
                      (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
                      Matrix.traceNorm (((weightedLift S_ref π_ref)^[t]) A - sourceTarget π) / 2 ≤
                        (1 / 2 : ℝ) ^ (K + 1) ∧
                      Matrix.traceNorm (((weightedLift S_ref π_ref)^[t]) A - sourceTarget π) / 2 +
                          (t : ℝ) * δ_step ≤
                        (1 / 2 : ℝ) ^ K ∧
                      Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
                        (1 / 2 : ℝ) ^ K)

/-- Rational coupling table for `swapSource3` on `Fin 3`. -/
def swapRationalCoupling3 (a b x y : Fin 3) : ℚ :=
  if a + x = b + y then 1 / 3 else 0

/-- Rational kernel table for `swapSource3` on `Fin 3`. -/
def swapRationalKernel3 (_a _x : Fin 3) : ℚ :=
  1 / 3

/-- Rational stationary probability table for `swapLaw3` on `Fin 3`. -/
def swapRationalProb3 (_x : Fin 3) : ℚ :=
  1 / 3

/-- Concrete regression test for `lazyRationalCoupling`, `lazyRationalKernel`,
`refreshRationalCoupling`, `refreshRationalKernel`, and `refreshRationalCoupling_cast`
on `swapSource3` (`Fin 3`) with `α_q = 1 / 4`. -/
theorem lazy_and_refresh_rational_tables_example :
    lazyRationalCoupling swapRationalCoupling3 (1 / 4) 0 0 0 0 = 5 / 6 ∧
    lazyRationalKernel swapRationalKernel3 (1 / 4) 0 0 = 5 / 6 ∧
    refreshRationalCoupling swapRationalCoupling3 swapRationalProb3 (1 / 4) 0 0 0 1 = 1 / 12 ∧
    refreshRationalKernel swapRationalKernel3 swapRationalProb3 (1 / 4) 0 1 = 1 / 3 ∧
    (refreshRationalCoupling swapRationalCoupling3 swapRationalProb3 (1 / 4) 0 0 0 1 : ℝ) =
      (refreshSource swapSource3 swapLaw3 ((1 / 4 : ℚ) : ℝ) (by norm_num) (by norm_num)).coupling
        0 0 0 1 := by
  have hC : ∀ a b x y : Fin 3, (swapRationalCoupling3 a b x y : ℝ) = swapSource3.coupling a b x y := by
    intro a b x y
    by_cases h : a + x = b + y <;> simp [swapRationalCoupling3, swapSource3, h]
  have hπ : ∀ x : Fin 3, (swapRationalProb3 x : ℝ) = swapLaw3.prob x := by
    intro x
    simp [swapRationalProb3, swapLaw3]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [lazyRationalCoupling, twoWayRationalCoupling, identityRationalCoupling,
      swapRationalCoupling3]
  · norm_num [lazyRationalKernel, twoWayRationalKernel, identityRationalKernel,
      swapRationalKernel3]
  · norm_num [refreshRationalCoupling, twoWayRationalCoupling, coalescingRationalCoupling,
      swapRationalCoupling3, swapRationalProb3]
  · norm_num [refreshRationalKernel, twoWayRationalKernel, coalescingRationalKernel,
      swapRationalKernel3, swapRationalProb3]
  · exact refreshRationalCoupling_cast swapSource3 swapLaw3 swapRationalCoupling3 hC
      swapRationalProb3 hπ (1 / 4 : ℚ) (by norm_num) (by norm_num) 0 0 0 1

#print axioms twoWayRationalCoupling
#print axioms twoWayRationalKernel
#print axioms identityRationalCoupling
#print axioms identityRationalKernel
#print axioms coalescingRationalCoupling
#print axioms coalescingRationalKernel
#print axioms lazyRationalCoupling
#print axioms lazyRationalKernel
#print axioms refreshRationalCoupling
#print axioms refreshRationalKernel
#print axioms twoWayRationalCoupling_cast
#print axioms twoWayRationalKernel_cast
#print axioms identityRationalCoupling_cast
#print axioms identityRationalKernel_cast
#print axioms coalescingRationalCoupling_cast
#print axioms coalescingRationalKernel_cast
#print axioms lazyRationalCoupling_cast
#print axioms lazyRationalKernel_cast
#print axioms refreshRationalCoupling_cast
#print axioms refreshRationalKernel_cast
#print axioms sharedRationalLazyTrajectoryPrecision_synthesis
#print axioms sharedRationalRefreshTrajectoryPrecision_synthesis
#print axioms lazy_and_refresh_rational_tables_example

end QuantumAlgorithmResearchTests.CouplingCPSharedRationalLazyAndRefreshRegression
