import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalTrajectoryPrecisionSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralLazyAndRefreshCouplingBridge
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Shared-register rational compilation and trajectory precision synthesis for lazy and Doeblin-refresh couplings

This module bridges the general two-way coupling mixtures, lazy couplings, and Doeblin
reset/teleportation refresh couplings (`GeneralLazyAndRefreshCouplingBridge`) with the
shared-register rational LDL compilation pipeline and logarithmic trajectory precision
schedule (`SharedRationalTrajectoryPrecisionSynthesis`):

1. **Rational-Coefficient Coupling & Kernel Combinators and Real-Cast Bridges**:
   - `twoWayRationalCoupling`, `twoWayRationalKernel`, `identityRationalCoupling`,
     `identityRationalKernel`, `coalescingRationalCoupling`, `coalescingRationalKernel`,
     `lazyRationalCoupling`, `lazyRationalKernel`, `refreshRationalCoupling`, and
     `refreshRationalKernel`: explicit `ℚ`-valued coupling and kernel tables on `Fin n`.
   - Exact real-cast bridges (`*_cast`) proving that casting these rational combinators to `ℝ`
     recovers the exact couplings and kernels of `twoWaySource`, `identitySource`,
     `coalescingSource`, `lazySource`, and `refreshSource`.
2. **End-to-End Lazy & Doeblin-Refresh Trajectory Precision Synthesis**:
   - `sharedRationalLazyTrajectoryPrecision_synthesis`: compiles the `(1 - α_q)`-lazy coupling
     `lazySource S (α_q : ℝ) hα0 hα1` on the shared physical register and certifies total
     physical-to-stationary half trace distance `≤ (1 / 2 : ℝ) ^ K` at
     `t := quantitativeMixingSteps N_ε B_c (K + 1)` whenever `1 ≤ N_ε * (α_q * γ)`.
   - `sharedRationalRefreshTrajectoryPrecision_synthesis`: for **any** completely positive
     coupling `S` and stationary law `π : StationaryLaw S` (with **zero** prior coalescence or
     Doeblin assumption on `S`), compiles the `α_q`-refresh coupling
     `refreshSource S π (α_q : ℝ) hα0 hα1` on the shared physical register and certifies
     unconditional 1-step survival `≤ 1 - α_q`, complete positivity, and total
     physical-to-stationary half trace distance `≤ (1 / 2 : ℝ) ^ K` at
     `t := quantitativeMixingSteps N_ε B_c (K + 1)` whenever `1 ≤ N_ε * α_q`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern

set_option autoImplicit false
set_option maxHeartbeats 3000000


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

/-! ## Part 1: Rational Coupling & Kernel Combinators and Real-Cast Bridges -/

/-- Rational convex combination `(1 - α_q) * C₀ + α_q * C₁` of two rational coupling tables. -/
def twoWayRationalCoupling {n : ℕ}
    (C₀ C₁ : Fin n → Fin n → Fin n → Fin n → ℚ) (α_q : ℚ)
    (a b x y : Fin n) : ℚ :=
  (1 - α_q) * C₀ a b x y + α_q * C₁ a b x y

/-- Rational convex combination `(1 - α_q) * P₀ + α_q * P₁` of two rational kernel tables. -/
def twoWayRationalKernel {n : ℕ}
    (P₀ P₁ : Fin n → Fin n → ℚ) (α_q : ℚ)
    (a x : Fin n) : ℚ :=
  (1 - α_q) * P₀ a x + α_q * P₁ a x

/-- Rational coupling table for `identitySource (Fin n)`. -/
def identityRationalCoupling {n : ℕ} (a b x y : Fin n) : ℚ :=
  if a = x ∧ b = y then 1 else 0

/-- Rational kernel table for `identitySource (Fin n)`. -/
def identityRationalKernel {n : ℕ} (a x : Fin n) : ℚ :=
  if a = x then 1 else 0

/-- Rational coupling table for `coalescingSource` with rational stationary probabilities `π_q`. -/
def coalescingRationalCoupling {n : ℕ} (π_q : Fin n → ℚ) (a b _x _y : Fin n) : ℚ :=
  if a = b then π_q a else 0

/-- Rational kernel table for `coalescingSource` with rational stationary probabilities `π_q`. -/
def coalescingRationalKernel {n : ℕ} (π_q : Fin n → ℚ) (a _x : Fin n) : ℚ :=
  π_q a

/-- Rational coupling table for `lazySource S (α_q : ℝ) hα0 hα1`. -/
def lazyRationalCoupling {n : ℕ}
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (α_q : ℚ) :
    Fin n → Fin n → Fin n → Fin n → ℚ :=
  twoWayRationalCoupling identityRationalCoupling C α_q

/-- Rational kernel table for `lazySource S (α_q : ℝ) hα0 hα1`. -/
def lazyRationalKernel {n : ℕ}
    (P : Fin n → Fin n → ℚ) (α_q : ℚ) :
    Fin n → Fin n → ℚ :=
  twoWayRationalKernel identityRationalKernel P α_q

/-- Rational coupling table for `refreshSource S π (α_q : ℝ) hα0 hα1`. -/
def refreshRationalCoupling {n : ℕ}
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (π_q : Fin n → ℚ) (α_q : ℚ) :
    Fin n → Fin n → Fin n → Fin n → ℚ :=
  twoWayRationalCoupling C (coalescingRationalCoupling π_q) α_q

/-- Rational kernel table for `refreshSource S π (α_q : ℝ) hα0 hα1`. -/
def refreshRationalKernel {n : ℕ}
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ) (α_q : ℚ) :
    Fin n → Fin n → ℚ :=
  twoWayRationalKernel P (coalescingRationalKernel π_q) α_q

/-- Real-cast bridge for `twoWayRationalCoupling`. -/
theorem twoWayRationalCoupling_cast {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (C₀ C₁ : Fin n → Fin n → Fin n → Fin n → ℚ)
    (hC₀ : ∀ a b x y, (C₀ a b x y : ℝ) = S₀.coupling a b x y)
    (hC₁ : ∀ a b x y, (C₁ a b x y : ℝ) = S₁.coupling a b x y)
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (a b x y : Fin n) :
    (twoWayRationalCoupling C₀ C₁ α_q a b x y : ℝ) =
      (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1).coupling a b x y := by
  simp only [twoWayRationalCoupling, twoWaySource, Rat.cast_add, Rat.cast_mul,
    Rat.cast_sub, Rat.cast_one, hC₀, hC₁]

/-- Real-cast bridge for `twoWayRationalKernel`. -/
theorem twoWayRationalKernel_cast {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (P₀ P₁ : Fin n → Fin n → ℚ)
    (hP₀ : ∀ a x, (P₀ a x : ℝ) = S₀.kernel a x)
    (hP₁ : ∀ a x, (P₁ a x : ℝ) = S₁.kernel a x)
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (a x : Fin n) :
    (twoWayRationalKernel P₀ P₁ α_q a x : ℝ) =
      (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1).kernel a x := by
  simp only [twoWayRationalKernel, twoWaySource, Rat.cast_add, Rat.cast_mul,
    Rat.cast_sub, Rat.cast_one, hP₀, hP₁]

/-- Real-cast bridge for `identityRationalCoupling`. -/
theorem identityRationalCoupling_cast {n : ℕ} (a b x y : Fin n) :
    (identityRationalCoupling a b x y : ℝ) =
      (identitySource (Fin n)).coupling a b x y := by
  by_cases hax : a = x <;> by_cases hby : b = y <;>
    simp [identityRationalCoupling, identitySource, hax, hby]

/-- Real-cast bridge for `identityRationalKernel`. -/
theorem identityRationalKernel_cast {n : ℕ} (a x : Fin n) :
    (identityRationalKernel a x : ℝ) =
      (identitySource (Fin n)).kernel a x := by
  by_cases hax : a = x <;> simp [identityRationalKernel, identitySource, hax]

/-- Real-cast bridge for `coalescingRationalCoupling`. -/
theorem coalescingRationalCoupling_cast {n : ℕ}
    (π : Fin n → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1)
    (π_q : Fin n → ℚ) (hπ : ∀ x, (π_q x : ℝ) = π x)
    (a b x y : Fin n) :
    (coalescingRationalCoupling π_q a b x y : ℝ) =
      (coalescingSource π hpos hsum).coupling a b x y := by
  by_cases hab : a = b
  · subst hab
    simp [coalescingRationalCoupling, coalescingSource, hπ]
  · simp [coalescingRationalCoupling, coalescingSource, hab]

/-- Real-cast bridge for `coalescingRationalKernel`. -/
theorem coalescingRationalKernel_cast {n : ℕ}
    (π : Fin n → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1)
    (π_q : Fin n → ℚ) (hπ : ∀ x, (π_q x : ℝ) = π x)
    (a x : Fin n) :
    (coalescingRationalKernel π_q a x : ℝ) =
      (coalescingSource π hpos hsum).kernel a x :=
  hπ a

/-- Real-cast bridge for `lazyRationalCoupling`. -/
theorem lazyRationalCoupling_cast {n : ℕ}
    (S : CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (a b x y : Fin n) :
    (lazyRationalCoupling C α_q a b x y : ℝ) =
      (lazySource S (α_q : ℝ) hα0 hα1).coupling a b x y :=
  twoWayRationalCoupling_cast (identitySource (Fin n)) S
    identityRationalCoupling C identityRationalCoupling_cast hC α_q hα0 hα1 a b x y

/-- Real-cast bridge for `lazyRationalKernel`. -/
theorem lazyRationalKernel_cast {n : ℕ}
    (S : CouplingSource (Fin n))
    (P : Fin n → Fin n → ℚ)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (a x : Fin n) :
    (lazyRationalKernel P α_q a x : ℝ) =
      (lazySource S (α_q : ℝ) hα0 hα1).kernel a x :=
  twoWayRationalKernel_cast (identitySource (Fin n)) S
    identityRationalKernel P identityRationalKernel_cast hP α_q hα0 hα1 a x

/-- Real-cast bridge for `refreshRationalCoupling`. -/
theorem refreshRationalCoupling_cast {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (π_q : Fin n → ℚ) (hπ : ∀ x, (π_q x : ℝ) = π.prob x)
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (a b x y : Fin n) :
    (refreshRationalCoupling C π_q α_q a b x y : ℝ) =
      (refreshSource S π (α_q : ℝ) hα0 hα1).coupling a b x y :=
  twoWayRationalCoupling_cast S (coalescingSource π.prob π.positive π.normalized)
    C (coalescingRationalCoupling π_q) hC
    (coalescingRationalCoupling_cast π.prob π.positive π.normalized π_q hπ)
    α_q hα0 hα1 a b x y

/-- Real-cast bridge for `refreshRationalKernel`. -/
theorem refreshRationalKernel_cast {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (π_q : Fin n → ℚ) (hπ : ∀ x, (π_q x : ℝ) = π.prob x)
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (a x : Fin n) :
    (refreshRationalKernel P π_q α_q a x : ℝ) =
      (refreshSource S π (α_q : ℝ) hα0 hα1).kernel a x :=
  twoWayRationalKernel_cast S (coalescingSource π.prob π.positive π.normalized)
    P (coalescingRationalKernel π_q) hP
    (coalescingRationalKernel_cast π.prob π.positive π.normalized π_q hπ)
    α_q hα0 hα1 a x

/-! ## Part 2: End-to-End Lazy & Doeblin-Refresh Trajectory Precision Synthesis -/

/-- End-to-end shared-register trajectory precision synthesis for the `(1 - α_q)`-lazy coupling
`lazySource S (α_q : ℝ) hα0 hα1` compiled from `lazyRationalCoupling C α_q` and
`lazyRationalKernel P α_q`:
whenever `S` has 1-step Doeblin survival `≤ 1 - γ` and `1 ≤ N_ε * (α_q * γ)`,
`t := quantitativeMixingSteps N_ε B_c (K + 1)` steps of the physical step map `Φ_step`
at compilation precision `trajectoryCompilationPrecision t B_M K ≤ k` converge within half trace
distance `(1 / 2 : ℝ) ^ K` of `Enc (sourceTarget π)`. -/
theorem sharedRationalLazyTrajectoryPrecision_synthesis
    {R : Type*} [Fintype R] [DecidableEq R]
    {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hCP : CompletelyPositive (weightedMap S π))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    {N_ε B_c B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision (quantitativeMixingSteps N_ε B_c (K + 1)) B_M K ≤ k)
    (T : RoundedTargets n)
    (hT : compileTargets n (lazyRationalCoupling C α_q) (lazyRationalKernel P α_q) k = some T)
    (s q : ℕ) (hq : sharedFullBankSelectorBits n T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (hn_s : n ≤ 2 ^ s)
    (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
    {γ C_dom : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hstep1 : ∀ x y : Fin n, x ≠ y → SourcePair.survival S 1 x y ≤ 1 - γ)
    (hN : (1 : ℝ) ≤ (N_ε : ℝ) * ((α_q : ℝ) * γ))
    (hC0 : 0 ≤ C_dom) (hCB : C_dom ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x)
    (A : Operator n) (hA : A.PosSemidef) (htr : Matrix.trace A = 1)
    (Enc : Operator n →ₗ[ℂ] Operator D)
    (hEnc : ∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
    (Φ_step : Operator D →ₗ[ℂ] Operator D)
    (hcontract : ∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X)
    (δ_step : ℝ)
    (hlocal : ∀ m : ℕ,
      Matrix.traceNorm
          (Φ_step
              (Enc (((weightedLift (lazySource S (α_q : ℝ) hα0 hα1)
                (lazyLaw S (α_q : ℝ) hα0 hα1 π))^[m]) A)) -
            Enc (((weightedLift (lazySource S (α_q : ℝ) hα0 hα1)
              (lazyLaw S (α_q : ℝ) hα0 hα1 π))^[m + 1]) A)) / 2 ≤
        δ_step)
    (hδ_step : δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) :
    let S_lazy := lazySource S (α_q : ℝ) hα0 hα1
    let π_lazy := lazyLaw S (α_q : ℝ) hα0 hα1 π
    let r := T.registerBits
    let hn_r : n ≤ 2 ^ r :=
      (compileTargets_endpoint n (lazyRationalCoupling C α_q) (lazyRationalKernel P α_q) k T hT).2.2.2.2.1
    let w := allStatesBankWord s r q checked
    let U := allStatesBankIdealMatrix s r q checked
    let t := quantitativeMixingSteps N_ε B_c (K + 1)
    CompletelyPositive (weightedMap S_lazy π_lazy) ∧
    (∀ B : Operator n,
      weightedLift S_lazy π_lazy B =
        ((1 - (α_q : ℝ) : ℝ) : ℂ) • B + ((α_q : ℝ) : ℂ) • weightedLift S π B) ∧
    (∀ x y : Fin n, x ≠ y → SourcePair.survival S_lazy 1 x y ≤ 1 - (α_q : ℝ) * γ) ∧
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
          ‖(sharedSectorBlock s r q o'.val o.val (finiteCodeWordMatrix (sharedWidth s r q) w) -
              sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖) ≤
        (1 / 2 : ℝ) ^ (K + 1)) ∧
    (∀ a b x y : Fin n,
      (t : ℝ) *
        ((2 : ℝ) ^ B_M *
          |compiledStepCoupling S_lazy hn_r checked a b x y - S_lazy.coupling a b x y|) ≤
        (1 / 2 : ℝ) ^ (K + 1)) ∧
    (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
    Matrix.traceNorm (((weightedLift S_lazy π_lazy)^[t]) A - sourceTarget π) / 2 ≤
      (1 / 2 : ℝ) ^ (K + 1) ∧
    Matrix.traceNorm (((weightedLift S_lazy π_lazy)^[t]) A - sourceTarget π) / 2 +
        (t : ℝ) * δ_step ≤
      (1 / 2 : ℝ) ^ K ∧
    Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
      (1 / 2 : ℝ) ^ K := by
  dsimp only
  have hCP_lazy := completelyPositive_lazySource S (α_q : ℝ) hα0 hα1 π hCP
  have hstep_lazy := lazySource_doeblin_one_step_le S (α_q : ℝ) hα0 hα1 hstep1
  have hαγ0 : 0 ≤ (α_q : ℝ) * γ := mul_nonneg hα0 hγ0
  have hαγ1 : (α_q : ℝ) * γ ≤ 1 := by nlinarith
  have hsyn := sharedRationalTrajectoryPrecision_synthesis (R := R)
    (lazySource S (α_q : ℝ) hα0 hα1) (lazyLaw S (α_q : ℝ) hα0 hα1 π) hCP_lazy
    (lazyRationalCoupling C α_q) (lazyRationalKernel P α_q)
    (lazyRationalCoupling_cast S C hC α_q hα0 hα1)
    (lazyRationalKernel_cast S P hP α_q hα0 hα1)
    hk T hT s q hq hs hn_s checked hchk hαγ0 hαγ1 hstep_lazy hN hC0 hCB hmass
    A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  exact ⟨hCP_lazy, weightedLift_lazySource S (α_q : ℝ) hα0 hα1 π, hstep_lazy, hsyn⟩

/-- End-to-end shared-register trajectory precision synthesis for the `α_q`-reset / teleportation
refresh coupling `refreshSource S π (α_q : ℝ) hα0 hα1` compiled from
`refreshRationalCoupling C π_q α_q` and `refreshRationalKernel P π_q α_q`:
for **any** completely positive coupling `S` and stationary law `π : StationaryLaw S` (with **zero**
prior coalescence or Doeblin assumption on `S`), whenever `1 ≤ N_ε * α_q`,
`t := quantitativeMixingSteps N_ε B_c (K + 1)` steps of the physical step map `Φ_step`
at compilation precision `trajectoryCompilationPrecision t B_M K ≤ k` converge within half trace
distance `(1 / 2 : ℝ) ^ K` of `Enc (sourceTarget π)`. -/
theorem sharedRationalRefreshTrajectoryPrecision_synthesis
    {R : Type*} [Fintype R] [DecidableEq R]
    {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hCP : CompletelyPositive (weightedMap S π))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (π_q : Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x, (π_q x : ℝ) = π.prob x)
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    {N_ε B_c B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision (quantitativeMixingSteps N_ε B_c (K + 1)) B_M K ≤ k)
    (T : RoundedTargets n)
    (hT : compileTargets n (refreshRationalCoupling C π_q α_q)
      (refreshRationalKernel P π_q α_q) k = some T)
    (s q : ℕ) (hq : sharedFullBankSelectorBits n T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (hn_s : n ≤ 2 ^ s)
    (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
    (hN : (1 : ℝ) ≤ (N_ε : ℝ) * (α_q : ℝ))
    {C_dom : ℝ} (hC0 : 0 ≤ C_dom) (hCB : C_dom ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x)
    (A : Operator n) (hA : A.PosSemidef) (htr : Matrix.trace A = 1)
    (Enc : Operator n →ₗ[ℂ] Operator D)
    (hEnc : ∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
    (Φ_step : Operator D →ₗ[ℂ] Operator D)
    (hcontract : ∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X)
    (δ_step : ℝ)
    (hlocal : ∀ m : ℕ,
      Matrix.traceNorm
          (Φ_step
              (Enc (((weightedLift (refreshSource S π (α_q : ℝ) hα0 hα1)
                (refreshLaw S π (α_q : ℝ) hα0 hα1))^[m]) A)) -
            Enc (((weightedLift (refreshSource S π (α_q : ℝ) hα0 hα1)
              (refreshLaw S π (α_q : ℝ) hα0 hα1))^[m + 1]) A)) / 2 ≤
        δ_step)
    (hδ_step : δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) :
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
    (∀ x y : Fin n, SourcePair.survival S_ref 1 x y ≤ 1 - (α_q : ℝ)) ∧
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
          ‖(sharedSectorBlock s r q o'.val o.val (finiteCodeWordMatrix (sharedWidth s r q) w) -
              sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖) ≤
        (1 / 2 : ℝ) ^ (K + 1)) ∧
    (∀ a b x y : Fin n,
      (t : ℝ) *
        ((2 : ℝ) ^ B_M *
          |compiledStepCoupling S_ref hn_r checked a b x y - S_ref.coupling a b x y|) ≤
        (1 / 2 : ℝ) ^ (K + 1)) ∧
    (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
    Matrix.traceNorm (((weightedLift S_ref π_ref)^[t]) A - sourceTarget π) / 2 ≤
      (1 / 2 : ℝ) ^ (K + 1) ∧
    Matrix.traceNorm (((weightedLift S_ref π_ref)^[t]) A - sourceTarget π) / 2 +
        (t : ℝ) * δ_step ≤
      (1 / 2 : ℝ) ^ K ∧
    Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
      (1 / 2 : ℝ) ^ K := by
  dsimp only
  have hCP_ref := completelyPositive_refreshSource S π (α_q : ℝ) hα0 hα1 hCP
  have hstep_ref : ∀ x y : Fin n, x ≠ y →
      SourcePair.survival (refreshSource S π (α_q : ℝ) hα0 hα1) 1 x y ≤ 1 - (α_q : ℝ) :=
    fun x y _ => survival_one_refreshSource_le S π (α_q : ℝ) hα0 hα1 x y
  have hsyn := sharedRationalTrajectoryPrecision_synthesis (R := R)
    (refreshSource S π (α_q : ℝ) hα0 hα1) (refreshLaw S π (α_q : ℝ) hα0 hα1) hCP_ref
    (refreshRationalCoupling C π_q α_q) (refreshRationalKernel P π_q α_q)
    (refreshRationalCoupling_cast S π C hC π_q hπ α_q hα0 hα1)
    (refreshRationalKernel_cast S π P hP π_q hπ α_q hα0 hα1)
    hk T hT s q hq hs hn_s checked hchk hα0 hα1 hstep_ref hN hC0 hCB hmass
    A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  exact ⟨hCP_ref, survival_one_refreshSource_le S π (α_q : ℝ) hα0 hα1, hsyn⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (twoWayRationalCoupling twoWayRationalKernel
   identityRationalCoupling identityRationalKernel
   coalescingRationalCoupling coalescingRationalKernel
   lazyRationalCoupling lazyRationalKernel
   refreshRationalCoupling refreshRationalKernel
   twoWayRationalCoupling_cast twoWayRationalKernel_cast
   identityRationalCoupling_cast identityRationalKernel_cast
   coalescingRationalCoupling_cast coalescingRationalKernel_cast
   lazyRationalCoupling_cast lazyRationalKernel_cast
   refreshRationalCoupling_cast refreshRationalKernel_cast
   sharedRationalLazyTrajectoryPrecision_synthesis
   sharedRationalRefreshTrajectoryPrecision_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export DyadicPattern
  (twoWayRationalCoupling twoWayRationalKernel
   identityRationalCoupling identityRationalKernel
   coalescingRationalCoupling coalescingRationalKernel
   lazyRationalCoupling lazyRationalKernel
   refreshRationalCoupling refreshRationalKernel
   twoWayRationalCoupling_cast twoWayRationalKernel_cast
   identityRationalCoupling_cast identityRationalKernel_cast
   coalescingRationalCoupling_cast coalescingRationalKernel_cast
   lazyRationalCoupling_cast lazyRationalKernel_cast
   refreshRationalCoupling_cast refreshRationalKernel_cast
   sharedRationalLazyTrajectoryPrecision_synthesis
   sharedRationalRefreshTrajectoryPrecision_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (twoWayRationalCoupling twoWayRationalKernel
   identityRationalCoupling identityRationalKernel
   coalescingRationalCoupling coalescingRationalKernel
   lazyRationalCoupling lazyRationalKernel
   refreshRationalCoupling refreshRationalKernel
   twoWayRationalCoupling_cast twoWayRationalKernel_cast
   identityRationalCoupling_cast identityRationalKernel_cast
   coalescingRationalCoupling_cast coalescingRationalKernel_cast
   lazyRationalCoupling_cast lazyRationalKernel_cast
   refreshRationalCoupling_cast refreshRationalKernel_cast
   sharedRationalLazyTrajectoryPrecision_synthesis
   sharedRationalRefreshTrajectoryPrecision_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (twoWayRationalCoupling twoWayRationalKernel
   identityRationalCoupling identityRationalKernel
   coalescingRationalCoupling coalescingRationalKernel
   lazyRationalCoupling lazyRationalKernel
   refreshRationalCoupling refreshRationalKernel
   twoWayRationalCoupling_cast twoWayRationalKernel_cast
   identityRationalCoupling_cast identityRationalKernel_cast
   coalescingRationalCoupling_cast coalescingRationalKernel_cast
   lazyRationalCoupling_cast lazyRationalKernel_cast
   refreshRationalCoupling_cast refreshRationalKernel_cast
   sharedRationalLazyTrajectoryPrecision_synthesis
   sharedRationalRefreshTrajectoryPrecision_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
