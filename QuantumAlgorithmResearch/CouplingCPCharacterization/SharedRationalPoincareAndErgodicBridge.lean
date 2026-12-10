import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalMultiStepKMSAndSpectralSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSpectralContractionAndVarianceBridge
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Shared-register rational detailed balance, Poincaré inequality, $L^2(\pi)$ variance contraction, and KMS-ergodic master synthesis

This module connects the classical-to-quantum spectral contraction, $L^2(\pi)$ variance decay,
Poincaré inequalities, and pure-phase Frobenius contraction of
`GeneralSpectralContractionAndVarianceBridge` with the shared-register rational LDL compilation
and multi-step KMS/spectral trajectory pipeline of
`SharedRationalMultiStepKMSAndSpectralSynthesis`:

1. **Rational One-Copy Detailed Balance (`IsRationalDetailedBalanced`) & Combinator Closure**:
   - Defines `IsRationalDetailedBalanced P π_q : ∀ a x, π_q x * P a x = π_q a * P x a` on
     rational kernel tables `P : Fin n → Fin n → ℚ` and rational stationary laws `π_q : Fin n → ℚ`.
   - Proves the exact real-cast bridge `detailedBalanced_of_isRationalDetailedBalanced` (and
     equivalence `isRationalDetailedBalanced_iff_detailedBalanced`).
   - Proves closure of `IsRationalDetailedBalanced` across `identityRationalKernel`,
     `coalescingRationalKernel`, `swapRationalKernel3` (under `uniformRationalProb3`),
     `twoWayRationalKernel`, `lazyRationalKernel`, and `refreshRationalKernel`.
2. **Rational-Cast Bridges for Poincaré Inequality, $L^2(\pi)$ Variance Contraction, Trace Preservation, and Pure-Phase Decay**:
   - `iterated_channel_trace_norm_approx` and `iterated_channel_trace_precision_budget`:
     quantitative $t$-step trace preservation bounds `(n : ℝ) * (1 / 2) ^ (K + 1)` and
     `(n : ℝ) ^ 2 * (1 / 2) ^ (K + 1)` under `trajectoryCompilationPrecision t B_M K ≤ k`.
   - `poincare_inequality_of_refreshRationalCast`,
     `stationaryVariance_iterKernelAct_of_refreshRationalCast`, and
     `refreshRationalCast_phase_iterate_frobenius_sq_re_of_sum_zero`: direct spectral and
     phase-contraction bridges from rational refresh tables.
3. **Master Shared-Register Poincaré, Variance, Phase, and KMS Synthesis**:
   - `sharedRationalRefreshPoincareAndKMS_master_synthesis` and its concrete `Fin 3`
     instantiation `sharedRationalRefreshSwap3_poincare_and_kms_synthesis`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern

set_option autoImplicit false
set_option maxHeartbeats 3000000


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSpectralContractionAndVarianceBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

/-! ## Part 1: Rational One-Copy Detailed Balance & Combinator Closure -/

/-- Rational one-copy detailed balance of a rational kernel table `P : Fin n → Fin n → ℚ`
with respect to a rational stationary distribution `π_q : Fin n → ℚ`. -/
def IsRationalDetailedBalanced {n : ℕ}
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ) : Prop :=
  ∀ a x : Fin n, π_q x * P a x = π_q a * P x a

/-- Rational detailed balance of `(P, π_q)` implies real `DetailedBalanced S π_prob`
whenever `P` casts to `S.kernel` and `π_q` casts to `π_prob`. -/
theorem detailedBalanced_of_isRationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π_prob : Fin n → ℝ)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π_prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q) :
    S.DetailedBalanced π_prob := by
  intro a x
  rw [← hπ x, ← hπ a, ← hP a x, ← hP x a]
  exact_mod_cast hDB_q a x

/-- Exact equivalence between `IsRationalDetailedBalanced P π_q` and `S.DetailedBalanced π_prob`
under real-cast bridges `hP` and `hπ`. -/
theorem isRationalDetailedBalanced_iff_detailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π_prob : Fin n → ℝ)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π_prob x) :
    IsRationalDetailedBalanced P π_q ↔ S.DetailedBalanced π_prob := by
  constructor
  · exact detailedBalanced_of_isRationalDetailedBalanced S π_prob P π_q hP hπ
  · intro hDB a x
    have hreal : ((π_q x * P a x : ℚ) : ℝ) = ((π_q a * P x a : ℚ) : ℝ) := by
      push_cast
      rw [hπ x, hπ a, hP a x, hP x a]
      exact hDB a x
    exact_mod_cast hreal

/-- `identityRationalKernel` satisfies `IsRationalDetailedBalanced` with respect to every `π_q`. -/
theorem isRationalDetailedBalanced_identityRationalKernel {n : ℕ}
    (π_q : Fin n → ℚ) :
    IsRationalDetailedBalanced (identityRationalKernel (n := n)) π_q := by
  intro a x
  dsimp [identityRationalKernel]
  by_cases hax : a = x
  · subst hax; rfl
  · have hxa : x ≠ a := Ne.symm hax
    simp [hax, hxa]

/-- `coalescingRationalKernel π_q` satisfies `IsRationalDetailedBalanced` with respect to `π_q`. -/
theorem isRationalDetailedBalanced_coalescingRationalKernel {n : ℕ}
    (π_q : Fin n → ℚ) :
    IsRationalDetailedBalanced (coalescingRationalKernel π_q) π_q := by
  intro a x
  dsimp [coalescingRationalKernel]
  exact mul_comm (π_q x) (π_q a)

/-- `swapRationalKernel3` satisfies `IsRationalDetailedBalanced` with respect to `uniformRationalProb3`. -/
theorem isRationalDetailedBalanced_swapRationalKernel3 :
    IsRationalDetailedBalanced swapRationalKernel3 uniformRationalProb3 := by
  intro _ _
  rfl

/-- `twoWayRationalKernel P₀ P₁ α_q` preserves `IsRationalDetailedBalanced`. -/
theorem isRationalDetailedBalanced_twoWayRationalKernel {n : ℕ}
    {P₀ P₁ : Fin n → Fin n → ℚ} {π_q : Fin n → ℚ} (α_q : ℚ)
    (h₀ : IsRationalDetailedBalanced P₀ π_q)
    (h₁ : IsRationalDetailedBalanced P₁ π_q) :
    IsRationalDetailedBalanced (twoWayRationalKernel P₀ P₁ α_q) π_q := by
  intro a x
  dsimp [twoWayRationalKernel]
  have h0 := h₀ a x
  have h1 := h₁ a x
  linear_combination (1 - α_q) * h0 + α_q * h1

/-- `lazyRationalKernel P α_q` preserves `IsRationalDetailedBalanced`. -/
theorem isRationalDetailedBalanced_lazyRationalKernel {n : ℕ}
    {P : Fin n → Fin n → ℚ} {π_q : Fin n → ℚ} (α_q : ℚ)
    (hP : IsRationalDetailedBalanced P π_q) :
    IsRationalDetailedBalanced (lazyRationalKernel P α_q) π_q :=
  isRationalDetailedBalanced_twoWayRationalKernel α_q
    (isRationalDetailedBalanced_identityRationalKernel π_q) hP

/-- `refreshRationalKernel P π_q α_q` preserves `IsRationalDetailedBalanced`. -/
theorem isRationalDetailedBalanced_refreshRationalKernel {n : ℕ}
    {P : Fin n → Fin n → ℚ} {π_q : Fin n → ℚ} (α_q : ℚ)
    (hP : IsRationalDetailedBalanced P π_q) :
    IsRationalDetailedBalanced (refreshRationalKernel P π_q α_q) π_q :=
  isRationalDetailedBalanced_twoWayRationalKernel α_q hP
    (isRationalDetailedBalanced_coalescingRationalKernel π_q)

/-! ## Part 2: Trace-Preservation Precision Budget & Rational-Cast Spectral/Phase Bridges -/

/-- Quantitative $t$-step trace preservation bound for any approximate $t$-step channel `Ψ_t`:
if every diagonal entry of `Ψ_t A - ((weightedLift S π)^[t]) A` has norm at most `δ_t`, then
`‖Matrix.trace (Ψ_t A) - Matrix.trace A‖ ≤ (n : ℝ) * δ_t`. -/
theorem iterated_channel_trace_norm_approx {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (t : ℕ) (Ψ_t : Operator n → Operator n) (δ_t : ℝ)
    (A : Operator n)
    (hdiag : ∀ x : Fin n, ‖(Ψ_t A - ((weightedLift S π)^[t]) A) x x‖ ≤ δ_t) :
    ‖Matrix.trace (Ψ_t A) - Matrix.trace A‖ ≤ (n : ℝ) * δ_t := by
  rw [iterated_channel_trace_approx S π t Ψ_t A]
  unfold Matrix.trace
  calc
    ‖∑ x : Fin n, Matrix.diag (Ψ_t A - ((weightedLift S π)^[t]) A) x‖ ≤
        ∑ x : Fin n, ‖(Ψ_t A - ((weightedLift S π)^[t]) A) x x‖ :=
      norm_sum_le Finset.univ _
    _ ≤ ∑ _x : Fin n, δ_t := Finset.sum_le_sum (fun x _ => hdiag x)
    _ = (n : ℝ) * δ_t := by
      simp [Finset.sum_const, nsmul_eq_mul]

/-- Precision-budgeted $t$-step trace preservation bound under
`trajectoryCompilationPrecision t B_M K ≤ k`:
bounds `‖Matrix.trace (Ψ_t A) - Matrix.trace A‖` by both `(n : ℝ) * (1 / 2 : ℝ) ^ (K + 1)`
and `(n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (K + 1)`. -/
theorem iterated_channel_trace_precision_budget {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    {t B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision t B_M K ≤ k)
    (Ψ_t : Operator n → Operator n) (δ_t : ℝ)
    (hδ_t : δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))))
    (A : Operator n)
    (hdiag : ∀ x : Fin n, ‖(Ψ_t A - ((weightedLift S π)^[t]) A) x x‖ ≤ δ_t) :
    ‖Matrix.trace (Ψ_t A) - Matrix.trace A‖ ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (K + 1) ∧
    ‖Matrix.trace (Ψ_t A) - Matrix.trace A‖ ≤ (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (K + 1) := by
  have hbudget : δ_t ≤ (1 / 2 : ℝ) ^ (K + 1) :=
    hδ_t.trans (trajectoryCompilationPrecision_step_error_budget t B_M K k hk)
  have h1 : ‖Matrix.trace (Ψ_t A) - Matrix.trace A‖ ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (K + 1) :=
    (iterated_channel_trace_norm_approx S π t Ψ_t δ_t A hdiag).trans
      (mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg n))
  have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [sq]
    exact_mod_cast Nat.le_mul_self n
  have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (K + 1) := by positivity
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_right hn_sq hpow)⟩

/-- Direct Poincaré inequality for any coupling `S_ref` whose one-copy kernel casts
`refreshRationalKernel P π_q α_q`:
`(α_q : ℝ) * stationaryVariance π.prob f ≤ dirichletForm S_ref π.prob f`. -/
theorem poincare_inequality_of_refreshRationalCast {n : ℕ}
    (S S_ref : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (hP_ref : ∀ a x : Fin n, (refreshRationalKernel P π_q α_q a x : ℝ) = S_ref.kernel a x)
    (f : Fin n → ℝ) :
    (α_q : ℝ) * stationaryVariance π.prob f ≤ dirichletForm S_ref π.prob f := by
  have hker : S_ref.kernel = (refreshSource S π (α_q : ℝ) hα0 hα1).kernel := by
    ext a x
    rw [← hP_ref a x, refreshRationalKernel_cast S π P hP π_q hπ α_q hα0 hα1 a x]
  have hdir :
      dirichletForm S_ref π.prob f =
        dirichletForm (refreshSource S π (α_q : ℝ) hα0 hα1) π.prob f := by
    simp only [dirichletForm, hker]
  rw [hdir]
  exact poincare_inequality_refreshSource S π (α_q : ℝ) hα0 hα1 f

/-- Direct $t$-step $L^2(\pi)$ variance contraction for any coupling `S_ref` whose one-copy kernel
casts `refreshRationalKernel P π_q α_q`:
`stationaryVariance π.prob (iterKernelAct S_ref t f) ≤ (1 - (α_q : ℝ)) ^ (2 * t) * stationaryVariance π.prob f`. -/
theorem stationaryVariance_iterKernelAct_of_refreshRationalCast {n : ℕ}
    (S S_ref : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (hP_ref : ∀ a x : Fin n, (refreshRationalKernel P π_q α_q a x : ℝ) = S_ref.kernel a x)
    (t : ℕ) (f : Fin n → ℝ) :
    stationaryVariance π.prob (iterKernelAct S_ref t f) ≤
      (1 - (α_q : ℝ)) ^ (2 * t) * stationaryVariance π.prob f := by
  have hker : S_ref.kernel = (refreshSource S π (α_q : ℝ) hα0 hα1).kernel := by
    ext a x
    rw [← hP_ref a x, refreshRationalKernel_cast S π P hP π_q hπ α_q hα0 hα1 a x]
  have hiter :
      ∀ (m : ℕ) (a x : Fin n),
        iterKernel S_ref m a x = iterKernel (refreshSource S π (α_q : ℝ) hα0 hα1) m a x := by
    intro m
    induction m with
    | zero =>
      intro a x
      rfl
    | succ m ih =>
      intro a x
      simp only [iterKernel_succ, hker, ih]
  have hact :
      iterKernelAct S_ref t f =
        iterKernelAct (refreshSource S π (α_q : ℝ) hα0 hα1) t f := by
    ext x
    simp only [iterKernelAct, hiter t _ x]
  rw [hact]
  exact stationaryVariance_iterKernelAct_refreshSource_le S π (α_q : ℝ) hα0 hα1 t f

/-- Exact $t$-step squared Frobenius norm decay `2 * (1 - (α_q : ℝ)) ^ (2 * t)` for any zero-mean
`S`-fixed pure phase projector `phaseProjector π z` under rational-refresh coupling casts. -/
theorem refreshRationalCast_phase_iterate_frobenius_sq_re_of_sum_zero {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    {z : Fin n → ℂ} (hz : UnitPhases z)
    (hmean : ∑ x : Fin n, (π.prob x : ℂ) * z x = 0)
    (hphase : weightedLift S π (phaseProjector π z) = phaseProjector π z)
    (t : ℕ) :
    let S_ref := refreshSource S π (α_q : ℝ) hα0 hα1
    let π_ref := refreshLaw S π (α_q : ℝ) hα0 hα1
    (Matrix.trace
      ((((weightedLift S_ref π_ref)^[t]) (phaseProjector π z - sourceTarget π)).conjTranspose *
        (((weightedLift S_ref π_ref)^[t]) (phaseProjector π z - sourceTarget π)))).re =
      2 * (1 - (α_q : ℝ)) ^ (2 * t) ∧
    (Matrix.trace
      ((((weightedLift S_ref π_ref)^[t]) (phaseProjector π z) - sourceTarget π_ref).conjTranspose *
        (((weightedLift S_ref π_ref)^[t]) (phaseProjector π z) - sourceTarget π_ref))).re =
      2 * (1 - (α_q : ℝ)) ^ (2 * t) := by
  dsimp only
  have hsub :
      ((weightedLift (refreshSource S π (α_q : ℝ) hα0 hα1)
          (refreshLaw S π (α_q : ℝ) hα0 hα1))^[t])
          (phaseProjector π z - sourceTarget π) =
        ((weightedLift (refreshSource S π (α_q : ℝ) hα0 hα1)
          (refreshLaw S π (α_q : ℝ) hα0 hα1))^[t]) (phaseProjector π z) -
          sourceTarget (refreshLaw S π (α_q : ℝ) hα0 hα1) := by
    rw [weightedLift_iter_sub]
    congr 1
    exact weightedLift_iter_sourceTarget
      (refreshSource S π (α_q : ℝ) hα0 hα1) (refreshLaw S π (α_q : ℝ) hα0 hα1) t
  have h2 := refreshSource_phase_iterate_frobenius_sq_re_of_sum_zero
    S π (α_q : ℝ) hα0 hα1 hz hmean hphase t
  dsimp only at h2
  refine ⟨?_, h2⟩
  rwa [hsub]

/-! ## Part 3: Master Shared-Register Poincaré, Variance, Phase, and KMS Synthesis -/

/-- Flagship Wave 14A master synthesis for `refreshSource S π (α_q : ℝ) hα0 hα1` on the shared
physical register:
at `t := quantitativeMixingSteps N_ε B_c (K + 1)` under
`trajectoryCompilationPrecision t B_M K ≤ k`, unifies:
1. Rational and real detailed balance + complete positivity,
2. Zero quantum queries, legality, unitarity, and explicit gate bill for `allStatesCompiledBank`,
3. Cumulative sector-block and effective-coupling precision `≤ (1 / 2) ^ (K + 1)`,
4. Total physical-to-stationary half-trace distance `≤ (1 / 2) ^ K`,
5. Multi-step compiled KMS diagonal symmetry within `(‖π_x‖ + ‖π_a‖) * (1 / 2) ^ (K + 1)` and
   trace preservation within `n ^ 2 * (1 / 2) ^ (K + 1)`,
6. Rational Poincaré inequality `(α_q : ℝ) * stationaryVariance π.prob f ≤ dirichletForm S_ref π.prob f`,
   `(1 - α_q) ^ (2 * t)` classical variance contraction, and quantum-to-classical diagonal observable bridge,
7. Exact `2 * (1 - α_q) ^ (2 * t)` quantum phase-deviation squared Frobenius norm decay. -/
theorem sharedRationalRefreshPoincareAndKMS_master_synthesis
    {R : Type*} [Fintype R] [DecidableEq R]
    {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hCP : CompletelyPositive (weightedMap S π))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (π_q : Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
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
    (IsRationalDetailedBalanced (refreshRationalKernel P π_q α_q) π_q ∧
      S_ref.DetailedBalanced π.prob ∧
      CompletelyPositive (weightedMap S_ref π_ref)) ∧
    (finiteWordLegal (sharedWidth s r q) w = true ∧
      finiteCodeWordMatrix (sharedWidth s r q) w ∈
        Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
      U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
      QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
      GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
        n * (2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q)) ∧
    ((∀ o' o : Fin (2 ^ s),
        (t : ℝ) *
          ((2 : ℝ) ^ B_M *
            ‖(sharedSectorBlock s r q o'.val o.val (finiteCodeWordMatrix (sharedWidth s r q) w) -
                sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖) ≤
          (1 / 2 : ℝ) ^ (K + 1)) ∧
      (∀ a b x y : Fin n,
        (t : ℝ) *
          ((2 : ℝ) ^ B_M *
            |compiledStepCoupling S_ref hn_r checked a b x y - S_ref.coupling a b x y|) ≤
          (1 / 2 : ℝ) ^ (K + 1))) ∧
    ((t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
      Matrix.traceNorm (((weightedLift S_ref π_ref)^[t]) A - sourceTarget π) / 2 ≤
        (1 / 2 : ℝ) ^ (K + 1) ∧
      Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
        (1 / 2 : ℝ) ^ K) ∧
    (∀ (Ψ_t : Operator n → Operator n) (δ_t : ℝ),
      δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
      (∀ a x : Fin n,
        ‖(Ψ_t (Matrix.single x x (1 : ℂ)) -
            ((weightedLift S_ref π_ref)^[t]) (Matrix.single x x (1 : ℂ))) a a‖ ≤ δ_t →
        ‖(Ψ_t (Matrix.single a a (1 : ℂ)) -
            ((weightedLift S_ref π_ref)^[t]) (Matrix.single a a (1 : ℂ))) x x‖ ≤ δ_t →
        ‖(π.prob x : ℂ) * Ψ_t (Matrix.single x x (1 : ℂ)) a a -
          (π.prob a : ℂ) * Ψ_t (Matrix.single a a (1 : ℂ)) x x‖ ≤
          (‖(π.prob x : ℂ)‖ + ‖(π.prob a : ℂ)‖) * (1 / 2 : ℝ) ^ (K + 1)) ∧
      (∀ B : Operator n,
        (∀ x : Fin n, ‖(Ψ_t B - ((weightedLift S_ref π_ref)^[t]) B) x x‖ ≤ δ_t) →
        ‖Matrix.trace (Ψ_t B) - Matrix.trace B‖ ≤
          (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (K + 1))) ∧
    (∀ f : Fin n → ℝ,
      dirichletForm S_ref π.prob f =
        (1 - (α_q : ℝ)) * dirichletForm S π.prob f +
          (α_q : ℝ) * stationaryVariance π.prob f ∧
      (α_q : ℝ) * stationaryVariance π.prob f ≤ dirichletForm S_ref π.prob f ∧
      stationaryVariance π.prob (iterKernelAct S_ref t f) ≤
        (1 - (α_q : ℝ)) ^ (2 * t) * stationaryVariance π.prob f ∧
      ∀ x : Fin n,
        ((weightedLift S_ref π_ref)^[t])
            (Matrix.diagonal (fun a => (π.prob a : ℂ) * (f a : ℂ))) x x =
          (π.prob x : ℂ) * (iterKernelAct S_ref t f x : ℂ)) ∧
    (∀ z : Fin n → ℂ, UnitPhases z →
      ∑ x : Fin n, (π.prob x : ℂ) * z x = 0 →
      weightedLift S π (phaseProjector π z) = phaseProjector π z →
      (Matrix.trace
        ((((weightedLift S_ref π_ref)^[t]) (phaseProjector π z - sourceTarget π)).conjTranspose *
          (((weightedLift S_ref π_ref)^[t]) (phaseProjector π z - sourceTarget π)))).re =
        2 * (1 - (α_q : ℝ)) ^ (2 * t)) := by
  dsimp only
  have hDB : S.DetailedBalanced π.prob :=
    detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q
  have hDB_ref : (refreshSource S π (α_q : ℝ) hα0 hα1).DetailedBalanced π.prob :=
    detailedBalanced_refreshSource S π (α_q : ℝ) hα0 hα1 hDB
  have hsyn := sharedRationalMultiStepKMSAndSpectral_refresh_synthesis (R := R)
    S π hDB hCP C P π_q hC hP hπ α_q hα0 hα1 hk T hT s q hq hs hn_s checked hchk
    hN hC0 hCB hmass A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  dsimp only at hsyn
  rcases hsyn with ⟨_, _, _, _, _, _, _, _, _, hCP_ref, _, hleg, hunitW, hunitU,
    hqueries, hgate, herr_blk, hcoupl, hstep_err, hideal_mix, _, hphys_mix⟩
  refine ⟨⟨isRationalDetailedBalanced_refreshRationalKernel α_q hDB_q, hDB_ref, hCP_ref⟩,
    ⟨hleg, hunitW, hunitU, hqueries, hgate⟩,
    ⟨herr_blk, hcoupl⟩,
    ⟨hstep_err, hideal_mix, hphys_mix⟩,
    fun Ψ_t δ_t hδ_t =>
      ⟨iterated_channel_diagonal_kms_precision_budget
          (refreshSource S π (α_q : ℝ) hα0 hα1) (refreshLaw S π (α_q : ℝ) hα0 hα1)
          hDB_ref hk Ψ_t δ_t hδ_t,
       fun B hdiag =>
         (iterated_channel_trace_precision_budget
           (refreshSource S π (α_q : ℝ) hα0 hα1) (refreshLaw S π (α_q : ℝ) hα0 hα1)
           hk Ψ_t δ_t hδ_t B hdiag).2⟩,
    fun f =>
      ⟨dirichletForm_refreshSource S π (α_q : ℝ) hα0 hα1 f,
       poincare_inequality_of_refreshRationalCast
         S (refreshSource S π (α_q : ℝ) hα0 hα1) π P π_q hP hπ α_q hα0 hα1
         (refreshRationalKernel_cast S π P hP π_q hπ α_q hα0 hα1) f,
       stationaryVariance_iterKernelAct_of_refreshRationalCast
         S (refreshSource S π (α_q : ℝ) hα0 hα1) π P π_q hP hπ α_q hα0 hα1
         (refreshRationalKernel_cast S π P hP π_q hπ α_q hα0 hα1)
         (quantitativeMixingSteps N_ε B_c (K + 1)) f,
       fun x => weightedLift_iter_diagonal_classical_observable
         (refreshSource S π (α_q : ℝ) hα0 hα1) (refreshLaw S π (α_q : ℝ) hα0 hα1)
         (quantitativeMixingSteps N_ε B_c (K + 1)) f x⟩,
    fun z hz hmean hphase =>
      (refreshRationalCast_phase_iterate_frobenius_sq_re_of_sum_zero
        S π α_q hα0 hα1 hz hmean hphase (quantitativeMixingSteps N_ε B_c (K + 1))).1⟩

/-- Concrete `Fin 3` instantiation of `sharedRationalRefreshPoincareAndKMS_master_synthesis`
for `refreshSwapRationalCoupling3 α_q` (`swapSource3`, `swapLaw3`, `B_c = 2`, `C_dom = 3 ≤ 2 ^ 2`):
combines exact $m$-step pair survival `if x = y then 0 else (1 - α_q) ^ m` with all 7 master
conclusions of `sharedRationalRefreshPoincareAndKMS_master_synthesis` at
`t := quantitativeMixingSteps N_ε 2 (K + 1)`. -/
theorem sharedRationalRefreshSwap3_poincare_and_kms_synthesis
    {R : Type*} [Fintype R] [DecidableEq R]
    {D : ℕ} (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    {N_ε B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision (quantitativeMixingSteps N_ε 2 (K + 1)) B_M K ≤ k)
    (T : RoundedTargets 3)
    (hT : compileTargets 3 (refreshSwapRationalCoupling3 α_q)
      (refreshSwapRationalKernel3 α_q) k = some T)
    (s q : ℕ) (hq : sharedFullBankSelectorBits 3 T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (hn_s : 3 ≤ 2 ^ s)
    (checked : Fin 3 → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin 3, compileCheckedBlock T k x = some (checked x))
    (hN : (1 : ℝ) ≤ (N_ε : ℝ) * (α_q : ℝ))
    (A : Operator 3) (hA : A.PosSemidef) (htr : Matrix.trace A = 1)
    (Enc : Operator 3 →ₗ[ℂ] Operator D)
    (hEnc : ∀ B : Operator 3, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
    (Φ_step : Operator D →ₗ[ℂ] Operator D)
    (hcontract : ∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X)
    (δ_step : ℝ)
    (hlocal : ∀ m : ℕ,
      Matrix.traceNorm
          (Φ_step
              (Enc (((weightedLift (refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1)
                (refreshLaw swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1))^[m]) A)) -
            Enc (((weightedLift (refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1)
              (refreshLaw swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1))^[m + 1]) A)) / 2 ≤
        δ_step)
    (hδ_step : δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) :
    let S_ref := refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1
    let π_ref := refreshLaw swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1
    let r := T.registerBits
    let hn_r : 3 ≤ 2 ^ r :=
      (compileTargets_endpoint 3 (refreshSwapRationalCoupling3 α_q)
        (refreshSwapRationalKernel3 α_q) k T hT).2.2.2.2.1
    let w := allStatesBankWord s r q checked
    let U := allStatesBankIdealMatrix s r q checked
    let t := quantitativeMixingSteps N_ε 2 (K + 1)
    (∀ (m : ℕ) (x y : Fin 3),
      SourcePair.survival S_ref m x y = if x = y then 0 else (1 - (α_q : ℝ)) ^ m) ∧
    (IsRationalDetailedBalanced (refreshSwapRationalKernel3 α_q) uniformRationalProb3 ∧
      S_ref.DetailedBalanced swapLaw3.prob ∧
      CompletelyPositive (weightedMap S_ref π_ref)) ∧
    (finiteWordLegal (sharedWidth s r q) w = true ∧
      finiteCodeWordMatrix (sharedWidth s r q) w ∈
        Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
      U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
      QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
      GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
        3 * (2 * (32 * s + 1) + 2 * 3 * sharedOuterReflectionMaxBill r q)) ∧
    ((∀ o' o : Fin (2 ^ s),
        (t : ℝ) *
          ((2 : ℝ) ^ B_M *
            ‖(sharedSectorBlock s r q o'.val o.val (finiteCodeWordMatrix (sharedWidth s r q) w) -
                sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖) ≤
          (1 / 2 : ℝ) ^ (K + 1)) ∧
      (∀ a b x y : Fin 3,
        (t : ℝ) *
          ((2 : ℝ) ^ B_M *
            |compiledStepCoupling S_ref hn_r checked a b x y - S_ref.coupling a b x y|) ≤
          (1 / 2 : ℝ) ^ (K + 1))) ∧
    ((t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
      Matrix.traceNorm (((weightedLift S_ref π_ref)^[t]) A - sourceTarget swapLaw3) / 2 ≤
        (1 / 2 : ℝ) ^ (K + 1) ∧
      Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget swapLaw3)) / 2 ≤
        (1 / 2 : ℝ) ^ K) ∧
    (∀ (Ψ_t : Operator 3 → Operator 3) (δ_t : ℝ),
      δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
      (∀ a x : Fin 3,
        ‖(Ψ_t (Matrix.single x x (1 : ℂ)) -
            ((weightedLift S_ref π_ref)^[t]) (Matrix.single x x (1 : ℂ))) a a‖ ≤ δ_t →
        ‖(Ψ_t (Matrix.single a a (1 : ℂ)) -
            ((weightedLift S_ref π_ref)^[t]) (Matrix.single a a (1 : ℂ))) x x‖ ≤ δ_t →
        ‖(swapLaw3.prob x : ℂ) * Ψ_t (Matrix.single x x (1 : ℂ)) a a -
          (swapLaw3.prob a : ℂ) * Ψ_t (Matrix.single a a (1 : ℂ)) x x‖ ≤
          (‖(swapLaw3.prob x : ℂ)‖ + ‖(swapLaw3.prob a : ℂ)‖) * (1 / 2 : ℝ) ^ (K + 1)) ∧
      (∀ B : Operator 3,
        (∀ x : Fin 3, ‖(Ψ_t B - ((weightedLift S_ref π_ref)^[t]) B) x x‖ ≤ δ_t) →
        ‖Matrix.trace (Ψ_t B) - Matrix.trace B‖ ≤
          (3 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (K + 1))) ∧
    (∀ f : Fin 3 → ℝ,
      dirichletForm S_ref swapLaw3.prob f =
        (1 - (α_q : ℝ)) * dirichletForm swapSource3 swapLaw3.prob f +
          (α_q : ℝ) * stationaryVariance swapLaw3.prob f ∧
      (α_q : ℝ) * stationaryVariance swapLaw3.prob f ≤ dirichletForm S_ref swapLaw3.prob f ∧
      stationaryVariance swapLaw3.prob (iterKernelAct S_ref t f) ≤
        (1 - (α_q : ℝ)) ^ (2 * t) * stationaryVariance swapLaw3.prob f ∧
      ∀ x : Fin 3,
        ((weightedLift S_ref π_ref)^[t])
            (Matrix.diagonal (fun a => (swapLaw3.prob a : ℂ) * (f a : ℂ))) x x =
          (swapLaw3.prob x : ℂ) * (iterKernelAct S_ref t f x : ℂ)) ∧
    (∀ z : Fin 3 → ℂ, UnitPhases z →
      ∑ x : Fin 3, (swapLaw3.prob x : ℂ) * z x = 0 →
      weightedLift swapSource3 swapLaw3 (phaseProjector swapLaw3 z) = phaseProjector swapLaw3 z →
      (Matrix.trace
        ((((weightedLift S_ref π_ref)^[t])
            (phaseProjector swapLaw3 z - sourceTarget swapLaw3)).conjTranspose *
          (((weightedLift S_ref π_ref)^[t])
            (phaseProjector swapLaw3 z - sourceTarget swapLaw3)))).re =
        2 * (1 - (α_q : ℝ)) ^ (2 * t)) := by
  dsimp only
  have hmass : ∀ x : Fin 3, 1 ≤ (3 : ℝ) * swapLaw3.prob x := by
    intro x
    norm_num [swapLaw3]
  have hsyn := sharedRationalRefreshPoincareAndKMS_master_synthesis (R := R)
    swapSource3 swapLaw3 swapSource3_completelyPositive
    swapRationalCoupling3 swapRationalKernel3 uniformRationalProb3
    swapRationalCoupling3_cast swapRationalKernel3_cast uniformRationalProb3_cast
    isRationalDetailedBalanced_swapRationalKernel3
    α_q hα0 hα1 hk T hT s q hq hs hn_s checked hchk hN
    (C_dom := 3) (by norm_num) (by norm_num) hmass
    A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  exact ⟨survival_refreshSource_eq_pow_of_no_coalescence
      swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1 swapSource3_no_coalescence,
    hsyn⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (IsRationalDetailedBalanced
   detailedBalanced_of_isRationalDetailedBalanced
   isRationalDetailedBalanced_iff_detailedBalanced
   isRationalDetailedBalanced_identityRationalKernel
   isRationalDetailedBalanced_coalescingRationalKernel
   isRationalDetailedBalanced_swapRationalKernel3
   isRationalDetailedBalanced_twoWayRationalKernel
   isRationalDetailedBalanced_lazyRationalKernel
   isRationalDetailedBalanced_refreshRationalKernel
   iterated_channel_trace_norm_approx
   iterated_channel_trace_precision_budget
   poincare_inequality_of_refreshRationalCast
   stationaryVariance_iterKernelAct_of_refreshRationalCast
   refreshRationalCast_phase_iterate_frobenius_sq_re_of_sum_zero
   sharedRationalRefreshPoincareAndKMS_master_synthesis
   sharedRationalRefreshSwap3_poincare_and_kms_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export DyadicPattern
  (IsRationalDetailedBalanced
   detailedBalanced_of_isRationalDetailedBalanced
   isRationalDetailedBalanced_iff_detailedBalanced
   isRationalDetailedBalanced_identityRationalKernel
   isRationalDetailedBalanced_coalescingRationalKernel
   isRationalDetailedBalanced_swapRationalKernel3
   isRationalDetailedBalanced_twoWayRationalKernel
   isRationalDetailedBalanced_lazyRationalKernel
   isRationalDetailedBalanced_refreshRationalKernel
   iterated_channel_trace_norm_approx
   iterated_channel_trace_precision_budget
   poincare_inequality_of_refreshRationalCast
   stationaryVariance_iterKernelAct_of_refreshRationalCast
   refreshRationalCast_phase_iterate_frobenius_sq_re_of_sum_zero
   sharedRationalRefreshPoincareAndKMS_master_synthesis
   sharedRationalRefreshSwap3_poincare_and_kms_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (IsRationalDetailedBalanced
   detailedBalanced_of_isRationalDetailedBalanced
   isRationalDetailedBalanced_iff_detailedBalanced
   isRationalDetailedBalanced_identityRationalKernel
   isRationalDetailedBalanced_coalescingRationalKernel
   isRationalDetailedBalanced_swapRationalKernel3
   isRationalDetailedBalanced_twoWayRationalKernel
   isRationalDetailedBalanced_lazyRationalKernel
   isRationalDetailedBalanced_refreshRationalKernel
   iterated_channel_trace_norm_approx
   iterated_channel_trace_precision_budget
   poincare_inequality_of_refreshRationalCast
   stationaryVariance_iterKernelAct_of_refreshRationalCast
   refreshRationalCast_phase_iterate_frobenius_sq_re_of_sum_zero
   sharedRationalRefreshPoincareAndKMS_master_synthesis
   sharedRationalRefreshSwap3_poincare_and_kms_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (IsRationalDetailedBalanced
   detailedBalanced_of_isRationalDetailedBalanced
   isRationalDetailedBalanced_iff_detailedBalanced
   isRationalDetailedBalanced_identityRationalKernel
   isRationalDetailedBalanced_coalescingRationalKernel
   isRationalDetailedBalanced_swapRationalKernel3
   isRationalDetailedBalanced_twoWayRationalKernel
   isRationalDetailedBalanced_lazyRationalKernel
   isRationalDetailedBalanced_refreshRationalKernel
   iterated_channel_trace_norm_approx
   iterated_channel_trace_precision_budget
   poincare_inequality_of_refreshRationalCast
   stationaryVariance_iterKernelAct_of_refreshRationalCast
   refreshRationalCast_phase_iterate_frobenius_sq_re_of_sum_zero
   sharedRationalRefreshPoincareAndKMS_master_synthesis
   sharedRationalRefreshSwap3_poincare_and_kms_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
