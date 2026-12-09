import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileFFTAccuracy
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RegularizedFFTResidual
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ZeroMarginFFT
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ConstantProfileFFT
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileFFTSampling
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileFFTCost
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileSchwarz
import Qatlib.Concepts.LaurentPolys.ProfileFftBound.ProfileHelpers.AnnulusFourierDecay
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileRadius
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NormalizedFloor
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileSamplingBudget
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileLogSeries
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HalfSpectrumError
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HalfSpectrumSemantics
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.AnnulusFFTError
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RegularizedFFTSemantics
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileInterpolation
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.Consumers
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ConvexCertificate
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ConvexCoefficients
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.WrongRoot
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.SaturatedSharpness
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.CountedProgram
import Qatlib.Concepts.LaurentPolys.ProfileFftBound.ProfileHelpers.PositiveLaurentOuterFactor
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryMultiplicity
import Qatlib.Concepts.LaurentPolys.ProfileFftBound.ProfileHelpers.PositiveLaurentAnnulus
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ConvexConsumers
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileFloorResidual
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.MassCertificate
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RegularizedCoefficients
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BudgetVariance
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.EvenProfileLog
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentGram
import Qatlib.Concepts.NativeNumerics.NlfftPipeline.NonlinearFourierSU2
open Qatlib.Concepts.NativeNumerics.NlfftPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! Complete frozen types and actual finite-data/Bool-filter consumers.
These tests do not assert that the full zero-margin FFT endpoint is solved. -/
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.QSPZeroMarginDeflationRegression
open Polynomial Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

-- G1, including every parameter, hypothesis, constant and the same actual matrix.
example :
    ∀ (P R : Polynomial ℂ) (t s : ℂ) (H : ℂ → ℝ) (B ε ρ : ℝ),
      ‖t‖ = 1 → ‖s‖ = 1 → ‖s - t‖ ≤ ρ →
      0 ≤ B → 0 ≤ ε → 0 ≤ ρ →
      (∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 + ‖z - t‖ ^ 2 * H z = 1) →
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ H z ∧ H z ≤ B) →
      (∀ z : ℂ, ‖z‖ = 1 → |‖R.eval z‖ ^ 2 - H z| ≤ ε) →
      ∀ z : ℂ, ‖z‖ = 1 →
        circleResidual P ((X - C s) * R) z ≤ 4 * ε + 4 * B * ρ ∧
        ‖(circleCompletion P ((X - C s) * R) z)ᴴ *
            circleCompletion P ((X - C s) * R) z - 1‖ ≤ 4 * ε + 4 * B * ρ :=
  root_profile_perturbation

-- G2, without silently adding a multiplicity or uniform gap premise.
example :
    (∀ a : ℝ, 0 < a → a < 1 →
      (profileInput a).natDegree ≤ 2 ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        ‖(profileInput a).eval z‖ ≤ 1 ∧
        (‖(profileInput a).eval z‖ = 1 ↔ z = 1) ∧
        0 < profileValue a z ∧
        ‖(profileInput a).eval z‖ ^ 2 + ‖z - 1‖ ^ 2 * profileValue a z = 1)) ∧
    (∀ κ : ℝ, 0 < κ → ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      profileValue a (-1) < κ * profileValue a 1) := profile_gap_obstruction

-- G3, including the boundary parameter zero and every exact-completion gauge.
example :
    (∀ u : ℝ, 0 ≤ u → u < 1 → BoundaryCanonical (sharpInput u) (sharpFactor u) 1 ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        ‖(sharpInput u).eval z - (sharpInput 0).eval z‖ ≤ sharpDelta u) ∧
      ‖(sharpInput u).eval 1 - (sharpInput 0).eval 1‖ = sharpDelta u ∧
      sharpT u ^ 2 = sharpDelta u * (2 - sharpDelta u)) ∧
    (∀ (u : ℝ) (R S : Polynomial ℂ), 0 ≤ u → u < 1 →
      (∀ z : ℂ, ‖z‖ = 1 → ‖(sharpInput u).eval z‖ ^ 2 + ‖R.eval z‖ ^ 2 = 1) →
      (∀ z : ℂ, ‖z‖ = 1 → ‖(sharpInput 0).eval z‖ ^ 2 + ‖S.eval z‖ ^ 2 = 1) →
      ‖R.eval 1 - S.eval 1‖ = sharpT u) ∧
    (∀ L : ℝ, 0 ≤ L → ∃ u : ℝ, 0 < u ∧ u < 1 ∧
      L * sharpDelta u < sharpT u) := exact_completion_sharpness

-- G4: finite rational input, not an unknown-complement/root certificate.
example :
    ∀ (n : ℕ) (p : Fin (n + 2) → ℚ), convexAccept p = true →
      convexRootLocator p = some 1 ∧ (convexInput p).natDegree ≤ n + 1 ∧
      (0 : ℝ) < (p 0 : ℝ) * (p 1 : ℝ) ∧
      convexProfile p 1 = (convexBudget p : ℝ) ∧
      ∀ z : ℂ, ‖z‖ = 1 →
        (p 0 : ℝ) * (p 1 : ℝ) ≤ convexProfile p z ∧
        convexProfile p z ≤ (convexBudget p : ℝ) ∧
        ‖(convexInput p).eval z‖ ^ 2 + ‖z - 1‖ ^ 2 * convexProfile p z = 1 ∧
        ‖(convexInput p).eval z‖ ≤ 1 ∧
        (‖(convexInput p).eval z‖ = 1 ↔ z = 1) := convex_input_certificate

-- G5: deliberately arbitrary signed rational input, no acceptance hypothesis.
example :
    ∀ (n : ℕ) (p : Fin (n + 2) → ℚ) (z : ℂ), ‖z‖ = 1 →
      Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval (fun l => (convexProfileCoefficients p l : ℝ)) z =
        ((convexProfile p z : ℝ) : ℂ) := convex_profile_coefficients_correct

-- G6: no assumed positivity or regularity of the hypothetical profile.
example :
    ∀ s : ℂ, ‖s‖ = 1 → s ≠ 1 →
      ¬ ∃ H : ℂ → ℝ, ∀ z : ℂ, ‖z‖ = 1 →
        ‖(sharpInput 0).eval z‖ ^ 2 + ‖z - s‖ ^ 2 * H z = 1 :=
  wrong_root_exact_profile_impossible

-- G7: true canonical instances exclude vacuity; lower bound covers every exact pair.
example :
    ∀ L : ℝ, 0 ≤ L → ∃ a b : ℝ,
      0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧
      (∃ R S : Polynomial ℂ, BoundaryCanonical (profileInput a) R 2 ∧
        BoundaryCanonical (profileInput b) S 2) ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        ‖(profileInput a).eval z - (profileInput b).eval z‖ ≤ |a - b|) ∧
      ‖(profileInput a).eval (-1) - (profileInput b).eval (-1)‖ = |a - b| ∧
      (∀ R S : Polynomial ℂ,
        (∀ z : ℂ, ‖z‖ = 1 → ‖(profileInput a).eval z‖ ^ 2 + ‖R.eval z‖ ^ 2 = 1) →
        (∀ z : ℂ, ‖z‖ = 1 → ‖(profileInput b).eval z‖ ^ 2 + ‖S.eval z‖ ^ 2 = 1) →
        L * |a - b| < ‖R.eval (-1) - S.eval (-1)‖) :=
  saturated_completion_not_lipschitz

-- G8: real finite data need not have nonnegative individual coefficients.
example :
    ∀ (m : ℕ) (c : Fin (m + 1) → ℝ) (κ : ℝ), 0 < κ →
      (∀ z : ℂ, ‖z‖ = 1 → κ ≤ (Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z).re) →
      ∃ R : Polynomial ℂ, R.natDegree ≤ m ∧
        0 < (R.eval 0).re ∧ (R.eval 0).im = 0 ∧
        (∀ z : ℂ, ‖z‖ ≤ 1 → R.eval z ≠ 0) ∧
        (∀ z : ℂ, ‖z‖ = 1 →
          Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z = ((‖R.eval z‖ ^ 2 : ℝ) : ℂ)) :=
  Qatlib.Concepts.LaurentPolys.ProfileFftBound.PositiveLaurentOuterFactor.positive_laurent_outer_factor_exists

-- G9: actual cleared defect, exact order and complete circle-zero classification.
example :
    ∀ a : ℝ, 0 < a → a < 1 →
      let D : Polynomial ℂ := X ^ 2 - profileInput a * conjRevN 2 (profileInput a)
      D = -((X - C (1 : ℂ)) ^ 2) *
        (C ((((1 - a) / 4 : ℝ) : ℂ)) * X ^ 2 +
          C ((((2 - a ^ 2) / 4 : ℝ) : ℂ)) * X + C ((((1 - a) / 4 : ℝ) : ℂ))) ∧
      D.rootMultiplicity (1 : ℂ) = 2 ∧
      (∀ z : ℂ, ‖z‖ = 1 → (D.eval z = 0 ↔ z = 1)) :=
  profile_boundary_multiplicity

-- G10: one actual execution simultaneously carries correct output and counters.
example :
    ∀ (n : ℕ) (p : Fin (n + 2) → ℚ),
      (convexCoefficientsRun p).value = List.ofFn (convexProfileCoefficients p) ∧
      (convexCoefficientsRun p).multiplications = (n + 1) * (n + 2) / 2 ∧
      (convexCoefficientsRun p).additions = (n + 1) * (n + 2) / 2 + 2 * (n + 1) :=
  convex_coefficients_run_certificate

-- G11: literal mass and circle gap, retaining degree zero and both radial sides.
example :
    ∀ (m : ℕ) (c : Fin (m + 1) → ℝ) (κ r : ℝ),
      (∀ i, 0 ≤ c i) → 0 < κ → 1 < r →
      (∀ z : ℂ, ‖z‖ = 1 → κ ≤ (Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z).re) →
      let M := c 0 + 2 * ∑ i : Fin (m + 1), if i.val = 0 then 0 else c i
      M * (r ^ m - 1) ≤ κ / 2 →
      ∀ z : ℂ, r⁻¹ ≤ ‖z‖ → ‖z‖ ≤ r →
        ‖Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z -
          Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c (z / (‖z‖ : ℂ))‖ ≤ M * (r ^ m - 1) ∧
        κ / 2 ≤ (Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z).re := Qatlib.Concepts.LaurentPolys.ProfileFftBound.PositiveLaurentAnnulus.positive_profile_annulus

-- Actual finite acceptance/locator and executed arithmetic ledger, proved in the kernel.
private theorem half_input_accept : convexAccept (![1 / 2, 1 / 2] : Fin 2 → ℚ) = true := by
  let p : Fin 2 → ℚ := ![1 / 2, 1 / 2]
  change decide ((∀ i : Fin 2, 0 ≤ p i) ∧ (∑ i : Fin 2, p i) = 1 ∧
    0 < p 0 ∧ 0 < p 1) = true
  norm_num [p, Fin.forall_fin_two, Fin.sum_univ_two]
example : convexAccept (![1 / 2, 1 / 2] : Fin 2 → ℚ) = true := half_input_accept
example : convexRootLocator (![1 / 2, 1 / 2] : Fin 2 → ℚ) = some 1 := by
  unfold convexRootLocator
  rw [half_input_accept]
  rfl
example : convexRootLocator (![1, 0] : Fin 2 → ℚ) = none := by
  norm_num [convexRootLocator, convexAccept, Nat.zero_add, Fin.forall_fin_two, Fin.sum_univ_two]
example : convexRootLocator (![2, -1] : Fin 2 → ℚ) = none := by decide
example : (convexCoefficientsRun (![1 / 2, 1 / 2] : Fin 2 → ℚ)).value = [1 / 4] := by
  norm_num [convexCoefficientsRun, convexAutocorrelationRun, convexSuffixRun,
    ratTraverse, ratSum, ratBind, ratReturn, ratAdd, ratMul, List.range_succ, Fin.ofNat]
example : (convexCoefficientsRun (![1 / 2, 1 / 2] : Fin 2 → ℚ)).multiplications = 1 := by decide
example : (convexCoefficientsRun (![1 / 2, 1 / 2] : Fin 2 → ℚ)).additions = 3 := by decide
example : (convexCoefficientsRun (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℚ)).value =
    [3 / 8, 1 / 16] := by
  norm_num [convexCoefficientsRun, convexAutocorrelationRun, convexSuffixRun,
    ratTraverse, ratSum, ratBind, ratReturn, ratAdd, ratMul, List.range_succ, Fin.ofNat]
example : (convexCoefficientsRun (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℚ)).multiplications = 3 := by decide
example : (convexCoefficientsRun (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℚ)).additions = 7 := by decide

-- The limiting input is admitted with an actual exact unitary matrix, not a formal placeholder.
example : circleCompletion (sharpInput 0) (sharpFactor 0) 1 ∈ Matrix.unitaryGroup Bool ℂ :=
  (exact_completion_filter_endpoint 0 (by norm_num) (by norm_num)).1
example : (circleCompletion (sharpInput (1 / 2)) (sharpFactor (1 / 2)) 1 *ᵥ
    (fun b : Bool => if b then 0 else 1)) =
      (fun b : Bool => if b then (4 / 5 : ℂ) else (3 / 5 : ℂ)) := by
  have h := (exact_completion_filter_endpoint (1 / 2) (by norm_num) (by norm_num)).2
  norm_num [sharpT, sharpA] at h
  exact h

-- Degree-one/profile-constant input is admitted by the same canonical/filter bridge.
example : ∃ R : Polynomial ℂ, R.natDegree ≤ 0 ∧
    BoundaryCanonical (convexInput (![1 / 2, 1 / 2] : Fin 2 → ℚ)) ((1 - X) * R) 1 ∧
    ∀ z : ℂ, ‖z‖ = 1 →
      circleCompletion (convexInput (![1 / 2, 1 / 2] : Fin 2 → ℚ)) ((1 - X) * R) z ∈
        Matrix.unitaryGroup Bool ℂ := convex_profile_actual_filter 0 _ half_input_accept

example (p : Fin 3 → ℚ) (z : ℂ) (hz : ‖z‖ = 1) :
    Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval (fun l => ((convexCoefficientsVectorRun p).value l : ℝ)) z =
      ((convexProfile p z : ℝ) : ℂ) := convex_coefficients_run_laurent_correct 1 p z hz

-- G12: original P and H remain unchanged, including the root-error budget.
example :
    ∀ (P R : Polynomial ℂ) (t s : ℂ) (H : ℂ → ℝ) (B ε η ρ : ℝ),
      ‖t‖ = 1 → ‖s‖ = 1 → ‖s - t‖ ≤ ρ →
      0 ≤ B → 0 ≤ ε → 0 ≤ η → 0 ≤ ρ →
      (∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 + ‖z - t‖ ^ 2 * H z = 1) →
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ H z ∧ H z ≤ B) →
      (∀ z : ℂ, ‖z‖ = 1 → |‖R.eval z‖ ^ 2 - (H z + η)| ≤ ε) →
      ∀ z : ℂ, ‖z‖ = 1 →
        circleResidual P ((X - C s) * R) z ≤ 4 * (ε + η) + 4 * B * ρ ∧
        ‖(circleCompletion P ((X - C s) * R) z)ᴴ *
          circleCompletion P ((X - C s) * R) z - 1‖ ≤ 4 * (ε + η) + 4 * B * ρ :=
  profile_floor_residual

-- G13: properties of the actual returned vector, not a supplied certificate.
example :
    ∀ (n : ℕ) (p : Fin (n + 2) → ℚ), convexAccept p = true →
      let c : Fin (n + 1) → ℝ := fun l => ((convexCoefficientsVectorRun p).value l : ℝ)
      (∀ l, 0 ≤ c l) ∧
      (c 0 + 2 * (∑ l : Fin (n + 1), if l.val = 0 then 0 else c l)) = (convexBudget p : ℝ) ∧
      0 < (convexBudget p : ℝ) := convex_run_mass_certificate

-- G14: signed regularization keeps algebraic semantics without claiming positivity.
example :
    ∀ (n : ℕ) (p : Fin (n + 2) → ℚ) (η : ℚ),
      (regularizedConvexCoefficientsRun p η).value =
        Function.update (convexProfileCoefficients p) 0 (convexProfileCoefficients p 0 + η) ∧
      (regularizedConvexCoefficientsRun p η).multiplications = (n + 1) * (n + 2) / 2 ∧
      (regularizedConvexCoefficientsRun p η).additions =
        (n + 1) * (n + 2) / 2 + 2 * (n + 1) + 1 ∧
      (∀ z : ℂ, ‖z‖ = 1 → Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval
        (fun l => ((regularizedConvexCoefficientsRun p η).value l : ℝ)) z =
        ((convexProfile p z + (η : ℝ) : ℝ) : ℂ)) := regularized_convex_coefficients_run_certificate

-- G15: exact variance, the sharper mean-dependent bound, and degree-only bound.
example :
    ∀ (n : ℕ) (p : Fin (n + 2) → ℚ), convexAccept p = true →
      let μ : ℝ := ∑ i, (p i : ℝ) * (i.val : ℝ)
      (convexBudget p : ℝ) = (∑ i, (p i : ℝ) * (i.val : ℝ) ^ 2) - μ ^ 2 ∧
      (convexBudget p : ℝ) ≤ μ * (((n + 1 : ℕ) : ℝ) - μ) ∧
      (convexBudget p : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ 2) / 4 := convex_budget_variance

-- G16: principal profile log, not principal outer-factor log.
example :
    ∀ (m : ℕ) (c : Fin (m + 1) → ℝ) (α r : ℝ),
      (∀ i, 0 ≤ c i) → 0 < α → α ≤ 1 → 1 < r →
      (c 0 + 2 * ∑ i : Fin (m + 1), if i.val = 0 then 0 else c i) = 1 →
      (∀ z : ℂ, ‖z‖ = 1 → α ≤ (Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z).re) →
      r ^ m - 1 ≤ α / 2 →
      let S : Set ℂ := {z | r⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ r}
      AnalyticOnNhd ℂ (fun z => Complex.log (Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z)) S ∧
      (∀ z ∈ S, ‖Complex.log (Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z)‖ ≤
        Real.log (2 / α) + Real.pi / 2) := positive_profile_log_analytic

-- G17: only the real part of the radial difference is second order.
example :
    ∀ (m : ℕ) (c : Fin (m + 1) → ℝ) (κ r : ℝ),
      (∀ i, 0 ≤ c i) → 1 < r →
      (∀ u : ℂ, ‖u‖ = 1 → κ ≤ (Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c u).re) →
      let M := c 0 + 2 * ∑ i : Fin (m + 1), if i.val = 0 then 0 else c i
      ∀ z : ℂ, r⁻¹ ≤ ‖z‖ → ‖z‖ ≤ r →
        |(Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z).re -
          (Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c (z / (‖z‖ : ℂ))).re| ≤
          M * (Real.cosh ((m : ℝ) * Real.log r) - 1) ∧
        κ - M * (Real.cosh ((m : ℝ) * Real.log r) - 1) ≤
          (Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z).re ∧
        ‖Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z‖ ≤ M * Real.cosh ((m : ℝ) * Real.log r) :=
  symmetric_profile_second_order_annulus

-- Actual one-bin update incurs exactly one additional rational addition.
example : (regularizedConvexCoefficientsRun (![1 / 2, 1 / 2] : Fin 2 → ℚ) (1 / 8)).value 0 =
    3 / 8 := by
  norm_num [regularizedConvexCoefficientsRun, convexCoefficientsVectorRun,
    convexCoefficientsRun, convexAutocorrelationRun, convexSuffixRun,
    ratTraverse, ratSum, ratBind, ratReturn, ratAdd, ratMul, List.range_succ, Fin.ofNat]
example : (regularizedConvexCoefficientsRun (![1 / 2, 1 / 2] : Fin 2 → ℚ) (-1 / 4)).additions = 4 := by decide
example : (regularizedConvexCoefficientsRun (![1 / 2, 1 / 2] : Fin 2 → ℚ) (1 / 8)).multiplications = 1 := by decide

-- Constant-bandwidth log consumer survives arbitrary reciprocal radius.
example (r : ℝ) (hr : 1 < r) :
    AnalyticOnNhd ℂ (fun z => Complex.log (Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval (fun _ : Fin 1 => (1 : ℝ)) z))
      {z | r⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ r} := by
  exact (symmetric_profile_log_analytic 0 (fun _ : Fin 1 => 1) 1 r
    (by intro i; norm_num) (by norm_num) (by norm_num) hr
    (by simp) (by intro z _; simp [Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval]) (by simp)).1

-- BEGIN FROZEN FFT CONTRACT REGRESSIONS
-- Literal copies of the separately frozen propositions; no research-package imports.
section FrozenFFTContracts
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

-- G18: exact frozen type.
example :
  ∀ (n k : ℕ) (c : Fin (n + 1) → ℝ), 2 * n < 2 ^ k →
    ∀ j : Fin (2 ^ k),
      (profileFourierRun c k).profileSamples j =
        Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c
          ((Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)) ^ j.val) := profile_fourier_samples_correct

-- G19: exact frozen type.
example :
  ∀ (n k : ℕ) (c : Fin (n + 1) → ℝ),
    (profileFourierRun c k).multiplications = 4 * (k * 2 ^ k / 2) + 2 * 2 ^ k + 1 ∧
    (profileFourierRun c k).additions = 4 * k * 2 ^ k ∧
    (profileFourierRun c k).logarithms = 2 ^ k ∧
    (profileFourierRun c k).exponentials = 2 ^ k ∧
    (profileFourierOutput c k).natDegree ≤ n := profile_fourier_run_cost

-- G20: exact frozen type.
example :
  ∀ (m : ℕ) (c : Fin (m + 1) → ℝ) (κ : ℝ), 0 < κ →
    (∀ z : ℂ, ‖z‖ = 1 → κ ≤ (Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z).re) →
    ∃ R : Polynomial ℂ, R.natDegree ≤ m ∧
      0 < (R.eval 0).re ∧ (R.eval 0).im = 0 ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → R.eval z ≠ 0) ∧
      (∀ z : ℂ, ‖z‖ = 1 → Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z = ((‖R.eval z‖ ^ 2 : ℝ) : ℂ)) ∧
      (∀ z : ℂ, ‖z‖ < 1 → R.eval z = Complex.exp
        ((1 / (4 * Real.pi) : ℝ) •
          (∫ θ : ℝ in 0..2 * Real.pi,
            (Complex.exp (θ * Complex.I) + z) / (Complex.exp (θ * Complex.I) - z) *
              ((Real.log ((Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c (Complex.exp (θ * Complex.I))).re) : ℝ) : ℂ)))) := positive_profile_schwarz

-- G21: exact frozen type.
example :
  ∀ (f : ℂ → ℂ) (r B : ℝ), 1 < r → 0 ≤ B →
    let S : Set ℂ := {z | r⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ r}
    AnalyticOnNhd ℂ f S → (∀ z ∈ S, ‖f z‖ ≤ B) →
    let a : ℤ → ℂ := fourierCoeff (T := 2 * Real.pi)
      (fun θ : AddCircle (2 * Real.pi) => f (θ.toCircle : ℂ))
    (∀ k : ℤ, ‖a k‖ ≤ B / r ^ k.natAbs) ∧
    Summable (fun k : ℤ => ‖a k‖) ∧
    (∀ θ : AddCircle (2 * Real.pi),
      HasSum (fun k : ℤ => a k * fourier k θ) (f (θ.toCircle : ℂ))) := Qatlib.Concepts.LaurentPolys.ProfileFftBound.AnnulusFourierDecay.annulus_fourier_decay

-- G22: exact frozen type.
example :
  ∀ (m : ℕ) (α : ℝ), 0 < m → 0 < α → α ≤ 1 →
    let r := Real.exp (Real.sqrt α / (2 * (m : ℝ)))
    1 < r ∧ r ≤ 2 ∧
    Real.cosh ((m : ℝ) * Real.log r) ≤ 1 + α / 2 ∧
    Real.log r = Real.sqrt α / (2 * (m : ℝ)) ∧
    (r - 1)⁻¹ ≤ 2 * (m : ℝ) / Real.sqrt α := profile_sqrt_radius_choice

-- G23: exact frozen type.
example :
  ∀ (n : ℕ) (p : Fin (n + 2) → ℚ) (η : ℚ), convexAccept p = true → 0 < η →
    let v := (regularizedConvexCoefficientsRun p η).value
    let D : ℝ := ((convexBudget p + η : ℚ) : ℝ)
    let c : Fin (n + 1) → ℝ := fun l => (v l : ℝ) / D
    (∀ l, 0 ≤ (v l : ℝ)) ∧
    ((v 0 : ℝ) + 2 * (∑ l : Fin (n + 1), if l.val = 0 then 0 else (v l : ℝ))) = D ∧
    0 < D ∧ (∀ l, 0 ≤ c l) ∧
    (c 0 + 2 * (∑ l : Fin (n + 1), if l.val = 0 then 0 else c l)) = 1 ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z = ((((convexProfile p z + (η : ℝ)) / D : ℝ)) : ℂ) ∧
      (η : ℝ) / D ≤ (Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z).re ∧
      (Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z).re ≤ 1) := regularized_profile_normalized

-- G24: exact frozen type.
example :
  ∀ (m : ℕ) (ε : ℝ), 0 < m → 0 < ε → ε < 1 →
    let d : ℝ := ((m + 1 : ℕ) : ℝ)
    let α := ε / (3 * d ^ 2)
    let τ := ε / (18 * d ^ 3)
    let r := Real.exp (Real.sqrt α / (2 * (m : ℝ)))
    let C := Real.log (2 / α) + Real.pi / 2
    ∃ k : ℕ, 1 ≤ k ∧ 2 * m + 1 ≤ 2 ^ k ∧
      Nat.ceil (2 / Real.log r * Real.log (max 2 (4 * C / ((r - 1) * τ)))) ≤ 2 ^ k ∧
      ((2 ^ k : ℕ) : ℝ) ≤ 256 * (m : ℝ) * d / Real.sqrt ε *
        (1 + Real.log (d / Real.sqrt ε)) := profile_dyadic_sampling_budget

-- G25: exact frozen type.
example :
  ∀ (m : ℕ) (c : Fin (m + 1) → ℝ) (α r : ℝ),
    (∀ i, 0 ≤ c i) → 0 < α → α ≤ 1 → 1 < r →
    (c 0 + 2 * ∑ i : Fin (m + 1), if i.val = 0 then 0 else c i) = 1 →
    (∀ z : ℂ, ‖z‖ = 1 → α ≤ (Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z).re) →
    Real.cosh ((m : ℝ) * Real.log r) - 1 ≤ α / 2 →
    ∃ R : Polynomial ℂ, R.natDegree ≤ m ∧
      0 < (R.eval 0).re ∧ (R.eval 0).im = 0 ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → R.eval z ≠ 0) ∧
      (∀ z : ℂ, ‖z‖ = 1 → Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z = ((‖R.eval z‖ ^ 2 : ℝ) : ℂ)) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → Complex.exp (profileLogSeries c z) = R.eval z) := positive_profile_log_series_exp

-- G26: exact frozen type.
example :
  ∀ (K : ℕ) (ω : ℂ) (a : ℤ → ℂ) (samples : Fin (2 * K) → ℂ) (r B : ℝ),
    0 < K → IsPrimitiveRoot ω (2 * K) → ‖ω‖ = 1 →
    1 < r → r ≤ 2 → 0 ≤ B → Summable a →
    (∀ q : ℤ, ‖a q‖ ≤ B / r ^ q.natAbs) →
    (∀ l : Fin (2 * K), HasSum (fun q : ℤ => a q * ω ^ (q * l.val)) (samples l)) →
    ∀ j : ℕ,
      ‖discreteHalfSpectrum (2 * K) samples ω j - outerHalfSeries a (ω ^ j)‖ ≤
        4 * B / ((r - 1) * r ^ K) := discrete_half_spectrum_error

-- G27: exact frozen type.
example :
  (∀ (k : ℕ) (samples : Fin (2 ^ k) → ℂ) (j : Fin (2 ^ k)),
    let ω := Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)
    (sampleHalfProjectionRun k samples).1 j = discreteHalfSpectrum (2 ^ k) samples ω j.val) ∧
  (∀ (n k : ℕ) (c : Fin (n + 1) → ℝ),
    (profileFourierRun c k).coefficients =
      (radixTwoNormalisedFourier k (fun j => Complex.exp
        ((sampleHalfProjectionRun k
          (fun l => ((Real.log ((profileFourierRun c k).profileSamples l).re : ℝ) : ℂ))).1 j))).1) := half_projection_run_semantics

-- G28: exact frozen type.
example :
  ∀ (f : ℂ → ℂ) (r B : ℝ) (k K : ℕ),
    1 < r → r ≤ 2 → 0 ≤ B → 0 < K → 2 ^ k = 2 * K →
    let S : Set ℂ := {z | r⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ r}
    AnalyticOnNhd ℂ f S → (∀ z ∈ S, ‖f z‖ ≤ B) →
    let N : ℕ := 2 ^ k
    let ω := Complex.exp ((2 * Real.pi / (N : ℝ) : ℝ) * Complex.I)
    let a : ℤ → ℂ := fourierCoeff (T := 2 * Real.pi)
      (fun θ : AddCircle (2 * Real.pi) => f (θ.toCircle : ℂ))
    ∀ j : Fin N,
      ‖(sampleHalfProjectionRun k (fun l => f (ω ^ l.val))).1 j -
        outerHalfSeries a (ω ^ j.val)‖ ≤ 4 * B / ((r - 1) * r ^ K) := annulus_half_projection_error

-- G29: exact frozen type.
example :
  ∀ (n k : ℕ) (p : Fin (n + 2) → ℚ) (η : ℚ),
    convexAccept p = true → 0 < η → 2 * n < 2 ^ k →
    let v := (regularizedConvexCoefficientsRun p η).value
    let D : ℝ := ((convexBudget p + η : ℚ) : ℝ)
    let c : Fin (n + 1) → ℝ := fun l => (regularizedNormalizedCoefficients p η l : ℝ)
    regularizedProfileMass p η = convexBudget p + η ∧
    0 < regularizedProfileMass p η ∧
    (∀ l, c l = (v l : ℝ) / D) ∧
    (∀ j : Fin (2 ^ k),
      let z := (Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)) ^ j.val
      (profileFourierRun c k).profileSamples j = (((convexProfile p z + (η : ℝ)) / D : ℝ) : ℂ) ∧
      0 < ((profileFourierRun c k).profileSamples j).re ∧
      ((profileFourierRun c k).profileSamples j).im = 0) ∧
    (regularizedFFTOutput p η k).natDegree ≤ n + 1 ∧
    (regularizedFFTOutput p η k).eval 1 = 0 := regularized_fft_semantics

-- G30: exact frozen type.
example :
  ∀ (n k : ℕ) (R : Polynomial ℂ) (samples : Fin (2 ^ k) → ℂ) (δ : ℝ),
    0 ≤ δ → R.natDegree ≤ n → n + 1 ≤ 2 ^ k →
    let ω := Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)
    (∀ j : Fin (2 ^ k), ‖samples j - R.eval (ω ^ j.val)‖ ≤ δ) →
    let q := (radixTwoNormalisedFourier k samples).1
    let Qhat : Polynomial ℂ := ∑ l : Fin (n + 1),
      C (q (Fin.ofNat (2 ^ k) l.val)) * X ^ l.val
    (∀ l : Fin (2 ^ k), ‖q l - R.coeff l.val‖ ≤ δ) ∧
    Qhat.natDegree ≤ n ∧
    (∀ z : ℂ, ‖z‖ = 1 → ‖Qhat.eval z - R.eval z‖ ≤ ((n + 1 : ℕ) : ℝ) * δ) := actual_dft_polynomial_grid_error

end FrozenFFTContracts
-- END FROZEN FFT CONTRACT REGRESSIONS

-- BEGIN FINAL FFT ENDPOINT REGRESSIONS
-- Complete literal frozen types: actual inputs and actual output, without error certificates.

-- G31
example :
  ∀ (n k : ℕ) (c : Fin (n + 1) → ℝ) (α r τ : ℝ),
    (∀ i, 0 ≤ c i) → 0 < α → α ≤ 1 → 1 < r → r ≤ 2 →
    (c 0 + 2 * ∑ i : Fin (n + 1), if i.val = 0 then 0 else c i) = 1 →
    (∀ z : ℂ, ‖z‖ = 1 → α ≤ (Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z).re) →
    Real.cosh ((n : ℝ) * Real.log r) - 1 ≤ α / 2 →
    1 ≤ k → 2 * n < 2 ^ k → 0 ≤ τ → τ ≤ 1 / 2 →
    4 * (Real.log (2 / α) + Real.pi / 2) / ((r - 1) * r ^ (2 ^ k / 2)) ≤ τ →
    ∃ R : Polynomial ℂ, R.natDegree ≤ n ∧
      0 < (R.eval 0).re ∧ (R.eval 0).im = 0 ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → R.eval z ≠ 0) ∧
      (∀ z : ℂ, ‖z‖ = 1 → Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z = ((‖R.eval z‖ ^ 2 : ℝ) : ℂ)) ∧
      (∀ l : Fin (n + 1),
        ‖(profileFourierRun c k).coefficients (Fin.ofNat (2 ^ k) l.val) - R.coeff l.val‖ ≤ 2 * τ) ∧
      (profileFourierOutput c k).natDegree ≤ n ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        ‖(profileFourierOutput c k).eval z - R.eval z‖ ≤ 2 * (n + 1 : ℕ) * τ ∧
        |‖(profileFourierOutput c k).eval z‖ ^ 2 - (Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z).re| ≤
          (2 * (n + 1 : ℕ) * τ) * (2 + 2 * (n + 1 : ℕ) * τ)) := positive_profile_fft_accuracy

-- G32
example :
  ∀ (n k : ℕ) (p : Fin (n + 2) → ℚ) (η : ℚ) (α r τ : ℝ),
    convexAccept p = true → 0 < η →
    0 < α → α ≤ 1 → α ≤ (η : ℝ) / ((convexBudget p + η : ℚ) : ℝ) →
    1 < r → r ≤ 2 → Real.cosh ((n : ℝ) * Real.log r) - 1 ≤ α / 2 →
    1 ≤ k → 2 * n < 2 ^ k → 0 ≤ τ → τ ≤ 1 / 2 →
    4 * (Real.log (2 / α) + Real.pi / 2) / ((r - 1) * r ^ (2 ^ k / 2)) ≤ τ →
    let D : ℝ := ((convexBudget p + η : ℚ) : ℝ)
    let Δ : ℝ := 2 * (n + 1 : ℕ) * τ
    (regularizedFFTOutput p η k).natDegree ≤ n + 1 ∧
    (regularizedFFTOutput p η k).eval 1 = 0 ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (convexInput p) (regularizedFFTOutput p η k) z ≤
        4 * (D * Δ * (2 + Δ) + (η : ℝ)) ∧
      ‖(circleCompletion (convexInput p) (regularizedFFTOutput p η k) z)ᴴ *
        circleCompletion (convexInput p) (regularizedFFTOutput p η k) z - 1‖ ≤
        4 * (D * Δ * (2 + Δ) + (η : ℝ))) := regularized_fft_residual_bound

-- G33
example :
  ∀ (n : ℕ) (p : Fin (n + 2) → ℚ) (ε : ℚ),
    0 < n → convexAccept p = true → 0 < ε → ε < 1 →
    ∃ k : ℕ, 1 ≤ k ∧ 2 * n < 2 ^ k ∧
      ((2 ^ k : ℕ) : ℝ) ≤ 256 * (n : ℝ) * (n + 1 : ℕ) / Real.sqrt (ε : ℝ) *
        (1 + Real.log ((n + 1 : ℕ) / Real.sqrt (ε : ℝ))) ∧
      (regularizedFFTOutput p (ε / 8) k).natDegree ≤ n + 1 ∧
      (regularizedFFTOutput p (ε / 8) k).eval 1 = 0 ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        circleResidual (convexInput p) (regularizedFFTOutput p (ε / 8) k) z ≤ (ε : ℝ) ∧
        ‖(circleCompletion (convexInput p) (regularizedFFTOutput p (ε / 8) k) z)ᴴ *
          circleCompletion (convexInput p) (regularizedFFTOutput p (ε / 8) k) z - 1‖ ≤ (ε : ℝ)) := convex_zero_margin_fft_residual

-- G34
example :
  ∀ (p : Fin 2 → ℚ) (ε : ℚ), convexAccept p = true → 0 < ε →
    (regularizedFFTOutput p (ε / 8) 0).natDegree ≤ 1 ∧
    (regularizedFFTOutput p (ε / 8) 0).eval 1 = 0 ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (convexInput p) (regularizedFFTOutput p (ε / 8) 0) z ≤ (ε : ℝ) / 2 ∧
      ‖(circleCompletion (convexInput p) (regularizedFFTOutput p (ε / 8) 0) z)ᴴ *
        circleCompletion (convexInput p) (regularizedFFTOutput p (ε / 8) 0) z - 1‖ ≤ (ε : ℝ) / 2) := constant_profile_fft_residual

-- END FINAL FFT ENDPOINT REGRESSIONS

-- Concrete final consumers supply no root, factor, tail or accuracy certificate.
private theorem quadratic_input_accept :
    convexAccept (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℚ) = true := by
  let p : Fin 3 → ℚ := ![1 / 4, 1 / 2, 1 / 4]
  change decide ((∀ i : Fin 3, 0 ≤ p i) ∧ (∑ i : Fin 3, p i) = 1 ∧
    0 < p 0 ∧ 0 < p 1) = true
  norm_num [p, Fin.forall_fin_succ, Fin.sum_univ_succ]

example : ∃ k : ℕ,
    (regularizedFFTOutput (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℚ) (1 / 800) k).natDegree ≤ 2 ∧
    (regularizedFFTOutput (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℚ) (1 / 800) k).eval 1 = 0 ∧
    ∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (convexInput (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℚ))
        (regularizedFFTOutput (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℚ) (1 / 800) k) z ≤ 1 / 100 := by
  obtain ⟨k, _, _, _, hd, hroot, herr⟩ := convex_zero_margin_fft_residual 1
    (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℚ) (1 / 100)
    (by norm_num) quadratic_input_accept (by norm_num) (by norm_num)
  norm_num at hd hroot herr
  exact ⟨k, hd, hroot, fun z hz => (herr z hz).1⟩

example (z : ℂ) (hz : ‖z‖ = 1) :
    circleResidual (convexInput (![1 / 2, 1 / 2] : Fin 2 → ℚ))
      (regularizedFFTOutput (![1 / 2, 1 / 2] : Fin 2 → ℚ) (1 / 800) 0) z ≤ 1 / 200 := by
  have h := (constant_profile_fft_residual (![1 / 2, 1 / 2] : Fin 2 → ℚ)
    (1 / 100) half_input_accept (by norm_num)).2.2 z hz
  norm_num at h
  exact h.1

end Qatlib.Tests.QSPZeroMarginDeflationRegression
