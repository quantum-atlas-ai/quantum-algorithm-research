import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseFresh
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.AmplitudeCore.InvFreeSampling.BernoulliTail
open Qatlib.Concepts.AmplitudeCore.InvFreeSampling
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.SketchArith.SketchBuild
open Qatlib.Concepts.AmplitudeCore.InvFreeSampling

/-! # Finite statistics of the actual five-phase fresh experiment

Known calibration and batch parameters are fixed before the batch. The
bounds hold pointwise for the same unknown oracle U. When calibration is
random, these theorems are used conditional on its classical record, not
on the unconditional mixture. No ideal signal or independence is assumed.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators
variable {d : ℕ}

/-- Total signed empirical readout, using only the observed Boolean record. -/
noncomputable def fiveEmpiricalMean {n : ℕ} (omega : Fin n → Bool) : ℝ :=
  2 * Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg boolIndicator omega - 1

/-- The mean of the derived one-trial law is the real executed phase signal. -/
theorem five_basis_outcome_mean (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (p m zero : Fin d) (hpm : p ≠ m)
    (q : ℕ) (axis : Bool) :
    2 * (fiveBasisOutcomeLaw B U U0 hB hU hU0 p m zero hpm q axis).prob true - 1 =
      fivePhaseQuadrature axis
        (((B.conjTranspose * (U0.conjTranspose * U) * B) p p *
          star ((B.conjTranspose * (U0.conjTranspose * U) * B) m m))^q) :=
  five_basis_ramsey_mean B U U0 hB hU hU0 p m zero hpm q axis

/-- Finite Hoeffding, transported to actual fresh Born masses and the derived signal. -/
theorem five_fresh_signed_average_tail (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (p m zero : Fin d) (hpm : p ≠ m)
    (q : ℕ) (axis : Bool) (n : ℕ) (eta : ℝ)
    (hn : 0 < n) (heta : 0 < eta) (heta1 : eta < 1) :
    let z := (B.conjTranspose * (U0.conjTranspose * U) * B) p p *
      star ((B.conjTranspose * (U0.conjTranspose * U) * B) m m)
    (∑ omega ∈ Finset.univ.filter (fun omega : Fin n → Bool =>
      2 * Real.sqrt (Real.log (2 / eta) / (2 * (n : ℝ))) ≤
        |fiveEmpiricalMean omega - fivePhaseQuadrature axis (z^q)|),
      fiveFreshMass (fun _ => B) U U0 p m zero hpm (fun _ => q) (fun _ => axis) omega) ≤ eta := by
  let law := fiveBasisOutcomeLaw B U U0 hB hU hU0 p m zero hpm q axis
  let z := (B.conjTranspose * (U0.conjTranspose * U) * B) p p *
    star ((B.conjTranspose * (U0.conjTranspose * U) * B) m m)
  have hm : 2 * law.prob true - 1 = fivePhaseQuadrature axis (z^q) :=
    five_basis_outcome_mean B U U0 hB hU hU0 p m zero hpm q axis
  have ht := finite_iid_bounded_average_tail law boolIndicator n 1 eta hn
    (by norm_num) heta heta1 (by intro b; cases b <;> norm_num [boolIndicator])
  have he (omega : Fin n → Bool) :
      (2 * Real.sqrt (Real.log (2 / eta) / (2 * (n : ℝ))) ≤
        |fiveEmpiricalMean omega - fivePhaseQuadrature axis (z^q)|) ↔
      (Real.sqrt (Real.log (2 / eta) / (2 * (n : ℝ))) ≤
        |Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg boolIndicator omega - law.prob true|) := by
    rw [← hm, fiveEmpiricalMean]
    rw [show 2 * Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg boolIndicator omega - 1 - (2 * law.prob true - 1) =
      2 * (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg boolIndicator omega - law.prob true) by ring, abs_mul]
    norm_num
  dsimp only
  simp_rw [five_fresh_mass_law (fun _ => B) U U0 (fun _ => hB) hU hU0 p m zero hpm]
  change law.probEvent (fun omega : Fin n → Bool =>
    2 * Real.sqrt (Real.log (2 / eta) / (2 * (n : ℝ))) ≤
      |fiveEmpiricalMean omega - fivePhaseQuadrature axis (z^q)|) ≤ eta
  rw [probEvent_congr law _ _ he]
  simpa only [one_pow, one_mul, expect_boolIndicator] using ht

/-- Different known bases, powers and axes retain the actual product concentration bound. -/
theorem five_fresh_bounded_differences_tail {n : ℕ}
    (B : Fin n → Operator d) (U U0 : Operator d)
    (hB : ∀ i, B i ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (q : Fin n → ℕ) (axis : Fin n → Bool)
    (f : (Fin n → Bool) → ℝ) (c : Fin n → ℝ) (u : ℝ)
    (hc : ∀ i, 0 ≤ c i) (hs : 0 < ∑ i, (c i)^2) (hu : 0 < u)
    (hf : ∀ i omega tau, (∀ j, j ≠ i → omega j = tau j) → |f omega - f tau| ≤ c i) :
    let law := fiveFreshLaw B U U0 hB hU hU0 p m zero hpm q axis
    (∑ omega ∈ Finset.univ.filter (fun omega : Fin n → Bool => u ≤ |f omega - law.expect f|),
      fiveFreshMass B U U0 p m zero hpm q axis omega) ≤
        2 * Real.exp (-2 * u^2 / (∑ i, (c i)^2)) := by
  let laws := fun i => fiveBasisOutcomeLaw (B i) U U0 (hB i) hU hU0 p m zero hpm (q i) (axis i)
  have hm : (fiveFreshLaw B U U0 hB hU hU0 p m zero hpm q axis).expect f =
      (independentSampleLaw laws).expect f := by
    simp only [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.expect, fiveFreshLaw]
    simp_rw [five_fresh_mass_law B U U0 hB hU hU0 p m zero hpm]
    rfl
  dsimp only
  rw [hm]
  simp_rw [five_fresh_mass_law B U U0 hB hU hU0 p m zero hpm]
  exact (finite_product_bounded_differences_tail Bool n laws f c u hc hs hu hf).2

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
