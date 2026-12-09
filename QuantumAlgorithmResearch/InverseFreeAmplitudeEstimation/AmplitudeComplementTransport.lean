import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonBlockModel
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality

/-! # Complementary target and scalar report transport

The target is the square root of the actual projected branch mass. Complementing
the target uses physical normalization and conservation of its two outcomes.
The scalar report clamps to the promised interval before taking the complementary
square root. These interfaces make no sampling or query-complexity claim.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open Qatlib Matrix

/-- Complementary physical amplitudes, for an arbitrary orthogonal projector. -/
theorem poisson_complement_amplitude {I : Type*} [Fintype I] [DecidableEq I]
    (Pi U : Matrix I I ℂ) (hPi : IsOrthogonalProjector Pi)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) (v : Qatlib.Foundations.PureStateMath.QState I) (hv : Qatlib.Foundations.PureStateMath.Normalized v) :
    poissonBlockAmplitude (1 - Pi) v U =
      Real.sqrt (1 - (poissonBlockAmplitude Pi v U) ^ 2) := by
  have hmass := projectiveBranchMass_add hPi (ApplyGate U v)
  change branchMass (ApplyGate (1 - Pi) (ApplyGate U v)) +
    branchMass (ApplyGate Pi (ApplyGate U v)) =
      Qatlib.Foundations.PureStateMath.MeasureProb (ApplyGate U v) Finset.univ at hmass
  rw [measureProb_univ (normalized_applyGate hU hv)] at hmass
  unfold poissonBlockAmplitude
  rw [Real.sq_sqrt (branchMass_nonneg _)]
  congr 1
  linarith only [hmass]

/-- A total scalar report, including observations outside the promise interval. -/
noncomputable def poissonComplementReport (alpha beta x : ℝ) : ℝ :=
  Real.sqrt (1 - (max alpha (min beta x)) ^ 2)

private theorem clamp_error (alpha beta a x : ℝ) (halpha : alpha ≤ a)
    (hbeta : a ≤ beta) : |max alpha (min beta x) - a| ≤ |x - a| := by
  by_cases hlo : x ≤ alpha
  · rw [min_eq_right (hlo.trans (halpha.trans hbeta)), max_eq_left hlo,
      abs_of_nonpos (sub_nonpos.mpr halpha),
      abs_of_nonpos (sub_nonpos.mpr (hlo.trans halpha))]
    linarith only [hlo]
  · have hax : alpha ≤ x := le_of_lt (lt_of_not_ge hlo)
    by_cases hhi : beta ≤ x
    · rw [min_eq_left hhi, max_eq_right (halpha.trans hbeta),
        abs_of_nonneg (sub_nonneg.mpr hbeta),
        abs_of_nonneg (sub_nonneg.mpr (hbeta.trans hhi))]
      linarith only [hhi]
    · rw [min_eq_right (le_of_lt (lt_of_not_ge hhi)), max_eq_right hax]

/-- Clamping never worsens the input error; the positive complementary endpoint
controls the squared-difference denominator uniformly on the promised interval. -/
theorem poisson_complement_report_error (alpha beta a x epsilon : ℝ)
    (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (halpha : alpha ≤ a) (hbeta : a ≤ beta) (he : 0 ≤ epsilon)
    (herr : |x - a| ≤ epsilon) :
    |poissonComplementReport alpha beta x - Real.sqrt (1 - a ^ 2)| ≤
      (beta / Real.sqrt (1 - beta ^ 2)) * epsilon := by
  let b := max alpha (min beta x)
  have hbeta0 : 0 ≤ beta := (ha.trans hab).le
  have ha0 : 0 ≤ a := ha.le.trans halpha
  have hb0 : 0 ≤ b := ha.le.trans (le_max_left _ _)
  have hbupper : b ≤ beta :=
    max_le hab.le (min_le_left _ _)
  have hclose : |b - a| ≤ epsilon :=
    (clamp_error alpha beta a x halpha hbeta).trans herr
  have hbetasq : beta ^ 2 < 1 := by
    nlinarith [mul_pos (sub_pos.mpr hb) (by linarith : 0 < 1 + beta)]
  have hasq : a ^ 2 ≤ beta ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hbeta) (add_nonneg hbeta0 ha0)]
  have hbsq : b ^ 2 ≤ beta ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hbupper) (add_nonneg hbeta0 hb0)]
  have hra : 0 ≤ 1 - a ^ 2 := by linarith
  have hrb : 0 ≤ 1 - b ^ 2 := by linarith
  have hrbeta : 0 < 1 - beta ^ 2 := by linarith
  have hs : 0 < Real.sqrt (1 - beta ^ 2) := Real.sqrt_pos.2 hrbeta
  have hsa : Real.sqrt (1 - beta ^ 2) ≤ Real.sqrt (1 - a ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsb : Real.sqrt (1 - beta ^ 2) ≤ Real.sqrt (1 - b ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsum : 2 * Real.sqrt (1 - beta ^ 2) ≤
      Real.sqrt (1 - b ^ 2) + Real.sqrt (1 - a ^ 2) := by
    linarith only [hsa, hsb]
  have hfactor :
      |Real.sqrt (1 - b ^ 2) - Real.sqrt (1 - a ^ 2)| *
        (Real.sqrt (1 - b ^ 2) + Real.sqrt (1 - a ^ 2)) =
      |b - a| * (b + a) := by
    calc
      _ = |(Real.sqrt (1 - b ^ 2) - Real.sqrt (1 - a ^ 2)) *
          (Real.sqrt (1 - b ^ 2) + Real.sqrt (1 - a ^ 2))| := by
        rw [abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _))]
      _ = |(Real.sqrt (1 - b ^ 2)) ^ 2 -
          (Real.sqrt (1 - a ^ 2)) ^ 2| := by congr 1; ring
      _ = |a ^ 2 - b ^ 2| := by
        rw [Real.sq_sqrt hrb, Real.sq_sqrt hra]
        congr 1
        ring
      _ = |a - b| * (a + b) := by
        rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring,
          abs_mul, abs_of_nonneg (add_nonneg ha0 hb0)]
      _ = |b - a| * (b + a) := by rw [abs_sub_comm a b, add_comm a b]
  have hproduct : |b - a| * (b + a) ≤ 2 * beta * epsilon := by
    calc
      _ ≤ epsilon * (b + a) :=
        mul_le_mul_of_nonneg_right hclose (add_nonneg hb0 ha0)
      _ ≤ epsilon * (2 * beta) :=
        mul_le_mul_of_nonneg_left (by linarith only [hbupper, hbeta]) he
      _ = 2 * beta * epsilon := by ring
  have hcross :
      |Real.sqrt (1 - b ^ 2) - Real.sqrt (1 - a ^ 2)| *
        Real.sqrt (1 - beta ^ 2) ≤ beta * epsilon := by
    have hden := mul_le_mul_of_nonneg_left hsum
      (abs_nonneg (Real.sqrt (1 - b ^ 2) - Real.sqrt (1 - a ^ 2)))
    rw [hfactor] at hden
    nlinarith only [hden, hproduct]
  change |Real.sqrt (1 - b ^ 2) - Real.sqrt (1 - a ^ 2)| ≤ _
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hs).2 hcross

/-- Complementing an interior interval reverses its endpoints and stays interior. -/
theorem poisson_complement_interval (alpha beta : ℝ) (ha : 0 < alpha)
    (hab : alpha < beta) (hb : beta < 1) :
    0 < Real.sqrt (1 - beta ^ 2) ∧
      Real.sqrt (1 - beta ^ 2) < Real.sqrt (1 - alpha ^ 2) ∧
      Real.sqrt (1 - alpha ^ 2) < 1 := by
  have hbeta0 : 0 < beta := ha.trans hab
  have hbetasq : beta ^ 2 < 1 := by
    nlinarith [mul_pos (sub_pos.mpr hb) (by linarith : 0 < 1 + beta)]
  have halphasq : alpha ^ 2 < beta ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hab) (by linarith : 0 < beta + alpha)]
  have hrbeta : 0 ≤ 1 - beta ^ 2 := by linarith
  have hralpha : 0 ≤ 1 - alpha ^ 2 := by linarith
  refine ⟨Real.sqrt_pos.2 (by linarith),
    Real.sqrt_lt_sqrt hrbeta (by linarith), ?_⟩
  calc
    Real.sqrt (1 - alpha ^ 2) < Real.sqrt 1 :=
      Real.sqrt_lt_sqrt hralpha (by nlinarith [sq_pos_of_pos ha])
    _ = 1 := Real.sqrt_one

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
