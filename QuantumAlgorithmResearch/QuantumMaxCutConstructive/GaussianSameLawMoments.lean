import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianMeanIntegral
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianCorrelatedDensity
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianIndependentTail
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianScaledLaw
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.MixtureCertificate
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PriorCertificate
import Mathlib.MeasureTheory.Measure.MeasureSpace
set_option backward.isDefEq.respectTransparency false
/-!
# Unconditional same-law Gaussian direction mean and positive-part tail moment bounds

This module connects the Laplace--Fubini direction correlation mean identity
(`GaussianMeanIntegral`) and the six-dimensional density-dominance / spherical-cap
layer-cake tail chain (`GaussianCorrelatedDensity`, `GaussianDirectionCap`,
`GaussianDirectionCapRotation`, `GaussianIndependentTail`, `GaussianScaledLaw`)
under the **exact same correlated three-dimensional Gaussian pair law**
`GaussianPairModel.correlatedLaw (-r)`.

Both inputs `F = actualMean r` and `J = actualRouteTailMoment r` required by
`MixtureCertificate.negativeCorrelation_mixture_bound` (G10) are thereby
discharged as genuine expectations of functions of `directionInner` on the same
probability space `correlatedLaw (-r)` for all `r ∈ [0, 1]`, and the nonnegative
branch `MixtureCertificate.nonnegativeCorrelation_mixture_bound` (G11) is
similarly discharged on `correlatedLaw s` for all `s ∈ [0, 1/3]`.

No graph-level SDP feasibility, matching polytope membership, or finite-bit gate
compilation claim is made in this file.
-/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianSameLawMoments

open GaussianPairModel GaussianIndependentTail

noncomputable section

/-- The negated direction inner-product expectation under the actual
negative-correlated three-dimensional Gaussian pair law `correlatedLaw (-r)`. -/
def actualMean (r : ℝ) : ℝ := -directionCorrelation (-r)

/-- The paper-normalized positive-part tail gain expectation under the exact
same correlated Gaussian pair law `correlatedLaw (-r)`. -/
def actualTailMoment (u r : ℝ) : ℝ :=
  ∫ p, independentTailKernel u p ∂correlatedLaw (-r)

/-- The route-specific positive-part tail moment at entanglement parameter
`u = 7 / 25` under `correlatedLaw (-r)`. -/
def actualRouteTailMoment (r : ℝ) : ℝ := actualTailMoment (7 / 25) r

theorem actualMean_eq_neg_integral (r : ℝ) :
    actualMean r = -∫ p, directionInner p ∂correlatedLaw (-r) := rfl

theorem actualRouteTailMoment_eq_integral (r : ℝ) :
    actualRouteTailMoment r =
      ∫ p, max ((7 / 25 : ℝ) / 2 * ((1 + 7 / 25) * directionInner p - 1)) 0
        ∂correlatedLaw (-r) := rfl

theorem corrKernel_neg (r : ℝ) :
    CorrelationIntegral.corrKernel (-r) = CorrelationIntegral.corrKernel r := by
  funext u
  simp only [CorrelationIntegral.corrKernel, neg_sq]

theorem corrIntegral_neg (r : ℝ) :
    CorrelationIntegral.corrIntegral (-r) = -CorrelationIntegral.corrIntegral r := by
  unfold CorrelationIntegral.corrIntegral
  rw [corrKernel_neg]
  ring

/-- On the nondegenerate range `0 ≤ r < 1`, the actual negated direction mean
under `correlatedLaw (-r)` equals `CorrelationIntegral.corrIntegral r`. -/
theorem actualMean_eq_corrIntegral (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    actualMean r = CorrelationIntegral.corrIntegral r := by
  have habs : |-r| < 1 := by
    rw [abs_neg, abs_of_nonneg hr0]
    exact hr1
  unfold actualMean
  rw [GaussianMeanIntegral.directionCorrelation_eq_corrIntegral (-r) habs, corrIntegral_neg]
  ring

@[simp]
theorem actualMean_zero : actualMean 0 = 0 := by
  unfold actualMean
  simp [GaussianMeanLaplace.directionCorrelation_zero]

@[simp]
theorem actualMean_one : actualMean 1 = 1 := by
  unfold actualMean
  rw [directionCorrelation_neg_one, neg_neg]

/-- Across the entire closed interval `0 ≤ r ≤ 1` (including the degenerate
endpoint `r = 1`), the polynomial lower bound `correlationLower r` underbounds
the actual Gaussian direction mean `actualMean r`. -/
theorem correlationLower_le_actualMean (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    correlationLower r ≤ actualMean r := by
  rcases lt_or_eq_of_le hr1 with hlt | rfl
  · rw [actualMean_eq_corrIntegral r hr0 hlt]
    exact CorrelationIntegral.correlationLower_le_corrIntegral r hr0 hlt
  · rw [actualMean_one]
    unfold correlationLower
    norm_num

/-- Integrability of the bounded positive-part tail kernel under `correlatedLaw s`
for every correlation parameter `s : ℝ`. -/
theorem integrable_independentTailKernel_correlatedLaw (u : ℝ) (hu : 0 < u) (s : ℝ) :
    Integrable (independentTailKernel u) (correlatedLaw s) := by
  refine ⟨(measurable_independentTailKernel u).aestronglyMeasurable,
    HasFiniteIntegral.of_mem_Icc 0 (u ^ 2 / 2) ?_⟩
  exact Filter.Eventually.of_forall fun p =>
    ⟨independentTailKernel_nonneg u p, independentTailKernel_le u hu p⟩

theorem actualTailMoment_nonneg (u r : ℝ) : 0 ≤ actualTailMoment u r :=
  integral_nonneg (independentTailKernel_nonneg u)

/-- Measure-level dominance: the rescaled independent Gaussian law multiplied by
`densityFactor r` is dominated by the actual correlated Gaussian law `correlatedLaw (-r)`. -/
theorem scaledLaw_smul_le_correlatedLaw_neg (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ENNReal.ofReal (GaussianDominance.densityFactor r) • GaussianScaledLaw.scaledLaw r ≤
      correlatedLaw (-r) := by
  rw [GaussianScaledLaw.scaledLaw_withDensity r hr1,
    GaussianCorrelatedDensity.correlatedLaw_neg_withDensity r hr0 hr1,
    ← withDensity_smul' (ENNReal.ofReal (GaussianDominance.densityFactor r)) _
      ENNReal.ofReal_ne_top]
  apply withDensity_mono
  exact Filter.Eventually.of_forall fun p => by
    dsimp only [Pi.smul_apply, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (GaussianDominance.densityFactor_pos r hr0 hr1).le]
    exact ENNReal.ofReal_le_ofReal
      (GaussianDominance.scaledIndependentDensity_mul_factor_le_corrDensity r p.1 p.2 hr0 hr1)

/-- For every `u > 0` and `0 ≤ r < 1`, the positive-part tail moment under
`correlatedLaw (-r)` is at least `densityFactor r * (u^3 / (8 * (1 + u)))`. -/
theorem actualTailMoment_ge_densityFactor_mul (u r : ℝ)
    (hu : 0 < u) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    GaussianDominance.densityFactor r * (u ^ 3 / (8 * (1 + u))) ≤
      actualTailMoment u r := by
  have hmeas := scaledLaw_smul_le_correlatedLaw_neg r hr0 hr1
  have hnonneg : 0 ≤ᵐ[correlatedLaw (-r)] independentTailKernel u :=
    Filter.Eventually.of_forall (independentTailKernel_nonneg u)
  have hint : Integrable (independentTailKernel u) (correlatedLaw (-r)) :=
    integrable_independentTailKernel_correlatedLaw u hu (-r)
  have hmono := integral_mono_measure hmeas hnonneg hint
  rw [integral_smul_measure,
    ENNReal.toReal_ofReal (GaussianDominance.densityFactor_pos r hr0 hr1).le,
    smul_eq_mul] at hmono
  have hscale : (∫ p, independentTailKernel u p ∂GaussianScaledLaw.scaledLaw r) =
      u ^ 3 / (8 * (1 + u)) := by
    have htest := GaussianScaledLaw.integral_directionTest_scaledLaw r hr1
      (fun t => max (u / 2 * ((1 + u) * t - 1)) 0) (by fun_prop)
    exact htest.trans (independentTail_integral u hu)
  rw [hscale] at hmono
  exact hmono

/-- On the certificate interval `19/50 ≤ r ≤ 23/50`, the rational tail envelope
`tailMomentLower r` underbounds the actual tail moment `actualRouteTailMoment r`
under `correlatedLaw (-r)`. -/
theorem tailMomentLower_le_actualRouteTailMoment (r : ℝ)
    (hrL : 19 / 50 ≤ r) (hrU : r ≤ 23 / 50) :
    tailMomentLower r ≤ actualRouteTailMoment r := by
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r < 1 := by linarith
  have hdom := actualTailMoment_ge_densityFactor_mul (7 / 25) r (by norm_num) hr0 hr1
  have hfac := GaussianDominance.densityFactor_lower_three_fifths r hr0 hrU
  calc
    tailMomentLower r = ((3 / 5 : ℝ) * (1 - r) / (1 + r)) *
        ((7 / 25 : ℝ) ^ 3 / (8 * (1 + 7 / 25))) := by
      unfold tailMomentLower
      ring
    _ ≤ GaussianDominance.densityFactor r *
        ((7 / 25 : ℝ) ^ 3 / (8 * (1 + 7 / 25))) :=
      mul_le_mul_of_nonneg_right hfac (by norm_num)
    _ ≤ actualRouteTailMoment r := hdom

/-- Unconditional negative-correlation mixture bound evaluated on the actual
direction mean and positive-part tail moment of the same Gaussian pair law
`correlatedLaw (-r)`. -/
theorem sameLaw_negativeCorrelation_mixture_bound (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    idealRatio * (1 + 3 * r) ≤
      mixtureNumerator r (actualMean r) (actualRouteTailMoment r) :=
  negativeCorrelation_mixture_bound r (actualMean r) (actualRouteTailMoment r)
    hr0 hr1 (correlationLower_le_actualMean r hr0 hr1)
    (actualTailMoment_nonneg (7 / 25) r)
    (fun hlo hhi => tailMomentLower_le_actualRouteTailMoment r hlo hhi)

/-- Unconditional nonnegative-correlation mixture bound evaluated on the actual
Gaussian direction correlation `directionCorrelation s` of `correlatedLaw s`. -/
theorem sameLaw_nonnegativeCorrelation_mixture_bound (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 3) :
    idealRatio * (1 - 3 * s) ≤
      1 - (22 / 25) * (24 / 25) ^ 2 * directionCorrelation s :=
  nonnegativeCorrelation_mixture_bound s (directionCorrelation s)
    hs0 hs1 (GaussianMeanIntegral.directionCorrelation_le_self s hs0 hs1)

/-- Cubic majorant of `(1 - y)^{-1/2}` on `0 ≤ y ≤ 9 / 50`. -/
def inverseSqrtUpper (y : ℝ) : ℝ :=
  CorrelationIntegral.inverseSqrtTaylor y + y ^ 3 / 16

theorem inverseSqrtUpper_residue (y : ℝ) :
    (1 - y) * inverseSqrtUpper y ^ 2 - 1 =
      y ^ 3 * (8 - 39 * y - 15 * y ^ 2 - 9 * y ^ 3 - 9 * y ^ 4) / 64 := by
  unfold inverseSqrtUpper CorrelationIntegral.inverseSqrtTaylor
  ring

theorem one_div_sqrt_le_inverseSqrtUpper (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 9 / 50) :
    1 / Real.sqrt (1 - y) ≤ inverseSqrtUpper y := by
  have hrad : 0 < 1 - y := by linarith
  have hroot : 0 < Real.sqrt (1 - y) := Real.sqrt_pos.2 hrad
  have hy2 : y ^ 2 ≤ (9 / 50 : ℝ) ^ 2 := by nlinarith
  have hy3 : y ^ 3 ≤ (9 / 50 : ℝ) ^ 3 := by nlinarith
  have hy4 : y ^ 4 ≤ (9 / 50 : ℝ) ^ 4 := by nlinarith
  have hfac : 0 ≤ 8 - 39 * y - 15 * y ^ 2 - 9 * y ^ 3 - 9 * y ^ 4 := by linarith
  have hres : 0 ≤ y ^ 3 * (8 - 39 * y - 15 * y ^ 2 - 9 * y ^ 3 - 9 * y ^ 4) / 64 :=
    div_nonneg (mul_nonneg (pow_nonneg hy0 3) hfac) (by norm_num)
  have hpoly : 1 ≤ (1 - y) * inverseSqrtUpper y ^ 2 := by
    linarith [inverseSqrtUpper_residue y]
  have hup_nonneg : 0 ≤ inverseSqrtUpper y := by
    unfold inverseSqrtUpper CorrelationIntegral.inverseSqrtTaylor
    positivity
  have hprod_nonneg : 0 ≤ Real.sqrt (1 - y) * inverseSqrtUpper y :=
    mul_nonneg hroot.le hup_nonneg
  have hsq : 1 ≤ (Real.sqrt (1 - y) * inverseSqrtUpper y) ^ 2 := by
    calc
      (1 : ℝ) ≤ (1 - y) * inverseSqrtUpper y ^ 2 := hpoly
      _ = (Real.sqrt (1 - y) * inverseSqrtUpper y) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hrad.le]
  have hmul : 1 ≤ Real.sqrt (1 - y) * inverseSqrtUpper y := by
    nlinarith [sq_nonneg (Real.sqrt (1 - y) * inverseSqrtUpper y - 1)]
  exact (div_le_iff₀ hroot).2 (by simpa [mul_comm] using hmul)

def polynomialUpperKernel (r u : ℝ) : ℝ :=
  CorrelationIntegral.polynomialKernel r u + (r ^ 6 / 16) * u ^ 6 - (r ^ 6 / 16) * u ^ 8

theorem corrKernel_le_polynomialUpperKernel (r u : ℝ)
    (hr5 : r ^ 2 ≤ 9 / 50) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    CorrelationIntegral.corrKernel r u ≤ polynomialUpperKernel r u := by
  have hu2 : u ^ 2 ≤ 1 := CorrelationIntegral.square_le_one_of_mem_Icc u hu
  have hy0 : 0 ≤ r ^ 2 * u ^ 2 := mul_nonneg (sq_nonneg r) (sq_nonneg u)
  have hy1 : r ^ 2 * u ^ 2 ≤ 9 / 50 := by nlinarith [sq_nonneg r]
  have hweight : 0 ≤ 1 - u ^ 2 := by linarith
  have h := mul_le_mul_of_nonneg_left (one_div_sqrt_le_inverseSqrtUpper _ hy0 hy1) hweight
  have heq : (1 - u ^ 2) * inverseSqrtUpper (r ^ 2 * u ^ 2) = polynomialUpperKernel r u := by
    unfold polynomialUpperKernel inverseSqrtUpper CorrelationIntegral.polynomialKernel
    ring
  simpa only [CorrelationIntegral.corrKernel, div_eq_mul_inv, one_mul, heq] using h

theorem integral_polynomialUpperKernel (r : ℝ) :
    (∫ u in (0 : ℝ)..1, polynomialUpperKernel r u) =
      (2 / 3 : ℝ) * (1 + r ^ 2 / 10 + 9 * r ^ 4 / 280 + 6 * r ^ 6 / 336) := by
  have hp : IntervalIntegrable (CorrelationIntegral.polynomialKernel r) volume 0 1 :=
    (CorrelationIntegral.polynomialKernel_continuous r).intervalIntegrable 0 1
  have h6 : IntervalIntegrable (fun u : ℝ => (r ^ 6 / 16) * u ^ 6) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 6)).intervalIntegrable 0 1
  have h8 : IntervalIntegrable (fun u : ℝ => (r ^ 6 / 16) * u ^ 8) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 8)).intervalIntegrable 0 1
  unfold polynomialUpperKernel
  rw [intervalIntegral.integral_sub (hp.add h6) h8,
    intervalIntegral.integral_add hp h6,
    CorrelationIntegral.integral_polynomialKernel]
  simp only [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

theorem corrIntegral_le_polynomialUpper (r : ℝ) (hr0 : 0 ≤ r) (hr5 : r ^ 2 ≤ 9 / 50) :
    CorrelationIntegral.corrIntegral r ≤
      (4 * r / (31415926 / 10000000 : ℝ)) *
        ((2 / 3 : ℝ) * (1 + r ^ 2 / 10 + 9 * r ^ 4 / 280 + 6 * r ^ 6 / 336)) := by
  have hr1 : r < 1 := by nlinarith
  have hc : IntervalIntegrable (CorrelationIntegral.corrKernel r) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
      (CorrelationIntegral.corrKernel_continuousOn r hr0 hr1)
  have hu : IntervalIntegrable (polynomialUpperKernel r) volume 0 1 := by
    unfold polynomialUpperKernel
    exact (((CorrelationIntegral.polynomialKernel_continuous r).add
      (continuous_const.mul (continuous_id.pow 6))).sub
      (continuous_const.mul (continuous_id.pow 8))).intervalIntegrable 0 1
  have hint : (∫ u in (0 : ℝ)..1, CorrelationIntegral.corrKernel r u) ≤
      (2 / 3 : ℝ) * (1 + r ^ 2 / 10 + 9 * r ^ 4 / 280 + 6 * r ^ 6 / 336) := by
    rw [← integral_polynomialUpperKernel r]
    exact intervalIntegral.integral_mono_on (by norm_num) hc hu
      (fun u hu => corrKernel_le_polynomialUpperKernel r u hr5 hu)
  have hpi : (31415926 / 10000000 : ℝ) < Real.pi :=
    lt_trans (by norm_num) Real.pi_gt_d20
  have hscale_le : 4 * r / Real.pi ≤ 4 * r / (31415926 / 10000000 : ℝ) := by
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi.le
  have hscale_nonneg : 0 ≤ 4 * r / Real.pi :=
    div_nonneg (by positivity) Real.pi_pos.le
  have hB_nonneg : 0 ≤ (2 / 3 : ℝ) * (1 + r ^ 2 / 10 + 9 * r ^ 4 / 280 + 6 * r ^ 6 / 336) := by
    positivity
  unfold CorrelationIntegral.corrIntegral
  calc
    (4 * r / Real.pi) * ∫ u in (0 : ℝ)..1, CorrelationIntegral.corrKernel r u ≤
        (4 * r / Real.pi) *
          ((2 / 3 : ℝ) * (1 + r ^ 2 / 10 + 9 * r ^ 4 / 280 + 6 * r ^ 6 / 336)) :=
      mul_le_mul_of_nonneg_left hint hscale_nonneg
    _ ≤ (4 * r / (31415926 / 10000000 : ℝ)) *
          ((2 / 3 : ℝ) * (1 + r ^ 2 / 10 + 9 * r ^ 4 / 280 + 6 * r ^ 6 / 336)) :=
      mul_le_mul_of_nonneg_right hscale_le hB_nonneg

/-- Discharges the Gaussian correlation interval hypothesis of `PriorCertificate`
for the actual Gaussian direction correlation at `r₀ = 4193 / 10000`. -/
theorem priorRadius_actualMean_mem_interval :
    PriorCertificate.correlationLo ≤ actualMean PriorCertificate.priorRadius ∧
      actualMean PriorCertificate.priorRadius ≤ PriorCertificate.correlationHi := by
  have hr0 : 0 ≤ PriorCertificate.priorRadius := by norm_num [PriorCertificate.priorRadius]
  have hr1 : PriorCertificate.priorRadius ≤ 1 := by norm_num [PriorCertificate.priorRadius]
  have hr1_lt : PriorCertificate.priorRadius < 1 := by norm_num [PriorCertificate.priorRadius]
  have hr5 : PriorCertificate.priorRadius ^ 2 ≤ 9 / 50 := by norm_num [PriorCertificate.priorRadius]
  constructor
  · have hlo : PriorCertificate.correlationLo ≤ correlationLower PriorCertificate.priorRadius := by
      norm_num [PriorCertificate.correlationLo, PriorCertificate.priorRadius, correlationLower]
    exact le_trans hlo (correlationLower_le_actualMean _ hr0 hr1)
  · rw [actualMean_eq_corrIntegral _ hr0 hr1_lt]
    have hhi := corrIntegral_le_polynomialUpper _ hr0 hr5
    have hnum : (4 * PriorCertificate.priorRadius / (31415926 / 10000000 : ℝ)) *
        ((2 / 3 : ℝ) * (1 + PriorCertificate.priorRadius ^ 2 / 10 +
          9 * PriorCertificate.priorRadius ^ 4 / 280 +
          6 * PriorCertificate.priorRadius ^ 6 / 336)) ≤
        PriorCertificate.correlationHi := by
      norm_num [PriorCertificate.priorRadius, PriorCertificate.correlationHi]
    exact le_trans hhi hnum

/-- Unconditional version of `PriorCertificate.old_scalar_family_lt_proposed`
evaluated at the actual Gaussian direction correlation `actualMean PriorCertificate.priorRadius`. -/
theorem unconditional_old_scalar_family_lt_proposed (u μ : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    μ * PriorCertificate.oldPartialNumerator (actualMean PriorCertificate.priorRadius) u +
      (1 - μ) * PriorCertificate.oldMatchingNumerator <
      PriorCertificate.proposedRatio * PriorCertificate.priorDenominator :=
  PriorCertificate.old_scalar_family_lt_proposed
    (actualMean PriorCertificate.priorRadius) u μ
    priorRadius_actualMean_mem_interval.1
    priorRadius_actualMean_mem_interval.2
    hu0 hu1 hμ0 hμ1

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianSameLawMoments
