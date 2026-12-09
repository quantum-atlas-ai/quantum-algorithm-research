import QuantumAlgorithmResearch.GibbsParentHamiltonian.ConvolvedClockScale
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalConvolvedTimeLaw
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Density of the physical dimensionless clock at unit inverse temperature

At β = 1 the time law is the additive convolution of the phase Gaussian
and the normalized physical sech law. Its density is twice the existing
Gaussian average of the half-mass sech density. The Borel-set formula thus
uses precisely the positive measure occurring in the finite-rule transport.
-/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- On the unit clock the pushforward by `(t+s)/β` is ordinary convolution. -/
theorem physicalConvolvedTimeLaw_one_eq_convolution :
    physicalConvolvedTimeLaw 1 = (ckgPhaseMeasure 1).conv (normalizedPhysicalSechLaw 1) := by
  unfold physicalConvolvedTimeLaw Measure.conv
  congr 1
  funext st
  simp [add_comm]

/-- The normalized physical time density is the actual Gaussian--sech
convolution on the dimensionless clock, with the half-mass factor accounted for. -/
theorem physicalConvolvedTimeLaw_one_eq_withDensity :
    physicalConvolvedTimeLaw 1 =
      volume.withDensity (fun u : ℝ => ENNReal.ofReal (2 * sechGaussianConvolution 1 u)) := by
  let v : NNReal := NNReal.mk ((1 : ℝ)^2/8) (by norm_num)
  let g := gaussianPDF 0 v
  let d := fun t : ℝ => ENNReal.ofReal (2 * sechTimeDensity 1 t)
  have hv : v ≠ 0 := by
    intro hx
    have h := congrArg (fun y : NNReal => (y : ℝ)) hx
    change (1 : ℝ)^2/8 = 0 at h
    norm_num at h
  have hγ : ckgPhaseMeasure 1 = volume.withDensity g := gaussianReal_of_var_ne_zero 0 hv
  have hg : Measurable g := measurable_gaussianPDF 0 v
  have hc : Continuous (fun t : ℝ => 2 * sechTimeDensity 1 t) :=
    continuous_const.mul (sechTimeDensity_continuous (by norm_num))
  have hd : Measurable d := hc.measurable.ennreal_ofReal
  have hid (u : ℝ) :
      ENNReal.ofReal (2 * sechGaussianConvolution 1 u) = lconvolution g d volume u := by
    let a := fun s : ℝ => 2 * sechTimeDensity 1 (u-s)
    have hi : Integrable a (ckgPhaseMeasure 1) :=
      (integrable_sechTimeDensity_sub (by norm_num) u).const_mul 2
    have ha : Measurable (fun s : ℝ => ENNReal.ofReal (a s)) :=
      (hc.comp (continuous_const.sub continuous_id)).measurable.ennreal_ofReal
    have he : 2 * sechGaussianConvolution 1 u = ∫ s, a s ∂ckgPhaseMeasure 1 := by
      dsimp only [a,sechGaussianConvolution]
      rw [integral_const_mul]
    rw [he, ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun s => mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
        (sechTimeDensity_pos (by norm_num : (0:ℝ)<1) (u-s)).le),
      hγ, lintegral_withDensity_eq_lintegral_mul volume hg ha]
    apply lintegral_congr
    intro s
    change g s * ENNReal.ofReal (2 * sechTimeDensity 1 (u-s)) =
      g s * ENNReal.ofReal (2 * sechTimeDensity 1 (-s+u))
    rw [sub_eq_add_neg, add_comm u]
  calc
    _ = (ckgPhaseMeasure 1).conv (normalizedPhysicalSechLaw 1) :=
      physicalConvolvedTimeLaw_one_eq_convolution
    _ = (volume.withDensity g).conv (volume.withDensity d) := by rw [hγ]; rfl
    _ = volume.withDensity (lconvolution g d volume) := conv_withDensity_eq_lconvolution hg hd
    _ = _ := congrArg (fun F : ℝ → ℝ≥0∞ => volume.withDensity F) (funext fun u => (hid u).symm)

/-- The same identity evaluated on any measurable cell, including tails. -/
theorem physicalConvolvedTimeLaw_one_apply {U : Set ℝ} (hU : MeasurableSet U) :
    physicalConvolvedTimeLaw 1 U = ∫⁻ u in U, ENNReal.ofReal (2 * sechGaussianConvolution 1 u) := by
  rw [physicalConvolvedTimeLaw_one_eq_withDensity, withDensity_apply _ hU]

/-- At every positive inverse temperature, the dimensionless law has the
same literal density used by the interval integration program. -/
theorem physicalConvolvedTimeLaw_eq_unit_withDensity {β : ℝ} (hβ : 0 < β) :
    physicalConvolvedTimeLaw β =
      volume.withDensity (fun u : ℝ => ENNReal.ofReal (2 * sechGaussianConvolution 1 u)) := by
  rw [physicalConvolvedTimeLaw_eq_unit hβ, physicalConvolvedTimeLaw_one_eq_withDensity]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
