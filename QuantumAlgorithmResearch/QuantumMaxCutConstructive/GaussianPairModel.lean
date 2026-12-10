import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
/-!
# A genuine Gaussian pair measure and its bounded direction correlation

The measure is constructed from the actual standard Gaussian probability
measure.  Direction is defined at zero by a fixed unit coordinate vector, so
the integrand is a total bounded measurable function.  Its integrability is
proved, rather than relying on the convention for a nonintegrable integral.

No joint-density formula, equality with `corrIntegral`, or approximation lower
bound is asserted here.  In particular, those are not hidden in the definition
of the probability measure.
-/

open MeasureTheory

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPairModel

noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)

def unitAxis : E := WithLp.toLp 2 (Pi.single (0 : Fin 3) (1 : ℝ))

@[simp]
theorem norm_unitAxis : ‖unitAxis‖ = 1 := by
  simp [unitAxis]

def direction (v : E) : E := by
  classical
  exact if v = 0 then unitAxis else ‖v‖⁻¹ • v

@[simp]
theorem direction_zero : direction 0 = unitAxis := by
  classical
  simp [direction]

@[simp]
theorem norm_direction (v : E) : ‖direction v‖ = 1 := by
  classical
  by_cases hv : v = 0
  · simp [direction, hv]
  · rw [direction, ite_eq_right hv, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)

@[fun_prop]
theorem measurable_direction : Measurable direction := by
  classical
  unfold direction
  apply Measurable.ite (measurableSet_singleton (0 : E)) measurable_const
  fun_prop

theorem direction_neg_of_ne_zero (v : E) (hv : v ≠ 0) :
    direction (-v) = -direction v := by
  classical
  simp [direction, hv, neg_ne_zero.mpr hv]

def gamma : Measure E := ProbabilityTheory.stdGaussian E

instance gamma_isProbabilityMeasure : IsProbabilityMeasure gamma := by
  unfold gamma
  infer_instance

def baseMeasure : Measure (E × E) := gamma.prod gamma

instance baseMeasure_isProbabilityMeasure : IsProbabilityMeasure baseMeasure := by
  unfold baseMeasure
  infer_instance

def correlatedSecond (s : ℝ) (p : E × E) : E :=
  s • p.1 + Real.sqrt (1 - s ^ 2) • p.2

def correlatedMap (s : ℝ) (p : E × E) : E × E :=
  (p.1, correlatedSecond s p)

@[fun_prop]
theorem measurable_correlatedSecond (s : ℝ) : Measurable (correlatedSecond s) := by
  unfold correlatedSecond
  fun_prop

@[fun_prop]
theorem measurable_correlatedMap (s : ℝ) : Measurable (correlatedMap s) := by
  unfold correlatedMap
  fun_prop

def correlatedLaw (s : ℝ) : Measure (E × E) := baseMeasure.map (correlatedMap s)

instance correlatedLaw_isProbabilityMeasure (s : ℝ) : IsProbabilityMeasure (correlatedLaw s) := by
  unfold correlatedLaw
  infer_instance

def directionInner (p : E × E) : ℝ := inner ℝ (direction p.1) (direction p.2)

@[fun_prop]
theorem measurable_directionInner : Measurable directionInner := by
  unfold directionInner
  fun_prop

theorem directionInner_mem_Icc (p : E × E) : directionInner p ∈ Set.Icc (-1 : ℝ) 1 := by
  exact real_inner_mem_Icc_of_norm_eq_one (norm_direction p.1) (norm_direction p.2)

theorem norm_directionInner_le (p : E × E) : ‖directionInner p‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  exact abs_le.mpr (directionInner_mem_Icc p)

/-- Bounded measurability supplies integrability for any finite measure. -/
theorem integrable_directionInner (μ : Measure (E × E)) [IsFiniteMeasure μ] :
    Integrable directionInner μ := by
  refine ⟨measurable_directionInner.aestronglyMeasurable, ?_⟩
  exact HasFiniteIntegral.of_mem_Icc (-1) 1
    (Filter.Eventually.of_forall directionInner_mem_Icc)

def baseDirectionInner (s : ℝ) (p : E × E) : ℝ := directionInner (correlatedMap s p)

@[fun_prop]
theorem measurable_baseDirectionInner (s : ℝ) : Measurable (baseDirectionInner s) := by
  exact measurable_directionInner.comp (measurable_correlatedMap s)

theorem baseDirectionInner_mem_Icc (s : ℝ) (p : E × E) :
    baseDirectionInner s p ∈ Set.Icc (-1 : ℝ) 1 :=
  directionInner_mem_Icc (correlatedMap s p)

/-- This is integrability for the actual independent Gaussian product measure. -/
theorem integrable_baseDirectionInner (s : ℝ) : Integrable (baseDirectionInner s) baseMeasure := by
  refine ⟨(measurable_baseDirectionInner s).aestronglyMeasurable, ?_⟩
  exact HasFiniteIntegral.of_mem_Icc (-1) 1
    (Filter.Eventually.of_forall (baseDirectionInner_mem_Icc s))

theorem integrable_directionInner_correlatedLaw (s : ℝ) :
    Integrable directionInner (correlatedLaw s) :=
  integrable_directionInner (correlatedLaw s)

def directionCorrelation (s : ℝ) : ℝ := ∫ p, directionInner p ∂correlatedLaw s

theorem directionCorrelation_eq_base_integral (s : ℝ) :
    directionCorrelation s = ∫ p, baseDirectionInner s p ∂baseMeasure := by
  change (∫ p, directionInner p ∂baseMeasure.map (correlatedMap s)) =
    ∫ p, directionInner (correlatedMap s p) ∂baseMeasure
  exact integral_map (measurable_correlatedMap s).aemeasurable
    measurable_directionInner.aestronglyMeasurable

/-- A genuine null-event proof, via the independent coordinate Gaussian law. -/
theorem gamma_singleton_zero : gamma ({0} : Set E) = 0 := by
  have : NullSingletonClass (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) (v := 1) (by norm_num)
  change (ProbabilityTheory.stdGaussian E) ({0} : Set E) = 0
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin 3)]
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  have hpre : (fun v : Fin 3 → ℝ => WithLp.toLp 2 v) ⁻¹' ({0} : Set E) =
      ({0} : Set (Fin 3 → ℝ)) := by
    apply Set.ext
    intro v
    simp
  rw [hpre]
  exact measure_singleton 0

theorem gamma_ae_ne_zero : ∀ᵐ v ∂gamma, v ≠ 0 := by
  rw [ae_iff]
  simpa only [not_not, Set.ofPred_eq_eq_singleton] using gamma_singleton_zero

theorem baseMeasure_ae_fst_ne_zero : ∀ᵐ p ∂baseMeasure, p.1 ≠ (0 : E) := by
  change ∀ᵐ p ∂gamma.prod gamma, p.1 ≠ (0 : E)
  have hm : MeasurableSet {p : E × E | p.1 ≠ (0 : E)} :=
    (measurable_fst (measurableSet_singleton (0 : E))).compl
  apply (Measure.ae_prod_iff_ae_ae hm).2
  exact gamma_ae_ne_zero.mono fun x hx => Filter.Eventually.of_forall fun _ => hx

@[simp]
theorem correlatedLaw_zero : correlatedLaw 0 = baseMeasure := by
  have hm : correlatedMap 0 = id := by
    funext p
    simp [correlatedMap, correlatedSecond]
  simp [correlatedLaw, hm]

@[simp]
theorem baseDirectionInner_one (p : E × E) : baseDirectionInner 1 p = 1 := by
  simp [baseDirectionInner, directionInner, correlatedMap, correlatedSecond]

theorem baseDirectionInner_neg_one (p : E × E) (hp : p.1 ≠ (0 : E)) :
    baseDirectionInner (-1) p = -1 := by
  have hi : inner ℝ (direction p.1) (direction (-p.1)) = -1 := by
    rw [direction_neg_of_ne_zero p.1 hp, inner_neg_right, real_inner_self_eq_norm_sq,
      norm_direction]
    norm_num
  simpa [baseDirectionInner, directionInner, correlatedMap, correlatedSecond] using hi

@[simp]
theorem directionCorrelation_one : directionCorrelation 1 = 1 := by
  rw [directionCorrelation_eq_base_integral]
  simp

@[simp]
theorem directionCorrelation_neg_one : directionCorrelation (-1) = -1 := by
  rw [directionCorrelation_eq_base_integral]
  calc
    (∫ p, baseDirectionInner (-1) p ∂baseMeasure) = ∫ _ : E × E, (-1 : ℝ) ∂baseMeasure := by
      apply integral_congr_ae
      exact baseMeasure_ae_fst_ne_zero.mono fun p hp => baseDirectionInner_neg_one p hp
    _ = -1 := by simp

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPairModel
