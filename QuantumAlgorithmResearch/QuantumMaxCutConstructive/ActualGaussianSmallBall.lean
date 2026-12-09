import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianTableDiscrepancy
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.JointRoundingAndPrecisionBridge
import Qatlib.Concepts.ProbabilityCore.Concentration.GaussianSmallBall
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.ProbabilityCore.Concentration

/-!
# Small-ball control for the actual common Gaussian table coupling

A standard three-dimensional Gaussian ball is contained in a coordinate cube.
The existing one-dimensional Gaussian interval bound controls its mass, and
the already proved unit-vector projection law transports that bound to every
vertex of the actual common coupling. Only a finite union bound is used across
vertices; no independence between distinct Gram projections is assumed.

The good event intersects the actual bin agreement with all projection norms
being greater than the specified radius. Bin agreement already includes the
tail event, so the final bound pays the Gaussian tail exactly once.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualGaussianSmallBall

open GaussianPairModel StarBoundsAndGramRounding JointRoundingAndPrecisionBridge
open RationalGaussianDensity UniformGaussianBins GaussianTableDiscrepancy
open CommonGaussianBitCoupling ActualFairBitCoupling

noncomputable section

/-- The density bound gives a particularly simple centered interval estimate. -/
theorem gaussian_Icc_mass_le (rho : ℝ) (hrho : 0 ≤ rho) :
    gaussianReal 0 1 (Set.Icc (-rho) rho) ≤ ENNReal.ofReal rho := by
  have hs : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
    Real.le_sqrt_of_sq_le (by nlinarith [Real.two_le_pi])
  have h := Qatlib.Concepts.ProbabilityCore.Concentration.gaussian_interval_bound
    0 1 (by norm_num) (-rho) rho (by linarith)
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  simp only [NNReal.coe_one, mul_one]
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hs)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hs hrho]

/-- The closed ball is contained in the three-coordinate cube. -/
theorem gamma_closedBall_mass_le (rho : ℝ) (hrho : 0 ≤ rho) :
    gamma {y | ‖y‖ ≤ rho} ≤ ENNReal.ofReal (rho ^ 3) := by
  have hmeas : MeasurableSet {y : E | ‖y‖ ≤ rho} :=
    measurableSet_le measurable_norm measurable_const
  unfold gamma
  rw [← map_pi_eq_stdGaussian (ι := Fin 3),
    Measure.map_apply (WithLp.measurable_toLp 2 _) hmeas]
  calc
    _ ≤ (Measure.pi (fun _ : Fin 3 => gaussianReal 0 1))
        (Set.univ.pi (fun _ => Set.Icc (-rho) rho)) := by
      apply measure_mono
      intro x hx
      change ‖WithLp.toLp 2 x‖ ≤ rho at hx
      intro i _
      have hi : |x i| ≤ rho := by
        simpa only [Real.norm_eq_abs] using
          (PiLp.norm_apply_le (WithLp.toLp 2 x) i).trans hx
      exact abs_le.mp hi
    _ = (gaussianReal 0 1 (Set.Icc (-rho) rho)) ^ 3 := by
      rw [Measure.pi_pi]
      simp
    _ ≤ (ENNReal.ofReal rho) ^ 3 :=
      pow_le_pow_left' (gaussian_Icc_mass_le rho hrho) 3
    _ = ENNReal.ofReal (rho ^ 3) := (ENNReal.ofReal_pow hrho 3).symm

theorem gamma_closedBall_real_le (rho : ℝ) (hrho : 0 ≤ rho) :
    gamma.real {y | ‖y‖ ≤ rho} ≤ rho ^ 3 := by
  have h := ENNReal.toReal_mono (by finiteness) (gamma_closedBall_mass_le rho hrho)
  simpa only [measureReal_def, ENNReal.toReal_ofReal (pow_nonneg hrho 3)] using h

/-- A unit Gram vector has the existing three-dimensional standard law. -/
theorem threeRow_projected_smallBall {I : Type*} [Fintype I]
    (u : EuclideanSpace ℝ I) (hu : ‖u‖ = 1) (rho : ℝ) (hrho : 0 ≤ rho) :
    (threeRowLaw I).real {Z | ‖gramRowEval u Z‖ ≤ rho} ≤ rho ^ 3 := by
  have hmap : MeasurePreserving (gramRowEval u) (threeRowLaw I) gamma :=
    ⟨measurable_gramRowEval u, threeRowLaw_map_gramRowEval u hu⟩
  have hm : MeasurableSet {y : E | ‖y‖ ≤ rho} :=
    measurableSet_le measurable_norm measurable_const
  exact (hmap.measureReal_preimage hm.nullMeasurableSet).trans_le
    (gamma_closedBall_real_le rho hrho)

/-- Transport the proved small-ball bound through an actual Gaussian marginal. -/
theorem actual_projected_smallBall {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) (Z : Ω → Fin 3 → EuclideanSpace ℝ I)
    (hZ : MeasurePreserving Z μ (threeRowLaw I))
    (u : EuclideanSpace ℝ I) (hu : ‖u‖ = 1) (rho : ℝ) (hrho : 0 ≤ rho) :
    μ.real {ω | ‖gramRowEval u (Z ω)‖ ≤ rho} ≤ rho ^ 3 := by
  have hm : MeasurableSet {Y | ‖gramRowEval u Y‖ ≤ rho} :=
    measurableSet_le (measurable_gramRowEval u).norm measurable_const
  exact (hZ.measureReal_preimage hm.nullMeasurableSet).trans_le
    (threeRow_projected_smallBall u hu rho hrho)

/-- Actual bin agreement together with all ideal projection norms above `rho`. -/
def projectionGood {n : ℕ} (T : ℚ) (N K b : ℕ) (hN : 0 < N)
    (g : Fin n → EuclideanSpace ℝ (Fin n)) (rho : ℝ) : Set (SampleSpace n b) :=
  goodBins n (tableCDF T N K hN) b (uniformBin T N) ∩
    {ω | ∀ v, rho < ‖gramRowEval (g v) (gaussianMatrix ω)‖}

theorem projectionGood_subset_goodBins {n : ℕ} (T : ℚ) (N K b : ℕ) (hN : 0 < N)
    (g : Fin n → EuclideanSpace ℝ (Fin n)) (rho : ℝ) :
    projectionGood T N K b hN g rho ⊆
      goodBins n (tableCDF T N K hN) b (uniformBin T N) := Set.inter_subset_left

theorem projectionGood_norm_gt {n : ℕ} (T : ℚ) (N K b : ℕ) (hN : 0 < N)
    (g : Fin n → EuclideanSpace ℝ (Fin n)) (rho : ℝ)
    {ω : SampleSpace n b} (hω : ω ∈ projectionGood T N K b hN g rho) (v : Fin n) :
    rho < ‖gramRowEval (g v) (gaussianMatrix ω)‖ := hω.2 v

theorem measurableSet_projectionGood {n : ℕ} (T : ℚ) (N K b : ℕ) (hN : 0 < N)
    (g : Fin n → EuclideanSpace ℝ (Fin n)) (rho : ℝ) :
    MeasurableSet (projectionGood T N K b hN g rho) := by
  apply (measurableSet_goodBins n (tableCDF T N K hN) b (uniformBin T N)
    (measurable_uniformBin T N)).inter
  simp only [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro v
  have hm : Measurable (gaussianMatrix (n := n) (b := b)) := by
    unfold gaussianMatrix
    fun_prop
  exact measurableSet_lt measurable_const ((measurable_gramRowEval (g v)).comp hm).norm

/-- Construct the same complete fair-bit/Gaussian coupling and control the
new event. The first term already contains the tail contribution. -/
theorem exists_projectionGood_coupling
    (T δ : ℚ) (hT : 2 ≤ T) (n N K b : ℕ) (hN : 0 < N)
    (hK : 6 * (T : ℝ) ^ 2 ≤ ((K + 1 : ℕ) : ℝ))
    (hδ : (1 / 2 : ℚ) ^ K ≤ δ)
    (g : Fin n → EuclideanSpace ℝ (Fin n)) (hg : ∀ v, ‖g v‖ = 1)
    (rho : ℝ) (hrho : 0 ≤ rho) :
    ∃ μ : Measure (SampleSpace n b), IsProbabilityMeasure μ ∧
      MeasurePreserving (gaussianMatrix (n := n) (b := b)) μ (threeRowLaw (Fin n)) ∧
      MeasurePreserving (fullSeed (n := n) (b := b)) μ (fairBitMeasure (3 * n * b)) ∧
      MeasurableSet (projectionGood T N K b hN g rho) ∧
      μ.real (projectionGood T N K b hN g rho)ᶜ ≤
        (3 * n : ℝ) * (1 / (T : ℝ) ^ 2 + (T : ℝ) * uniformWidth T N +
          2 * (T : ℝ) * (δ : ℝ) + (N : ℝ) / 2 ^ b) + (n : ℝ) * rho ^ 3 := by
  obtain ⟨μ, hμ, hZ, hseed, _, hbins⟩ :=
    exists_actual_table_common_coupling T δ hT n N K b hN hK hδ
  letI : IsProbabilityMeasure μ := hμ
  refine ⟨μ, hμ, hZ, hseed, measurableSet_projectionGood T N K b hN g rho, ?_⟩
  have hsmall : μ.real (⋃ v : Fin n,
      {ω : SampleSpace n b | ‖gramRowEval (g v) (gaussianMatrix ω)‖ ≤ rho}) ≤
      (n : ℝ) * rho ^ 3 := by
    calc
      _ ≤ ∑ v : Fin n, μ.real
          {ω : SampleSpace n b | ‖gramRowEval (g v) (gaussianMatrix ω)‖ ≤ rho} :=
        measureReal_iUnion_fintype_le _
      _ ≤ ∑ _v : Fin n, rho ^ 3 := Finset.sum_le_sum (fun v _ =>
        actual_projected_smallBall μ gaussianMatrix hZ (g v) (hg v) rho hrho)
      _ = _ := by simp
  have he : (projectionGood T N K b hN g rho)ᶜ =
      (goodBins n (tableCDF T N K hN) b (uniformBin T N))ᶜ ∪
        ⋃ v : Fin n, {ω : SampleSpace n b |
          ‖gramRowEval (g v) (gaussianMatrix ω)‖ ≤ rho} := by
    ext ω
    simp [projectionGood]
    tauto
  rw [he]
  exact (measureReal_union_le _ _).trans (add_le_add hbins hsmall)

/-- The original R05 numerical thresholds imply the required probability
budget. These premises are scalar parameter inequalities, not event bounds. -/
theorem r05_probability_budget (n : ℕ) (hn : 2 ≤ n)
    (beta T h delta q : ℝ) (hbeta : 0 < beta) (hbeta_max : beta ≤ 1 / 10000)
    (hT : 10 * (n : ℝ) / beta ≤ T)
    (hh : h ≤ beta / (100 * (n : ℝ) * T))
    (hdelta : delta ≤ beta / (1000 * (n : ℝ) * T))
    (hq : q ≤ beta / (100 * (n : ℝ))) :
    (3 * n : ℝ) * (1 / T ^ 2 + T * h + 2 * T * delta + q) +
      (n : ℝ) * (beta / (10 * (n : ℝ))) ^ 3 ≤ (37 / 500 : ℝ) * beta := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have ht : 0 < T := (div_pos (by positivity) hbeta).trans_le hT
  have hTb : 10 * (n : ℝ) ≤ beta * T := by
    have hb := (div_le_iff₀ hbeta).mp hT
    nlinarith
  have ht300 : 300 ≤ T := by
    have hb := mul_le_mul_of_nonneg_right hbeta_max ht.le
    nlinarith
  have htail : (3 * n : ℝ) * (1 / T ^ 2) ≤ beta / 1000 := by
    rw [mul_one_div]
    apply (div_le_iff₀ (sq_pos_of_pos ht)).mpr
    have h1 := mul_le_mul_of_nonneg_right hTb ht.le
    have h2 := mul_le_mul_of_nonneg_left ht300 (show 0 ≤ 10 * (n : ℝ) by positivity)
    nlinarith
  have hwidth : T * h ≤ beta / (100 * (n : ℝ)) := by
    calc
      _ ≤ T * (beta / (100 * (n : ℝ) * T)) := mul_le_mul_of_nonneg_left hh ht.le
      _ = _ := by field_simp
  have hdensity : 2 * T * delta ≤ beta / (500 * (n : ℝ)) := by
    calc
      _ ≤ 2 * T * (beta / (1000 * (n : ℝ) * T)) :=
        mul_le_mul_of_nonneg_left hdelta (by positivity)
      _ = _ := by field_simp; ring
  have htable : (3 * n : ℝ) * (T * h + 2 * T * delta + q) ≤
      (33 / 500 : ℝ) * beta := by
    calc
      _ ≤ (3 * n : ℝ) * (beta / (100 * (n : ℝ)) +
          beta / (500 * (n : ℝ)) + beta / (100 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hwidth hdensity) hq) (by positivity)
      _ = _ := by field_simp; ring
  have hrho0 : 0 ≤ beta / (10 * (n : ℝ)) := by positivity
  have hrho1 : beta / (10 * (n : ℝ)) ≤ 1 / 10 := by
    apply (div_le_iff₀ (by positivity : 0 < 10 * (n : ℝ))).mpr
    linarith
  have hrho2 : (beta / (10 * (n : ℝ))) ^ 2 ≤ 1 / 100 := by
    nlinarith
  have hrho_mul : (n : ℝ) * (beta / (10 * (n : ℝ))) = beta / 10 := by
    field_simp
  have hsmall : (n : ℝ) * (beta / (10 * (n : ℝ))) ^ 3 ≤ beta / 1000 := by
    calc
      _ = ((n : ℝ) * (beta / (10 * (n : ℝ)))) *
          (beta / (10 * (n : ℝ))) ^ 2 := by ring
      _ ≤ (beta / 10) * (1 / 100) := by
        rw [hrho_mul]
        exact mul_le_mul_of_nonneg_left hrho2 (by positivity)
      _ = _ := by ring
  nlinarith

/-- The actual constructed coupling satisfies the original R05 event budget
at radius `beta/(10*n)`. No additional tail event is charged. -/
theorem exists_r05_projectionGood_coupling
    (T δ : ℚ) (hT : 2 ≤ T) (n : ℕ) (hn : 2 ≤ n) (N K b : ℕ) (hN : 0 < N)
    (hK : 6 * (T : ℝ) ^ 2 ≤ ((K + 1 : ℕ) : ℝ))
    (hδ : (1 / 2 : ℚ) ^ K ≤ δ)
    (g : Fin n → EuclideanSpace ℝ (Fin n)) (hg : ∀ v, ‖g v‖ = 1)
    (beta : ℝ) (hbeta : 0 < beta) (hbeta_max : beta ≤ 1 / 10000)
    (hTlarge : 10 * (n : ℝ) / beta ≤ (T : ℝ))
    (hwidth : uniformWidth T N ≤ beta / (100 * (n : ℝ) * (T : ℝ)))
    (hδupper : (δ : ℝ) ≤ beta / (1000 * (n : ℝ) * (T : ℝ)))
    (hbits : (N : ℝ) / 2 ^ b ≤ beta / (100 * (n : ℝ))) :
    ∃ μ : Measure (SampleSpace n b), IsProbabilityMeasure μ ∧
      MeasurePreserving (gaussianMatrix (n := n) (b := b)) μ (threeRowLaw (Fin n)) ∧
      MeasurePreserving (fullSeed (n := n) (b := b)) μ (fairBitMeasure (3 * n * b)) ∧
      MeasurableSet (projectionGood T N K b hN g (beta / (10 * (n : ℝ)))) ∧
      μ.real (projectionGood T N K b hN g (beta / (10 * (n : ℝ))))ᶜ ≤
        (37 / 500 : ℝ) * beta := by
  obtain ⟨μ, hμ, hZ, hseed, hgood, hbad⟩ := exists_projectionGood_coupling
    T δ hT n N K b hN hK hδ g hg (beta / (10 * (n : ℝ))) (by positivity)
  exact ⟨μ, hμ, hZ, hseed, hgood, hbad.trans
    (r05_probability_budget n hn beta (T : ℝ) (uniformWidth T N) (δ : ℝ)
      ((N : ℝ) / 2 ^ b) hbeta hbeta_max hTlarge hwidth hδupper hbits)⟩

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualGaussianSmallBall
