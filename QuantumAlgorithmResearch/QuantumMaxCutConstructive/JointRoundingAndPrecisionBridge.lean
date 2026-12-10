import QuantumAlgorithmResearch.QuantumMaxCutConstructive.StarBoundsAndGramRounding
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Papers.ExactSimon97.MainResults.FourierCoset
open Qatlib.Papers.ExactSimon97.MainResults
set_option backward.isDefEq.respectTransparency false
/-!
# Unconditional All-Range Three-Row Gaussian Rounding, Samplewise Fubini Assembly, and Finite-Precision Margin Bridge (`G79`–`G86`)

This module advances the constructive Quantum Max-Cut programme
by closing three remaining bridges connecting the joint 3-row Gaussian rounding,
the samplewise maximum-weight matching selector, and the finite-precision
error budget:

1. **Unconditional Single-Vector Gaussian Marginal & Collinear Endpoint Closure (`G79`, `G80`, `G81`)**:
   - For any finite index type `I` and any unit vector `u ∈ EuclideanSpace ℝ I` (`‖u‖ = 1`),
     pushing `stdGaussian (EuclideanSpace ℝ I)` forward by `z ↦ ⟪u, z⟫` yields `nu`
     (`stdGaussian_map_unit`), pushing `threeRowLaw I` forward by `gramRowEval u` yields
     `gamma` (`threeRowLaw_map_gramRowEval`), and `gramRowEval u Z ≠ 0` holds almost
     everywhere under `threeRowLaw I` (`threeRowLaw_ae_gramRowEval_ne_zero`).
   - Using the Cauchy–Schwarz equality characterization for unit vectors (`⟪u, w⟫ = 1 ↔ w = u`
     and `⟪u, w⟫ = -1 ↔ w = -u`), we remove the strict non-collinearity hypothesis
     `|⟪gVec u, gVec w⟫| < 1` from `G77b` and prove that the `threeRowLaw I` expectations
     of `blochInner`, `cardBaselineEnergy`, and `cardPositiveGain` equal the exact
     `correlatedLaw ⟪gVec u, gVec w⟫` expectations **unconditionally for all unit vectors**
     (`threeRowLaw_directionInner_moments_unconditional`, `G80`).
   - Consequently, the multi-edge hybrid expectation bound holds on the **full closed
     SDP correlation interval `[-1, 1/3]`** (`jointThreeRow_expected_hybrid_ratio_bound_closed`, `G81`),
     requiring only `‖gVec v‖ = 1` and `⟪gVec (src e), gVec (dst e)⟫ ≤ 1 / 3` (since
     `-1 ≤ ⟪gVec (src e), gVec (dst e)⟫` is automatic by Cauchy–Schwarz).

2. **Bochner Integral Fubini Assembly & Samplewise Selector Domination (`G82`, `G83`)**:
   - We define the samplewise whole-graph hybrid lower bound functional
     `sampleHybridGraphLowerBound w src dst gVec x Z` for any fractional matching vector
     `x : E_graph → ℝ`, prove its measurability, integrability, and Bochner integral Fubini
     identity under `threeRowLaw I`, and show that whenever `sdpEdgeExcess ⟪gVec (src e), gVec (dst e)⟫ ≤ x e`,
     its expectation over `Z ~ threeRowLaw I` dominates `idealRatio = 7679 / 12500` times
     the SDP objective (`integral_sampleHybridGraphLowerBound_ge_idealRatio`, `G82`).
   - Combining this with `globalGraphHamiltonian_hybrid_dominates_convex` (`G69`), we prove
     the end-to-end samplewise quantum state domination theorem (`G83`): for every 3-row
     Gaussian sample `Z`, the physical `n`-qubit output state
     `globalHybridDensity (gramRoundedBloch gVec Z) (M_upm Z) M_sing` is positive semidefinite
     with trace `1` and its quantum energy on `globalGraphHamiltonian w src dst` pointwise
     dominates `sampleHybridGraphLowerBound w src dst gVec x Z`, so any integrable upper bound
     on the samplewise quantum energy has expectation at least `idealRatio` times the SDP value.

3. **Unconditional `W / 4` Quantum Baseline, Two-Qubit Gate Perturbation Bound, and Five-Stage Finite-Precision Margin Bridge (`G84`, `G85`, `G86`, `R05`)**:
   - Using `globalSingletDensity []` (the maximally mixed `n`-qubit product state), we prove
     unconditionally that every finite graph with `src e ≠ dst e` admits a physical `n`-qubit
     density matrix achieving exact quantum energy `(1 / 4) * ∑ e, w e`, so `∑ e, w e ≤ 4 * OPT`
     (`globalGraphHamiltonian_vacuum_lower_bound`, `G84`).
   - Using `trace_embedTwoQubit_mul` (`G57`), we prove that if a compiled `n`-qubit state
     `ρ_compiled` approximates an ideal state `ρ_ideal` within per-edge two-qubit singlet energy
     error `ε_gate` on every edge `(src e, dst e)`, then the global Hamiltonian energy loss is
     at most `ε_gate * ∑ e, w e` (`globalGraphHamiltonian_compiled_perturbation_bound`, `G85`).
   - Finally, we formalize the exact rational margin identities
     `idealRatio - finiteRatio = 1 / 100000`, `finiteRatio - targetRatio = 1 / 100000`,
     and the 5-stage error budget theorem (`fiveStage_finitePrecision_ratio_certificate`, `G86`):
     when the five stages (`ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000`) act on a
     graph with `W ≤ 4 * OPT`, the total additive error is at most `(1 / 100000) * OPT`,
     certifying `finiteRatio * OPT ≤ E_compiled` and (for `0 < OPT`) `targetRatio * OPT < E_compiled`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open scoped ComplexOrder
open scoped RealInnerProductSpace

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.JointRoundingAndPrecisionBridge

open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPairModel
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianTilt
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.WholeGraphMatchingEnergy
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.TriangleSpectralBound
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.PhysicalGlobalState
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchingAugmentedSDP
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.StarBoundsAndGramRounding

noncomputable section

/-! ## Part I: Single-Vector Gaussian Marginal and Collinear Endpoint Closure (`G79`–`G81`) -/

/-- **`G79a` (Single-vector projection of `stdGaussian (EuclideanSpace ℝ I)`)**:
For any finite index type `I` and any unit vector `u ∈ EuclideanSpace ℝ I` (`‖u‖ = 1`),
pushing `stdGaussian (EuclideanSpace ℝ I)` forward by `z ↦ ⟪u, z⟫` yields the standard
normal measure `nu = gaussianReal 0 1`. -/
theorem stdGaussian_map_unit {I : Type*} [Fintype I]
    (u : EuclideanSpace ℝ I) (hu : ‖u‖ = 1) :
    (stdGaussian (EuclideanSpace ℝ I)).map (fun z : EuclideanSpace ℝ I => ⟪u, z⟫) = nu := by
  have hm : Measurable (fun z : EuclideanSpace ℝ I => ⟪u, z⟫) := by fun_prop
  let ξ : Measure ℝ :=
    (stdGaussian (EuclideanSpace ℝ I)).map (fun z : EuclideanSpace ℝ I => ⟪u, z⟫)
  haveI : IsProbabilityMeasure ξ := inferInstance
  refine Measure.ext_of_charFun (funext fun t : ℝ => ?_)
  rw [MeasureTheory.charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  have hinner (z : EuclideanSpace ℝ I) :
      ⟪⟪u, z⟫, t⟫ = ⟪z, t • u⟫ := by
    simp only [Real.inner_apply]
    rw [inner_smul_right, real_inner_comm u z, mul_comm]
  simp_rw [hinner, ← MeasureTheory.charFun_apply, charFun_stdGaussian]
  have hnorm : ‖t • u‖ ^ 2 = t ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs]
  have hnormC : ((‖t • u‖ : ℂ) ^ 2) = (t : ℂ) ^ 2 := by
    exact_mod_cast hnorm
  rw [hnormC]
  unfold nu
  rw [charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
    one_mul, zero_sub]
  congr 1
  ring

/-- **`G79b` (Single-vector 3-row Gaussian evaluation law equals `gamma`)**:
For any finite index type `I` and any unit vector `u ∈ EuclideanSpace ℝ I` (`‖u‖ = 1`),
pushing `threeRowLaw I` forward by `gramRowEval u` yields the 3D standard Gaussian
measure `gamma = stdGaussian E`. -/
theorem threeRowLaw_map_gramRowEval {I : Type*} [Fintype I]
    (u : EuclideanSpace ℝ I) (hu : ‖u‖ = 1) :
    (threeRowLaw I).map (gramRowEval u) = gamma := by
  let rowProj : EuclideanSpace ℝ I → ℝ := fun z => ⟪u, z⟫
  have hrow_meas : Measurable rowProj := by
    unfold rowProj
    fun_prop
  have hrow_map : (stdGaussian (EuclideanSpace ℝ I)).map rowProj = nu :=
    stdGaussian_map_unit u hu
  haveI : SigmaFinite ((stdGaussian (EuclideanSpace ℝ I)).map rowProj) := by
    rw [hrow_map]
    infer_instance
  have hpi_map :
      (threeRowLaw I).map (fun Z : Fin 3 → EuclideanSpace ℝ I => fun i : Fin 3 => rowProj (Z i)) =
        Measure.pi (fun _ : Fin 3 => nu) := by
    unfold threeRowLaw
    rw [Measure.pi_map_pi (fun _ : Fin 3 => hrow_meas.aemeasurable)]
    simp_rw [hrow_map]
  have hfun :
      gramRowEval u =
        (WithLp.toLp 2) ∘ (fun Z : Fin 3 → EuclideanSpace ℝ I => fun i : Fin 3 => rowProj (Z i)) := by
    funext Z
    rfl
  have hm_rows :
      Measurable (fun Z : Fin 3 → EuclideanSpace ℝ I => fun i : Fin 3 => rowProj (Z i)) :=
    Measurable.of_eval (fun i => hrow_meas.comp (measurable_pi_apply i))
  rw [hfun, ← Measure.map_map (by fun_prop) hm_rows, hpi_map]
  unfold gamma nu
  exact ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin 3)

/-- **`G79c` (Almost-everywhere nonvanishing of `gramRowEval u` under `threeRowLaw I`)**:
For any finite index type `I` and any unit vector `u ∈ EuclideanSpace ℝ I` (`‖u‖ = 1`),
`gramRowEval u Z ≠ 0` holds almost everywhere under `threeRowLaw I`. -/
theorem threeRowLaw_ae_gramRowEval_ne_zero {I : Type*} [Fintype I]
    (u : EuclideanSpace ℝ I) (hu : ‖u‖ = 1) :
    ∀ᵐ Z ∂(threeRowLaw I), gramRowEval u Z ≠ 0 := by
  have hm : MeasurableSet ({0} : Set E)ᶜ := (measurableSet_singleton (0 : E)).compl
  have hae : ∀ᵐ v ∂((threeRowLaw I).map (gramRowEval u)), v ≠ 0 := by
    rw [threeRowLaw_map_gramRowEval u hu]
    exact gamma_ae_ne_zero
  exact (ae_map_iff (measurable_gramRowEval u).aemeasurable hm).mp hae

/-- **`G80a` (Cauchy–Schwarz collinearity characterization for unit vectors)**:
For any two unit vectors `u, w` in a real inner product space (`‖u‖ = 1`, `‖w‖ = 1`):
- `-1 ≤ ⟪u, w⟫ ∧ ⟪u, w⟫ ≤ 1`,
- `⟪u, w⟫ = 1 ↔ w = u`, and
- `⟪u, w⟫ = -1 ↔ w = -u`. -/
theorem unit_inner_bounds_and_collinear_iff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u w : H} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    (-1 ≤ ⟪u, w⟫ ∧ ⟪u, w⟫ ≤ 1) ∧
      (⟪u, w⟫ = 1 ↔ w = u) ∧
      (⟪u, w⟫ = -1 ↔ w = -u) := by
  have habs : |⟪u, w⟫| ≤ 1 := by
    calc
      |⟪u, w⟫| ≤ ‖u‖ * ‖w‖ := abs_real_inner_le_norm u w
      _ = 1 := by rw [hu, hw, mul_one]
  refine ⟨abs_le.mp habs, ?_, ?_⟩
  · constructor
    · intro h1
      have hsq : ‖w - u‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hw, hu, real_inner_comm u w, h1]
        ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    · intro hwu
      rw [hwu, real_inner_self_eq_norm_sq, hu, one_pow]
  · constructor
    · intro hneg1
      have hsq : ‖w + u‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, hw, hu, real_inner_comm u w, hneg1]
        ring
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    · intro hwu
      rw [hwu, inner_neg_right, real_inner_self_eq_norm_sq, hu, one_pow]

theorem correlatedLaw_one_integral_directionInner_comp (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ p : E × E, f (directionInner p) ∂(correlatedLaw 1)) = f 1 := by
  unfold correlatedLaw
  change (∫ p : E × E, (f ∘ directionInner) p ∂(baseMeasure.map (correlatedMap 1))) = f 1
  rw [integral_map (measurable_correlatedMap 1).aemeasurable
    (hf.comp measurable_directionInner).aestronglyMeasurable]
  have h1 : ∀ p : E × E, (f ∘ directionInner) (correlatedMap 1 p) = f 1 := fun p =>
    congrArg f (baseDirectionInner_one p)
  simp_rw [h1, integral_const, probReal_univ, one_smul]

theorem correlatedLaw_neg_one_integral_directionInner_comp (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ p : E × E, f (directionInner p) ∂(correlatedLaw (-1))) = f (-1) := by
  unfold correlatedLaw
  change (∫ p : E × E, (f ∘ directionInner) p ∂(baseMeasure.map (correlatedMap (-1)))) = f (-1)
  rw [integral_map (measurable_correlatedMap (-1)).aemeasurable
    (hf.comp measurable_directionInner).aestronglyMeasurable]
  have hae : (fun p : E × E => (f ∘ directionInner) (correlatedMap (-1) p)) =ᵐ[baseMeasure]
      fun _ => f (-1) := by
    refine baseMeasure_ae_fst_ne_zero.mono fun p hp => ?_
    exact congrArg f (baseDirectionInner_neg_one p hp)
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

theorem gramRowEval_neg {I : Type*} [Fintype I]
    (u : EuclideanSpace ℝ I) (Z : Fin 3 → EuclideanSpace ℝ I) :
    gramRowEval (-u) Z = -gramRowEval u Z := by
  ext i
  simp [gramRowEval, inner_neg_left]

/-- **`G80b` (Unconditional All-Range Joint 3-Row Gaussian Rounding Moments)**:
For any finite index type `I`, any vertex Gram assignment `gVec : V → EuclideanSpace ℝ I`,
and **any** pair of vertices `u, w ∈ V` with `‖gVec u‖ = 1` and `‖gVec w‖ = 1`
(including the collinear endpoints `⟪gVec u, gVec w⟫ = ±1`), the expectations of
`blochInner`, `cardBaselineEnergy`, and `cardPositiveGain` under `threeRowLaw I`
equal the exact `correlatedLaw ⟪gVec u, gVec w⟫` expectations. -/
theorem threeRowLaw_directionInner_moments_unconditional {V I : Type*} [Fintype I]
    (gVec : V → EuclideanSpace ℝ I) {u w : V}
    (hu : ‖gVec u‖ = 1) (hw : ‖gVec w‖ = 1) :
    (∫ Z : Fin 3 → EuclideanSpace ℝ I,
        blochInner (gramRoundedBloch gVec Z u) (gramRoundedBloch gVec Z w) ∂(threeRowLaw I)) =
      directionCorrelation ⟪gVec u, gVec w⟫ ∧
    (∫ Z : Fin 3 → EuclideanSpace ℝ I,
        cardBaselineEnergy
          (blochInner (gramRoundedBloch gVec Z u) (gramRoundedBloch gVec Z w)) ∂(threeRowLaw I)) =
      (∫ p : E × E, cardBaselineEnergy (directionInner p) ∂(correlatedLaw ⟪gVec u, gVec w⟫)) ∧
    (∫ Z : Fin 3 → EuclideanSpace ℝ I,
        cardPositiveGain
          (blochInner (gramRoundedBloch gVec Z u) (gramRoundedBloch gVec Z w)) ∂(threeRowLaw I)) =
      ∫ p : E × E, cardPositiveGain (directionInner p) ∂(correlatedLaw ⟪gVec u, gVec w⟫) := by
  obtain ⟨⟨hge, hle⟩, hiff1, hiff_neg1⟩ := unit_inner_bounds_and_collinear_iff hu hw
  rcases lt_or_eq_of_le hge with hgt | heq_neg1
  · rcases lt_or_eq_of_le hle with hlt | heq1
    · exact threeRowLaw_directionInner_moments gVec hu hw (abs_lt.mpr ⟨hgt, hlt⟩)
    · have hwu : gVec w = gVec u := hiff1.mp heq1
      have hbloch : ∀ Z : Fin 3 → EuclideanSpace ℝ I,
          blochInner (gramRoundedBloch gVec Z u) (gramRoundedBloch gVec Z w) = 1 := by
        intro Z
        rw [blochInner_gramRoundedBloch, hwu]
        unfold directionInner
        rw [real_inner_self_eq_norm_sq, norm_direction, one_pow]
      have hmeas_base : Measurable cardBaselineEnergy := by
        unfold cardBaselineEnergy; fun_prop
      have hmeas_gain : Measurable cardPositiveGain := by
        unfold cardPositiveGain cardExcessGain; fun_prop
      simp_rw [hbloch, heq1, integral_const, probReal_univ, one_smul]
      exact ⟨directionCorrelation_one.symm,
        (correlatedLaw_one_integral_directionInner_comp cardBaselineEnergy hmeas_base).symm,
        (correlatedLaw_one_integral_directionInner_comp cardPositiveGain hmeas_gain).symm⟩
  · have heq_neg1' : ⟪gVec u, gVec w⟫ = -1 := heq_neg1.symm
    have hwu : gVec w = -gVec u := hiff_neg1.mp heq_neg1'
    have hae_bloch :
        (fun Z : Fin 3 → EuclideanSpace ℝ I =>
          blochInner (gramRoundedBloch gVec Z u) (gramRoundedBloch gVec Z w)) =ᵐ[threeRowLaw I]
        fun _ => -1 := by
      refine (threeRowLaw_ae_gramRowEval_ne_zero (gVec u) hu).mono fun Z hZ => ?_
      dsimp only
      rw [blochInner_gramRoundedBloch, hwu, gramRowEval_neg]
      unfold directionInner
      rw [direction_neg_of_ne_zero (gramRowEval (gVec u) Z) hZ,
        inner_neg_right, real_inner_self_eq_norm_sq, norm_direction]
      norm_num
    have hae_base :
        (fun Z : Fin 3 → EuclideanSpace ℝ I =>
          cardBaselineEnergy (blochInner (gramRoundedBloch gVec Z u) (gramRoundedBloch gVec Z w))) =ᵐ[threeRowLaw I]
        fun _ => cardBaselineEnergy (-1) :=
      hae_bloch.mono fun Z hZ => congrArg cardBaselineEnergy hZ
    have hae_gain :
        (fun Z : Fin 3 → EuclideanSpace ℝ I =>
          cardPositiveGain (blochInner (gramRoundedBloch gVec Z u) (gramRoundedBloch gVec Z w))) =ᵐ[threeRowLaw I]
        fun _ => cardPositiveGain (-1) :=
      hae_bloch.mono fun Z hZ => congrArg cardPositiveGain hZ
    have hmeas_base : Measurable cardBaselineEnergy := by
      unfold cardBaselineEnergy; fun_prop
    have hmeas_gain : Measurable cardPositiveGain := by
      unfold cardPositiveGain cardExcessGain; fun_prop
    rw [integral_congr_ae hae_bloch, integral_congr_ae hae_base, integral_congr_ae hae_gain]
    simp_rw [heq_neg1', integral_const, probReal_univ, one_smul]
    exact ⟨directionCorrelation_neg_one.symm,
      (correlatedLaw_neg_one_integral_directionInner_comp cardBaselineEnergy hmeas_base).symm,
      (correlatedLaw_neg_one_integral_directionInner_comp cardPositiveGain hmeas_gain).symm⟩

/-- **`G81` (Full Closed-Interval `[-1, 1/3]` Joint Three-Row Gaussian Hybrid Expectation Bound)**:
For any finite graph `(V, E_graph)` with nonnegative edge weights `w : E_graph → ℝ`, endpoints
`src dst : E_graph → V`, and unit Gram vectors `gVec : V → EuclideanSpace ℝ I` (`‖gVec v‖ = 1`)
satisfying `⟪gVec (src e), gVec (dst e)⟫ ≤ 1 / 3` (including the antiparallel endpoint
`⟪gVec (src e), gVec (dst e)⟫ = -1`), the sum of the expected hybrid edge energies under
`threeRowLaw I` dominates `idealRatio = 7679 / 12500` times the SDP objective. -/
theorem jointThreeRow_expected_hybrid_ratio_bound_closed
    {V E_graph I : Type*} [Fintype E_graph] [Fintype I]
    (w : E_graph → ℝ) (hw : ∀ e : E_graph, 0 ≤ w e)
    (src dst : E_graph → V) (gVec : V → EuclideanSpace ℝ I) (hg : ∀ v : V, ‖gVec v‖ = 1)
    (hs : ∀ e : E_graph, ⟪gVec (src e), gVec (dst e)⟫ ≤ 1 / 3) :
    idealRatio * (∑ e : E_graph, w e * cardEdgeVal ⟪gVec (src e), gVec (dst e)⟫) ≤
      ∑ e : E_graph, w e *
        ((22 / 25) *
          ((∫ Z : Fin 3 → EuclideanSpace ℝ I,
              cardBaselineEnergy
                (blochInner (gramRoundedBloch gVec Z (src e))
                  (gramRoundedBloch gVec Z (dst e))) ∂(threeRowLaw I)) +
            sdpEdgeExcess ⟪gVec (src e), gVec (dst e)⟫ *
              (∫ Z : Fin 3 → EuclideanSpace ℝ I,
                cardPositiveGain
                  (blochInner (gramRoundedBloch gVec Z (src e))
                    (gramRoundedBloch gVec Z (dst e))) ∂(threeRowLaw I))) +
          (1 - 22 / 25) * ((1 + 3 * sdpEdgeExcess ⟪gVec (src e), gVec (dst e)⟫) / 4)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  set s := ⟪gVec (src e), gVec (dst e)⟫
  have hs_lower : -1 ≤ s :=
    (unit_inner_bounds_and_collinear_iff (hg (src e)) (hg (dst e))).1.1
  obtain ⟨_, hm_base, hm_tail⟩ :=
    threeRowLaw_directionInner_moments_unconditional gVec (hg (src e)) (hg (dst e))
  change idealRatio * (w e * cardEdgeVal s) ≤
    w e * ((22 / 25) *
      ((∫ Z : Fin 3 → EuclideanSpace ℝ I,
          cardBaselineEnergy
            (blochInner (gramRoundedBloch gVec Z (src e))
              (gramRoundedBloch gVec Z (dst e))) ∂(threeRowLaw I)) +
        sdpEdgeExcess s *
          (∫ Z : Fin 3 → EuclideanSpace ℝ I,
            cardPositiveGain
              (blochInner (gramRoundedBloch gVec Z (src e))
                (gramRoundedBloch gVec Z (dst e))) ∂(threeRowLaw I))) +
      (1 - 22 / 25) * ((1 + 3 * sdpEdgeExcess s) / 4))
  rw [hm_base, hm_tail]
  have hsingle := expectedHybridEdgeEnergy_bound s hs_lower (hs e)
  unfold expectedHybridEdgeEnergy at hsingle
  rw [← mul_assoc, mul_comm idealRatio (w e), mul_assoc]
  exact mul_le_mul_of_nonneg_left hsingle (hw e)

/-! ## Part II: Bochner Integral Fubini Assembly & Samplewise Selector Domination (`G82`, `G83`) -/

/-- Samplewise hybrid edge score on vertex pair `(u, v)` with fractional matching value `xe`
under 3-row Gaussian sample `Z : Fin 3 → EuclideanSpace ℝ I`. -/
def sampleHybridEdgeScore {V I : Type*} [Fintype I]
    (gVec : V → EuclideanSpace ℝ I) (u v : V) (xe : ℝ)
    (Z : Fin 3 → EuclideanSpace ℝ I) : ℝ :=
  (22 / 25) *
    (cardBaselineEnergy (blochInner (gramRoundedBloch gVec Z u) (gramRoundedBloch gVec Z v)) +
      xe * cardPositiveGain (blochInner (gramRoundedBloch gVec Z u) (gramRoundedBloch gVec Z v))) +
    (3 / 25) * (1 / 4 + (3 / 4) * xe)

/-- Samplewise whole-graph hybrid lower bound functional under 3-row Gaussian sample `Z`. -/
def sampleHybridGraphLowerBound {V E_graph I : Type*} [Fintype E_graph] [Fintype I]
    (w : E_graph → ℝ) (src dst : E_graph → V)
    (gVec : V → EuclideanSpace ℝ I) (x : E_graph → ℝ)
    (Z : Fin 3 → EuclideanSpace ℝ I) : ℝ :=
  ∑ e : E_graph, w e * sampleHybridEdgeScore gVec (src e) (dst e) (x e) Z

theorem integrable_cardBaselineEnergy_gramRoundedBloch {V I : Type*} [Fintype I]
    (gVec : V → EuclideanSpace ℝ I) (u v : V) :
    Integrable
      (fun Z : Fin 3 → EuclideanSpace ℝ I =>
        cardBaselineEnergy (blochInner (gramRoundedBloch gVec Z u) (gramRoundedBloch gVec Z v)))
      (threeRowLaw I) := by
  simp_rw [blochInner_gramRoundedBloch]
  have hm : Measurable (fun Z : Fin 3 → EuclideanSpace ℝ I =>
      cardBaselineEnergy (directionInner (gramRowEval (gVec u) Z, gramRowEval (gVec v) Z))) := by
    unfold cardBaselineEnergy directionInner
    fun_prop
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  refine HasFiniteIntegral.of_mem_Icc 0 1 (Filter.Eventually.of_forall fun Z => ?_)
  have ht := directionInner_mem_Icc (gramRowEval (gVec u) Z, gramRowEval (gVec v) Z)
  unfold cardBaselineEnergy
  constructor <;> linarith [ht.1, ht.2]

theorem cardPositiveGain_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    cardPositiveGain t ∈ Set.Icc 0 1 := by
  unfold cardPositiveGain cardExcessGain
  rcases max_cases ((7 / 25 : ℝ) / 4 * (1 - 32 / 25 * t)) 0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · rw [h1]
    constructor <;> linarith [ht.1, ht.2]

theorem integrable_cardPositiveGain_gramRoundedBloch {V I : Type*} [Fintype I]
    (gVec : V → EuclideanSpace ℝ I) (u v : V) :
    Integrable
      (fun Z : Fin 3 → EuclideanSpace ℝ I =>
        cardPositiveGain (blochInner (gramRoundedBloch gVec Z u) (gramRoundedBloch gVec Z v)))
      (threeRowLaw I) := by
  simp_rw [blochInner_gramRoundedBloch]
  have hm : Measurable (fun Z : Fin 3 → EuclideanSpace ℝ I =>
      cardPositiveGain (directionInner (gramRowEval (gVec u) Z, gramRowEval (gVec v) Z))) := by
    unfold cardPositiveGain cardExcessGain directionInner
    fun_prop
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  refine HasFiniteIntegral.of_mem_Icc 0 1 (Filter.Eventually.of_forall fun Z => ?_)
  exact cardPositiveGain_mem_Icc (directionInner_mem_Icc (gramRowEval (gVec u) Z, gramRowEval (gVec v) Z))

theorem integrable_sampleHybridEdgeScore {V I : Type*} [Fintype I]
    (gVec : V → EuclideanSpace ℝ I) (u v : V) (xe : ℝ) :
    Integrable (sampleHybridEdgeScore gVec u v xe) (threeRowLaw I) := by
  unfold sampleHybridEdgeScore
  exact (((integrable_cardBaselineEnergy_gramRoundedBloch gVec u v).add
    ((integrable_cardPositiveGain_gramRoundedBloch gVec u v).const_mul xe)).const_mul
      (22 / 25)).add (integrable_const _)

theorem integral_sampleHybridEdgeScore {V I : Type*} [Fintype I]
    (gVec : V → EuclideanSpace ℝ I) (u v : V) (xe : ℝ) :
    (∫ Z : Fin 3 → EuclideanSpace ℝ I, sampleHybridEdgeScore gVec u v xe Z ∂(threeRowLaw I)) =
      (22 / 25) *
        ((∫ Z : Fin 3 → EuclideanSpace ℝ I,
            cardBaselineEnergy (blochInner (gramRoundedBloch gVec Z u) (gramRoundedBloch gVec Z v))
              ∂(threeRowLaw I)) +
          xe * (∫ Z : Fin 3 → EuclideanSpace ℝ I,
            cardPositiveGain (blochInner (gramRoundedBloch gVec Z u) (gramRoundedBloch gVec Z v))
              ∂(threeRowLaw I))) +
        (3 / 25) * (1 / 4 + (3 / 4) * xe) := by
  have hb := integrable_cardBaselineEnergy_gramRoundedBloch gVec u v
  have hg := integrable_cardPositiveGain_gramRoundedBloch gVec u v
  unfold sampleHybridEdgeScore
  calc
    (∫ Z : Fin 3 → EuclideanSpace ℝ I,
        ((22 / 25) *
          (cardBaselineEnergy (blochInner (gramRoundedBloch gVec Z u) (gramRoundedBloch gVec Z v)) +
            xe * cardPositiveGain (blochInner (gramRoundedBloch gVec Z u) (gramRoundedBloch gVec Z v))) +
          (3 / 25) * (1 / 4 + (3 / 4) * xe)) ∂(threeRowLaw I))
      = (∫ Z : Fin 3 → EuclideanSpace ℝ I,
          (22 / 25) *
            (cardBaselineEnergy (blochInner (gramRoundedBloch gVec Z u) (gramRoundedBloch gVec Z v)) +
              xe * cardPositiveGain (blochInner (gramRoundedBloch gVec Z u) (gramRoundedBloch gVec Z v)))
          ∂(threeRowLaw I)) +
        ∫ _ : Fin 3 → EuclideanSpace ℝ I, (3 / 25) * (1 / 4 + (3 / 4) * xe) ∂(threeRowLaw I) :=
      integral_add (((hb.add (hg.const_mul xe)).const_mul (22 / 25))) (integrable_const _)
    _ = (22 / 25) *
          (∫ Z : Fin 3 → EuclideanSpace ℝ I,
            (cardBaselineEnergy (blochInner (gramRoundedBloch gVec Z u) (gramRoundedBloch gVec Z v)) +
              xe * cardPositiveGain (blochInner (gramRoundedBloch gVec Z u) (gramRoundedBloch gVec Z v)))
            ∂(threeRowLaw I)) +
        (3 / 25) * (1 / 4 + (3 / 4) * xe) := by
      rw [integral_const_mul, integral_const, probReal_univ, one_smul]
    _ = (22 / 25) *
          ((∫ Z : Fin 3 → EuclideanSpace ℝ I,
              cardBaselineEnergy (blochInner (gramRoundedBloch gVec Z u) (gramRoundedBloch gVec Z v))
                ∂(threeRowLaw I)) +
            xe * (∫ Z : Fin 3 → EuclideanSpace ℝ I,
              cardPositiveGain (blochInner (gramRoundedBloch gVec Z u) (gramRoundedBloch gVec Z v))
                ∂(threeRowLaw I))) +
          (3 / 25) * (1 / 4 + (3 / 4) * xe) := by
      rw [integral_add hb (hg.const_mul xe), integral_const_mul]

/-- **`G82` (Bochner Integral Fubini Identity & SDP Ratio Lower Bound for `sampleHybridGraphLowerBound`)**:
For any finite graph `(V, E_graph)` with nonnegative edge weights `w : E_graph → ℝ`,
unit Gram vectors `gVec : V → EuclideanSpace ℝ I` (`‖gVec v‖ = 1`) with
`⟪gVec (src e), gVec (dst e)⟫ ≤ 1 / 3`, and any fractional matching vector `x : E_graph → ℝ`
satisfying the SDP excess constraint `sdpEdgeExcess ⟪gVec (src e), gVec (dst e)⟫ ≤ x e`:
1. `sampleHybridGraphLowerBound w src dst gVec x` is integrable under `threeRowLaw I`,
2. its expectation under `threeRowLaw I` equals the edge sum of expected hybrid edge scores, and
3. `idealRatio * (∑ e, w e * cardEdgeVal ⟪gVec (src e), gVec (dst e)⟫) ≤ ∫ Z, sampleHybridGraphLowerBound w src dst gVec x Z ∂(threeRowLaw I)`. -/
theorem integral_sampleHybridGraphLowerBound_ge_idealRatio
    {V E_graph I : Type*} [Fintype E_graph] [Fintype I]
    (w : E_graph → ℝ) (hw : ∀ e : E_graph, 0 ≤ w e)
    (src dst : E_graph → V) (gVec : V → EuclideanSpace ℝ I) (hg : ∀ v : V, ‖gVec v‖ = 1)
    (hs : ∀ e : E_graph, ⟪gVec (src e), gVec (dst e)⟫ ≤ 1 / 3)
    (x : E_graph → ℝ)
    (hx : ∀ e : E_graph, sdpEdgeExcess ⟪gVec (src e), gVec (dst e)⟫ ≤ x e) :
    Integrable (sampleHybridGraphLowerBound w src dst gVec x) (threeRowLaw I) ∧
      (∫ Z : Fin 3 → EuclideanSpace ℝ I,
          sampleHybridGraphLowerBound w src dst gVec x Z ∂(threeRowLaw I)) =
        (∑ e : E_graph, w e *
          ((22 / 25) *
            ((∫ Z : Fin 3 → EuclideanSpace ℝ I,
                cardBaselineEnergy
                  (blochInner (gramRoundedBloch gVec Z (src e))
                    (gramRoundedBloch gVec Z (dst e))) ∂(threeRowLaw I)) +
              x e *
                (∫ Z : Fin 3 → EuclideanSpace ℝ I,
                  cardPositiveGain
                    (blochInner (gramRoundedBloch gVec Z (src e))
                      (gramRoundedBloch gVec Z (dst e))) ∂(threeRowLaw I))) +
            (3 / 25) * (1 / 4 + (3 / 4) * x e))) ∧
      idealRatio * (∑ e : E_graph, w e * cardEdgeVal ⟪gVec (src e), gVec (dst e)⟫) ≤
        ∫ Z : Fin 3 → EuclideanSpace ℝ I,
          sampleHybridGraphLowerBound w src dst gVec x Z ∂(threeRowLaw I) := by
  have hint : Integrable (sampleHybridGraphLowerBound w src dst gVec x) (threeRowLaw I) := by
    unfold sampleHybridGraphLowerBound
    exact integrable_finsetSum Finset.univ fun e _ =>
      (integrable_sampleHybridEdgeScore gVec (src e) (dst e) (x e)).const_mul (w e)
  have h_fubini :
      (∫ Z : Fin 3 → EuclideanSpace ℝ I,
          sampleHybridGraphLowerBound w src dst gVec x Z ∂(threeRowLaw I)) =
        ∑ e : E_graph, w e *
          ((22 / 25) *
            ((∫ Z : Fin 3 → EuclideanSpace ℝ I,
                cardBaselineEnergy
                  (blochInner (gramRoundedBloch gVec Z (src e))
                    (gramRoundedBloch gVec Z (dst e))) ∂(threeRowLaw I)) +
              x e *
                (∫ Z : Fin 3 → EuclideanSpace ℝ I,
                  cardPositiveGain
                    (blochInner (gramRoundedBloch gVec Z (src e))
                      (gramRoundedBloch gVec Z (dst e))) ∂(threeRowLaw I))) +
            (3 / 25) * (1 / 4 + (3 / 4) * x e)) := by
    unfold sampleHybridGraphLowerBound
    rw [integral_finsetSum Finset.univ fun e _ =>
      (integrable_sampleHybridEdgeScore gVec (src e) (dst e) (x e)).const_mul (w e)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_const_mul, integral_sampleHybridEdgeScore]
  refine ⟨hint, h_fubini, ?_⟩
  rw [h_fubini]
  refine le_trans (jointThreeRow_expected_hybrid_ratio_bound_closed w hw src dst gVec hg hs) ?_
  refine Finset.sum_le_sum fun e _ => ?_
  have hgain_nonneg :
      0 ≤ ∫ Z : Fin 3 → EuclideanSpace ℝ I,
        cardPositiveGain
          (blochInner (gramRoundedBloch gVec Z (src e))
            (gramRoundedBloch gVec Z (dst e))) ∂(threeRowLaw I) :=
    integral_nonneg fun Z => le_max_right _ 0
  have hmul :
      sdpEdgeExcess ⟪gVec (src e), gVec (dst e)⟫ *
          (∫ Z : Fin 3 → EuclideanSpace ℝ I,
            cardPositiveGain
              (blochInner (gramRoundedBloch gVec Z (src e))
                (gramRoundedBloch gVec Z (dst e))) ∂(threeRowLaw I)) ≤
        x e *
          (∫ Z : Fin 3 → EuclideanSpace ℝ I,
            cardPositiveGain
              (blochInner (gramRoundedBloch gVec Z (src e))
                (gramRoundedBloch gVec Z (dst e))) ∂(threeRowLaw I)) :=
    mul_le_mul_of_nonneg_right (hx e) hgain_nonneg
  have hinner :
      (22 / 25) *
          ((∫ Z : Fin 3 → EuclideanSpace ℝ I,
              cardBaselineEnergy
                (blochInner (gramRoundedBloch gVec Z (src e))
                  (gramRoundedBloch gVec Z (dst e))) ∂(threeRowLaw I)) +
            sdpEdgeExcess ⟪gVec (src e), gVec (dst e)⟫ *
              (∫ Z : Fin 3 → EuclideanSpace ℝ I,
                cardPositiveGain
                  (blochInner (gramRoundedBloch gVec Z (src e))
                    (gramRoundedBloch gVec Z (dst e))) ∂(threeRowLaw I))) +
          (1 - 22 / 25) * ((1 + 3 * sdpEdgeExcess ⟪gVec (src e), gVec (dst e)⟫) / 4) ≤
        (22 / 25) *
          ((∫ Z : Fin 3 → EuclideanSpace ℝ I,
              cardBaselineEnergy
                (blochInner (gramRoundedBloch gVec Z (src e))
                  (gramRoundedBloch gVec Z (dst e))) ∂(threeRowLaw I)) +
            x e *
              (∫ Z : Fin 3 → EuclideanSpace ℝ I,
                cardPositiveGain
                  (blochInner (gramRoundedBloch gVec Z (src e))
                    (gramRoundedBloch gVec Z (dst e))) ∂(threeRowLaw I))) +
          (3 / 25) * (1 / 4 + (3 / 4) * x e) := by
    linarith [hx e, hmul]
  exact mul_le_mul_of_nonneg_left hinner (hw e)

/-- **`G83` (End-to-End Samplewise Quantum State Domination under `threeRowLaw I`)**:
For every 3-row Gaussian sample `Z : Fin 3 → EuclideanSpace ℝ I`, if `M_upm Z` and `M_sing`
are valid matchings maximizing the samplewise UPM positive-gain weight and singlet weight
over a finite family of candidate matchings `cand : J → List (V × V)` with convex weights
`p : J → ℝ` (`∀ j, 0 ≤ p j`, `∑ j, p j = 1`), and the induced fractional matching
`x e = ∑ j, p j * (if (src e, dst e) ∈ cand j then 1 else 0)` satisfies
`sdpEdgeExcess ⟪gVec (src e), gVec (dst e)⟫ ≤ x e`:
1. For every sample `Z`, `globalHybridDensity (gramRoundedBloch gVec Z) (M_upm Z) M_sing`
   is positive semidefinite with trace `1` and its quantum energy on
   `globalGraphHamiltonian w src dst` dominates `sampleHybridGraphLowerBound w src dst gVec x Z`;
2. For any integrable observable `E_quantum : (Fin 3 → EuclideanSpace ℝ I) → ℝ` bounded
   below pointwise by `(Matrix.trace (globalGraphHamiltonian w src dst * globalHybridDensity (gramRoundedBloch gVec Z) (M_upm Z) M_sing)).re`,
   its expectation under `threeRowLaw I` is at least `idealRatio` times the SDP objective. -/
theorem jointThreeRow_samplewise_globalHybridDensity_dominates
    {V E_graph I J : Type*} [DecidableEq V] [Fintype V] [Fintype E_graph] [Fintype I] [Fintype J]
    (w : E_graph → ℝ) (hw : ∀ e : E_graph, 0 ≤ w e)
    (src dst : E_graph → V) (hne : ∀ e : E_graph, src e ≠ dst e)
    (gVec : V → EuclideanSpace ℝ I) (hg : ∀ v : V, ‖gVec v‖ = 1)
    (hs : ∀ e : E_graph, ⟪gVec (src e), gVec (dst e)⟫ ≤ 1 / 3)
    (cand : J → List (V × V)) (p : J → ℝ)
    (hp0 : ∀ j : J, 0 ≤ p j) (hp1 : ∑ j : J, p j = 1)
    (hx : ∀ e : E_graph,
      sdpEdgeExcess ⟪gVec (src e), gVec (dst e)⟫ ≤
        ∑ j : J, p j * (if (src e, dst e) ∈ cand j then 1 else 0))
    (M_upm : (Fin 3 → EuclideanSpace ℝ I) → List (V × V))
    (M_sing : List (V × V))
    (hM_upm : ∀ Z, IsValidMatching (M_upm Z))
    (hM_sing : IsValidMatching M_sing)
    (horient_upm : ∀ Z (e : E_graph), (dst e, src e) ∉ M_upm Z)
    (horient_sing : ∀ e : E_graph, (dst e, src e) ∉ M_sing)
    (hdom_upm : ∀ Z (j : J),
      (∑ e : E_graph, w e * ((if (src e, dst e) ∈ cand j then 1 else 0) *
        cardPositiveGain
          (blochInner (gramRoundedBloch gVec Z (src e)) (gramRoundedBloch gVec Z (dst e))))) ≤
      ∑ e : E_graph, w e * ((if (src e, dst e) ∈ M_upm Z then 1 else 0) *
        cardPositiveGain
          (blochInner (gramRoundedBloch gVec Z (src e)) (gramRoundedBloch gVec Z (dst e)))))
    (hdom_sing : ∀ j : J,
      (∑ e : E_graph, w e * ((if (src e, dst e) ∈ cand j then 1 else 0) * (3 / 4))) ≤
      ∑ e : E_graph, w e * ((if (src e, dst e) ∈ M_sing then 1 else 0) * (3 / 4))) :
    let x : E_graph → ℝ := fun e =>
      ∑ j : J, p j * (if (src e, dst e) ∈ cand j then 1 else 0)
    (∀ Z : Fin 3 → EuclideanSpace ℝ I,
      ((globalHybridDensity (gramRoundedBloch gVec Z) (M_upm Z) M_sing).PosSemidef ∧
        Matrix.trace (globalHybridDensity (gramRoundedBloch gVec Z) (M_upm Z) M_sing) = 1) ∧
      sampleHybridGraphLowerBound w src dst gVec x Z ≤
        (Matrix.trace (globalGraphHamiltonian w src dst *
          globalHybridDensity (gramRoundedBloch gVec Z) (M_upm Z) M_sing)).re) ∧
    (∀ (E_quantum : (Fin 3 → EuclideanSpace ℝ I) → ℝ),
      Integrable E_quantum (threeRowLaw I) →
      (∀ Z : Fin 3 → EuclideanSpace ℝ I,
        (Matrix.trace (globalGraphHamiltonian w src dst *
          globalHybridDensity (gramRoundedBloch gVec Z) (M_upm Z) M_sing)).re ≤ E_quantum Z) →
      idealRatio * (∑ e : E_graph, w e * cardEdgeVal ⟪gVec (src e), gVec (dst e)⟫) ≤
        ∫ Z : Fin 3 → EuclideanSpace ℝ I, E_quantum Z ∂(threeRowLaw I)) := by
  dsimp only
  set x : E_graph → ℝ := fun e =>
    ∑ j : J, p j * (if (src e, dst e) ∈ cand j then 1 else 0)
  have hpointwise : ∀ Z : Fin 3 → EuclideanSpace ℝ I,
      ((globalHybridDensity (gramRoundedBloch gVec Z) (M_upm Z) M_sing).PosSemidef ∧
        Matrix.trace (globalHybridDensity (gramRoundedBloch gVec Z) (M_upm Z) M_sing) = 1) ∧
      sampleHybridGraphLowerBound w src dst gVec x Z ≤
        (Matrix.trace (globalGraphHamiltonian w src dst *
          globalHybridDensity (gramRoundedBloch gVec Z) (M_upm Z) M_sing)).re := by
    intro Z
    refine ⟨globalHybridDensity_posSemidef_and_trace_one
      (gramRoundedBloch gVec Z) (gramRoundedBloch_unit gVec Z)
      (M_upm Z) M_sing (hM_upm Z) hM_sing, ?_⟩
    unfold sampleHybridGraphLowerBound sampleHybridEdgeScore
    exact globalGraphHamiltonian_hybrid_dominates_convex
      w src dst hne (gramRoundedBloch gVec Z) (gramRoundedBloch_unit gVec Z)
      cand p hp0 hp1 (M_upm Z) M_sing (hM_upm Z) hM_sing
      (horient_upm Z) horient_sing (hdom_upm Z) hdom_sing
  obtain ⟨hint_lb, _, h_ideal_le⟩ :=
    integral_sampleHybridGraphLowerBound_ge_idealRatio w hw src dst gVec hg hs x hx
  refine ⟨hpointwise, fun E_quantum hint_E hle_E => ?_⟩
  refine le_trans h_ideal_le (integral_mono hint_lb hint_E fun Z => ?_)
  exact le_trans (hpointwise Z).2 (hle_E Z)

/-! ## Part III: Unconditional `W / 4` Baseline, Gate Compilation Error, and `R05` Margin Bridge (`G84`–`G86`) -/

/-- **`G84` (Unconditional `n`-Qubit Maximally-Mixed Baseline State Achieves `W / 4`)**:
For any finite graph `(V, E_graph)` with `src e ≠ dst e`, the empty-matching singlet density
`globalSingletDensity ([] : List (V × V))` is a positive semidefinite trace-`1` `n`-qubit
density matrix whose exact energy on `globalGraphHamiltonian w src dst` equals
`(1 / 4) * ∑ e : E_graph, w e`. Consequently, any upper bound `OPT` on the quantum energy of
all physical `n`-qubit density matrices satisfies `(1 / 4) * ∑ e, w e ≤ OPT` and
`∑ e, w e ≤ 4 * OPT`. -/
theorem globalGraphHamiltonian_vacuum_lower_bound
    {V E_graph : Type*} [DecidableEq V] [Fintype V] [Fintype E_graph]
    (w : E_graph → ℝ) (src dst : E_graph → V) (hne : ∀ e : E_graph, src e ≠ dst e) :
    (globalSingletDensity ([] : List (V × V))).PosSemidef ∧
      Matrix.trace (globalSingletDensity ([] : List (V × V))) = 1 ∧
      (Matrix.trace (globalGraphHamiltonian w src dst *
          globalSingletDensity ([] : List (V × V)))).re =
        (1 / 4 : ℝ) * (∑ e : E_graph, w e) ∧
      (∀ OPT : ℝ,
        (∀ σ : Matrix (V → Fin 2) (V → Fin 2) ℂ,
          σ.PosSemidef → Matrix.trace σ = 1 →
          (Matrix.trace (globalGraphHamiltonian w src dst * σ)).re ≤ OPT) →
        (1 / 4 : ℝ) * (∑ e : E_graph, w e) ≤ OPT ∧ (∑ e : E_graph, w e) ≤ 4 * OPT) := by
  have hvalid : IsValidMatching ([] : List (V × V)) := by
    unfold IsValidMatching matchingVertices
    simp
  have horient : ∀ e : E_graph, (dst e, src e) ∉ ([] : List (V × V)) := by
    intro e
    simp
  have hpsd := globalSingletDensity_posSemidef ([] : List (V × V))
  have htr := globalSingletDensity_trace_one ([] : List (V × V)) hvalid
  have henergy := globalGraphHamiltonian_singlet_energy_decomposition
    w src dst hne ([] : List (V × V)) hvalid horient
  simp only [List.not_mem_nil, ↓reduceIte, add_zero] at henergy
  have henergy' :
      (Matrix.trace (globalGraphHamiltonian w src dst *
          globalSingletDensity ([] : List (V × V)))).re =
        (1 / 4 : ℝ) * (∑ e : E_graph, w e) := by
    rw [henergy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => by ring
  refine ⟨hpsd, htr, henergy', fun OPT hOPT => ?_⟩
  have hle := hOPT (globalSingletDensity ([] : List (V × V))) hpsd htr
  rw [henergy'] at hle
  exact ⟨hle, by linarith⟩

/-- **`G85` (Two-Qubit Gate Compilation / Reduced-State Perturbation Bound, `R05`)**:
For any finite graph `(V, E_graph)` with nonnegative edge weights `w : E_graph → ℝ` and
`src e ≠ dst e`, and any two `n`-qubit operators `ρ_ideal, ρ_compiled`, the difference in
global Hamiltonian energy equals the weighted sum of two-qubit reduced-state singlet energy
differences across edges; if each edge's two-qubit reduced state incurs singlet energy loss
at most `ε_gate`, then the global energy loss is at most `ε_gate * ∑ e, w e`. -/
theorem globalGraphHamiltonian_compiled_perturbation_bound
    {V E_graph : Type*} [DecidableEq V] [Fintype V] [Fintype E_graph]
    (w : E_graph → ℝ) (hw : ∀ e : E_graph, 0 ≤ w e)
    (src dst : E_graph → V) (hne : ∀ e : E_graph, src e ≠ dst e)
    (ρ_ideal ρ_compiled : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    ((Matrix.trace (globalGraphHamiltonian w src dst * ρ_ideal)).re -
        (Matrix.trace (globalGraphHamiltonian w src dst * ρ_compiled)).re =
      ∑ e : E_graph, w e *
        ((Matrix.trace (qmcEdgeTerm * twoQubitReducedState (src e) (dst e) ρ_ideal)).re -
          (Matrix.trace (qmcEdgeTerm * twoQubitReducedState (src e) (dst e) ρ_compiled)).re)) ∧
    (∀ ε_gate : ℝ,
      (∀ e : E_graph,
        (Matrix.trace (qmcEdgeTerm * twoQubitReducedState (src e) (dst e) ρ_ideal)).re -
          (Matrix.trace (qmcEdgeTerm * twoQubitReducedState (src e) (dst e) ρ_compiled)).re ≤
          ε_gate) →
      (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ideal)).re -
          ε_gate * (∑ e : E_graph, w e) ≤
        (Matrix.trace (globalGraphHamiltonian w src dst * ρ_compiled)).re) := by
  have htr_eq (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
      (Matrix.trace (globalGraphHamiltonian w src dst * ρ)).re =
        ∑ e : E_graph, w e *
          (Matrix.trace (qmcEdgeTerm * twoQubitReducedState (src e) (dst e) ρ)).re := by
    unfold globalGraphHamiltonian
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      trace_embedTwoQubit_mul (src e) (dst e) (hne e) qmcEdgeTerm ρ]
    simp [Complex.mul_re]
  have hdiff :
      (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ideal)).re -
          (Matrix.trace (globalGraphHamiltonian w src dst * ρ_compiled)).re =
        ∑ e : E_graph, w e *
          ((Matrix.trace (qmcEdgeTerm * twoQubitReducedState (src e) (dst e) ρ_ideal)).re -
            (Matrix.trace (qmcEdgeTerm * twoQubitReducedState (src e) (dst e) ρ_compiled)).re) := by
    rw [htr_eq ρ_ideal, htr_eq ρ_compiled, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => by ring
  refine ⟨hdiff, fun ε_gate hε => ?_⟩
  have hsum_le :
      (∑ e : E_graph, w e *
        ((Matrix.trace (qmcEdgeTerm * twoQubitReducedState (src e) (dst e) ρ_ideal)).re -
          (Matrix.trace (qmcEdgeTerm * twoQubitReducedState (src e) (dst e) ρ_compiled)).re)) ≤
        ε_gate * (∑ e : E_graph, w e) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [mul_comm ε_gate (w e)]
    exact mul_le_mul_of_nonneg_left (hε e) (hw e)
  linarith

/-- **`G86` (Five-Stage Finite-Precision Error Budget & `idealRatio → finiteRatio → targetRatio` Margin Certificate, `R05`)**:
1. The exact rational approximation ratios satisfy
   `idealRatio - finiteRatio = 1 / 100000`,
   `finiteRatio - targetRatio = 1 / 100000`, and
   `targetRatio < finiteRatio ∧ finiteRatio < idealRatio`.
2. For any total edge weight `W ≥ 0` and optimal value `OPT` with `W ≤ 4 * OPT` (certified
   for all physical `n`-qubit graph Hamiltonians by `G84`), if the five algorithmic error
   stages (`ε_sdp, ε_gram, ε_gauss, ε_match, ε_gate`) satisfy
   `ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000`,
   `idealRatio * OPT ≤ E_ideal`, and
   `E_ideal - (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) * W ≤ E_compiled`,
   then `finiteRatio * OPT ≤ E_compiled`, and if `0 < OPT`, then `targetRatio * OPT < E_compiled`. -/
theorem fiveStage_finitePrecision_ratio_certificate :
    (idealRatio - finiteRatio = 1 / 100000 ∧
      finiteRatio - targetRatio = 1 / 100000 ∧
      targetRatio < finiteRatio ∧
      finiteRatio < idealRatio) ∧
    (∀ (W OPT E_ideal E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
      0 ≤ W → W ≤ 4 * OPT →
      0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
      ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
      idealRatio * OPT ≤ E_ideal →
      E_ideal - (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) * W ≤ E_compiled →
      finiteRatio * OPT ≤ E_compiled ∧
        (0 < OPT → targetRatio * OPT < E_compiled)) := by
  unfold idealRatio finiteRatio targetRatio
  refine ⟨by norm_num, ?_⟩
  intro W OPT E_ideal E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate
    hW0 hW_OPT hε0 hε_le hideal hcomp
  set ε_tot := ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate
  have hOPT0 : 0 ≤ OPT := by linarith
  have hloss : ε_tot * W ≤ (1 / 100000 : ℝ) * OPT := by
    calc
      ε_tot * W ≤ ε_tot * (4 * OPT) := mul_le_mul_of_nonneg_left hW_OPT hε0
      _ = (4 * ε_tot) * OPT := by ring
      _ ≤ (1 / 100000 : ℝ) * OPT := by
        refine mul_le_mul_of_nonneg_right ?_ hOPT0
        linarith
  have hfin : (61431 / 100000 : ℝ) * OPT ≤ E_compiled := by linarith
  refine ⟨hfin, fun hOPT_pos => ?_⟩
  have hstrict : (6143 / 10000 : ℝ) * OPT < (61431 / 100000 : ℝ) * OPT := by nlinarith
  exact lt_of_lt_of_le hstrict hfin

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.JointRoundingAndPrecisionBridge
