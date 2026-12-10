import QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchingRelaxationRounding
import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals
set_option backward.isDefEq.respectTransparency false
/-!
# Coupled finite samples and actual Hamiltonian expectations

A perturbation bound valid only on a good event does not imply an everywhere
bound. This module integrates the good event and charges the complement using
the physical energy range. Both marginals of the coupling are explicit: the
ideal three-row Gaussian and a finite output seed law. The conclusion concerns
the Hamiltonian energy of the actual finite-seed density matrices.

The coupling, its bad-event probability, and the good-event local comparison
are still input obligations. No finite Gaussian sampler or polynomial-time
executor is constructed here, and those obligations must not be replaced by
the final expected-energy inequality itself.
-/

set_option autoImplicit false

open MeasureTheory Matrix
open scoped BigOperators ComplexOrder
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open PhysicalGlobalState MatchingAugmentedSDP StarBoundsAndGramRounding TriangleSpectralBound
open EndToEndQuantumApproximation GeneralGraphStateRounding MatchingRelaxationRounding

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteSamplingEnergy

noncomputable section

/-- Integrate a good-event loss and pay the bad event using a one-sided energy
range. In particular, the good-event estimate is not asserted outside `good`. -/
theorem integral_loss_of_good_event
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (good : Set Ω) (hgood : MeasurableSet good)
    (W ε p : ℝ) (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hprob : μ.real goodᶜ ≤ p)
    (hupper : ∀ ω, f ω ≤ W) (hnonneg : ∀ ω, 0 ≤ g ω)
    (hlocal : ∀ ω ∈ good, f ω - ε * W ≤ g ω) :
    (∫ ω, f ω ∂μ) - (ε + p) * W ≤ ∫ ω, g ω ∂μ := by
  classical
  have hi : Integrable (goodᶜ.indicator (fun _ : Ω => W)) μ :=
    (integrable_const W).indicator hgood.compl
  have hmono := integral_mono hf ((hg.add (integrable_const (ε * W))).add hi)
    (fun ω => show f ω ≤ g ω + ε * W + goodᶜ.indicator (fun _ : Ω => W) ω from by
      by_cases hω : ω ∈ good
      · simpa only [Set.indicator_of_notMem (show ω ∉ goodᶜ from fun hn => hn hω), add_zero]
          using (sub_le_iff_le_add.mp (hlocal ω hω))
      · rw [Set.indicator_of_mem (show ω ∈ goodᶜ from hω)]
        linarith [hnonneg ω, hupper ω, mul_nonneg hε hW])
  change (∫ ω, f ω ∂μ) ≤
    ∫ ω, g ω + ε * W + goodᶜ.indicator (fun _ : Ω => W) ω ∂μ at hmono
  rw [integral_add (f := fun ω => g ω + ε * W)
      (g := goodᶜ.indicator (fun _ : Ω => W))
      (hg.add (integrable_const (ε * W))) hi,
    integral_add hg (integrable_const (ε * W)), integral_const,
    integral_indicator_const W hgood.compl] at hmono
  simp only [probReal_univ, smul_eq_mul] at hmono
  have hpW := mul_le_mul_of_nonneg_right hprob hW
  linarith

/-- Every physical density has statement-normalized graph energy in `[0,W]`,
including zero weights and the empty edge type. -/
theorem graph_density_energy_bounds
    {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    0 ≤ (Matrix.trace (globalGraphHamiltonian w src dst * ρ)).re ∧
      (Matrix.trace (globalGraphHamiltonian w src dst * ρ)).re ≤ ∑ e : E, w e := by
  have heq : (Matrix.trace (globalGraphHamiltonian w src dst * ρ)).re =
      ∑ e : E, w e * (Matrix.trace
        (embedTwoQubit (src e) (dst e) qmcEdgeTerm * ρ)).re := by
    unfold globalGraphHamiltonian
    rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro e _
    simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [heq]
  constructor
  · exact Finset.sum_nonneg fun e _ => mul_nonneg (hw e)
      (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr _ _ (hne e)).1
  · apply Finset.sum_le_sum
    intro e _
    exact (mul_le_mul_of_nonneg_left
      (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr _ _ (hne e)).2
      (hw e)).trans_eq (mul_one _)

/-- Actual finite-seed expected Hamiltonian energy under an explicit coupling.
Only the good-event comparison is required locally. The bad-event cost is
derived from positivity and trace one, not assumed as an aggregate loss. -/
theorem finite_seed_energy_of_coupling
    {V E S Ω : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Ω]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (C : Matrix V V ℝ) (x : E → ℝ) (h : MatchingRelaxationFeasible src dst C x)
    (ν : Measure S) [IsProbabilityMeasure ν]
    (ρ : S → Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (hρ : ∀ s, (ρ s).PosSemidef) (htr : ∀ s, Matrix.trace (ρ s) = 1)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Fin 3 → EuclideanSpace ℝ V) (seed : Ω → S)
    (hZ : MeasurePreserving Z μ (threeRowLaw V))
    (hseed : MeasurePreserving seed μ ν)
    (good : Set Ω) (hgood : MeasurableSet good)
    (ε p : ℝ) (hε : 0 ≤ ε) (hprob : μ.real goodᶜ ≤ p)
    (hlocal : ∀ ω ∈ good,
      sampleQuantumHybridEnergy w src dst (graphMatchingCandidate src dst)
          (emptyGraphMatchingIndex src dst) (relaxationGramVec C) (Z ω) -
        ε * (∑ e : E, w e) ≤
      (Matrix.trace (globalGraphHamiltonian w src dst * ρ (seed ω))).re) :
    idealRatio * matchingRelaxationObjective w src dst C -
        (ε + p) * (∑ e : E, w e) ≤
      ∫ s, (Matrix.trace (globalGraphHamiltonian w src dst * ρ s)).re ∂ν := by
  let f := sampleQuantumHybridEnergy w src dst (graphMatchingCandidate src dst)
    (emptyGraphMatchingIndex src dst) (relaxationGramVec C)
  let g := fun s => (Matrix.trace (globalGraphHamiltonian w src dst * ρ s)).re
  obtain ⟨hstate, hmeas, hint, hideal⟩ :=
    matchingRelaxation_idealRatio w hw src dst hne hsimple C x h
  have hg : Integrable g ν := Integrable.of_finite
  have hfi : Integrable (fun ω => f (Z ω)) μ :=
    hZ.integrable_comp_of_integrable hint
  have hgi : Integrable (fun ω => g (seed ω)) μ :=
    hseed.integrable_comp_of_integrable hg
  have hfmap : (∫ ω, f (Z ω) ∂μ) = ∫ z, f z ∂(threeRowLaw V) := by
    rw [← hZ.map_eq]
    exact (integral_map hZ.measurable.aemeasurable
      (hZ.map_eq.symm ▸ hint.aestronglyMeasurable)).symm
  have hgmap : (∫ ω, g (seed ω) ∂μ) = ∫ s, g s ∂ν := by
    rw [← hseed.map_eq]
    exact (integral_map hseed.measurable.aemeasurable
      (hseed.map_eq.symm ▸ hg.aestronglyMeasurable)).symm
  have hbound := integral_loss_of_good_event μ (fun ω => f (Z ω))
    (fun ω => g (seed ω)) hfi hgi good hgood (∑ e : E, w e) ε p
    (Finset.sum_nonneg fun e _ => hw e) hε hprob
    (fun ω => (graph_density_energy_bounds w hw src dst hne _
      (hstate (Z ω)).1 (hstate (Z ω)).2).2)
    (fun ω => (graph_density_energy_bounds w hw src dst hne _
      (hρ (seed ω)) (htr (seed ω))).1) hlocal
  rw [hfmap, hgmap] at hbound
  exact le_trans (sub_le_sub_right hideal _) hbound

/-- Uniform finite-bit expectations are literal averages over all bit strings.
This does not assume an unimplemented sampler's law is uniform. -/
theorem fair_bits_expectation (b : ℕ) (f : (Fin b → Bool) → ℝ) :
    (∫ s, f s ∂(PMF.uniformOfFintype' (Fin b → Bool)).toMeasure) =
      (2 ^ b : ℝ)⁻¹ * ∑ s : Fin b → Bool, f s := by
  rw [PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype'_apply, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    smul_eq_mul, Finset.mul_sum]

/-- The R05 sampling constants give a literal finite-bit Hamiltonian average.
The bad-event term `37β/500` is paid even though the local comparison only
holds on `good`. Constructing this coupling for a specific table sampler is
still a separate obligation. -/
theorem fair_bits_r05_energy_of_coupling
    {V E Ω : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    [MeasurableSpace Ω]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (C : Matrix V V ℝ) (x : E → ℝ) (h : MatchingRelaxationFeasible src dst C x)
    (b : ℕ) (ρ : (Fin b → Bool) → Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (hρ : ∀ s, (ρ s).PosSemidef) (htr : ∀ s, Matrix.trace (ρ s) = 1)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Fin 3 → EuclideanSpace ℝ V) (seed : Ω → Fin b → Bool)
    (hZ : MeasurePreserving Z μ (threeRowLaw V))
    (hseed : MeasurePreserving seed μ (PMF.uniformOfFintype' (Fin b → Bool)).toMeasure)
    (good : Set Ω) (hgood : MeasurableSet good)
    (β : ℝ) (hβ : 0 ≤ β) (hprob : μ.real goodᶜ ≤ (37 / 500 : ℝ) * β)
    (hlocal : ∀ ω ∈ good,
      sampleQuantumHybridEnergy w src dst (graphMatchingCandidate src dst)
          (emptyGraphMatchingIndex src dst) (relaxationGramVec C) (Z ω) -
        (176 / 15625 : ℝ) * β * (∑ e : E, w e) ≤
      (Matrix.trace (globalGraphHamiltonian w src dst * ρ (seed ω))).re) :
    idealRatio * matchingRelaxationObjective w src dst C -
        (5329 / 62500 : ℝ) * β * (∑ e : E, w e) ≤
      (2 ^ b : ℝ)⁻¹ * ∑ s : Fin b → Bool,
        (Matrix.trace (globalGraphHamiltonian w src dst * ρ s)).re := by
  have ht := finite_seed_energy_of_coupling w hw src dst hne hsimple C x h
    (PMF.uniformOfFintype' (Fin b → Bool)).toMeasure ρ hρ htr μ Z seed hZ hseed
    good hgood ((176 / 15625 : ℝ) * β) ((37 / 500 : ℝ) * β)
    (mul_nonneg (by norm_num) hβ) hprob hlocal
  rw [fair_bits_expectation] at ht
  convert ht using 1
  ring

/-- Conditional density after averaging exactly `a` auxiliary fair bits.
The first seed may describe the finite Gaussian sample; the auxiliary bits
may implement the outer branch and singleton mixture coins. -/
def fairBitAverageDensity {I : Type*} (a : ℕ)
    (out : (Fin a → Bool) → Matrix I I ℂ) : Matrix I I ℂ :=
  (2 ^ a : ℝ)⁻¹ • ∑ t : Fin a → Bool, out t

theorem fairBitAverageDensity_physical
    {I : Type*} [Fintype I] [DecidableEq I]
    (a : ℕ) (out : (Fin a → Bool) → Matrix I I ℂ)
    (hpos : ∀ t, (out t).PosSemidef) (htrace : ∀ t, Matrix.trace (out t) = 1) :
    (fairBitAverageDensity a out).PosSemidef ∧
      Matrix.trace (fairBitAverageDensity a out) = 1 := by
  constructor
  · exact (Matrix.posSemidef_sum Finset.univ (fun t _ => hpos t)).smul (by positivity)
  · unfold fairBitAverageDensity
    rw [Matrix.trace_smul, Matrix.trace_sum]
    simp only [htrace, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
    simp [Complex.real_smul, Complex.ofReal_inv]

theorem fairBitAverageDensity_energy
    {I : Type*} [Fintype I] (H : Matrix I I ℂ)
    (a : ℕ) (out : (Fin a → Bool) → Matrix I I ℂ) :
    (Matrix.trace (H * fairBitAverageDensity a out)).re =
      (2 ^ a : ℝ)⁻¹ * ∑ t : Fin a → Bool, (Matrix.trace (H * out t)).re := by
  unfold fairBitAverageDensity
  rw [Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum,
    Complex.smul_re, Complex.re_sum, smul_eq_mul]

/-- Averaging auxiliary coins conditionally and then the main seed is exactly
the average over the independent pair of tapes, containing `b+a` fair bits. -/
theorem fairBitAverageDensity_joint_energy
    {I : Type*} [Fintype I] (H : Matrix I I ℂ) (b a : ℕ)
    (out : (Fin b → Bool) → (Fin a → Bool) → Matrix I I ℂ) :
    (2 ^ b : ℝ)⁻¹ * ∑ s : Fin b → Bool,
        (Matrix.trace (H * fairBitAverageDensity a (out s))).re =
      (2 ^ (b + a) : ℝ)⁻¹ *
        ∑ st : (Fin b → Bool) × (Fin a → Bool), (Matrix.trace (H * out st.1 st.2)).re := by
  simp_rw [fairBitAverageDensity_energy]
  rw [Fintype.sum_prod_type, ← Finset.mul_sum, pow_add, _root_.mul_inv_rev]
  ring

/-- The R05 expectation bound for actual outputs on both tapes. Local
comparison is made against the conditional density, so no false pointwise
comparison with a single randomly chosen hybrid branch is required.
`ε_out` pays the additional matching, gate and finite-coin errors. -/
theorem fair_bits_r05_joint_output_energy
    {V E Ω : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    [MeasurableSpace Ω]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (C : Matrix V V ℝ) (x : E → ℝ) (h : MatchingRelaxationFeasible src dst C x)
    (b a : ℕ)
    (out : (Fin b → Bool) → (Fin a → Bool) → Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (hpos : ∀ s t, (out s t).PosSemidef) (htrace : ∀ s t, Matrix.trace (out s t) = 1)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Fin 3 → EuclideanSpace ℝ V) (seed : Ω → Fin b → Bool)
    (hZ : MeasurePreserving Z μ (threeRowLaw V))
    (hseed : MeasurePreserving seed μ (PMF.uniformOfFintype' (Fin b → Bool)).toMeasure)
    (good : Set Ω) (hgood : MeasurableSet good)
    (β : ℝ) (hβ : 0 ≤ β) (hprob : μ.real goodᶜ ≤ (37 / 500 : ℝ) * β)
    (ε_out : ℝ) (hε_out : 0 ≤ ε_out)
    (hlocal : ∀ ω ∈ good,
      sampleQuantumHybridEnergy w src dst (graphMatchingCandidate src dst)
          (emptyGraphMatchingIndex src dst) (relaxationGramVec C) (Z ω) -
        ((176 / 15625 : ℝ) * β + ε_out) * (∑ e : E, w e) ≤
      (Matrix.trace (globalGraphHamiltonian w src dst *
        fairBitAverageDensity a (out (seed ω)))).re) :
    idealRatio * matchingRelaxationObjective w src dst C -
        ((5329 / 62500 : ℝ) * β + ε_out) * (∑ e : E, w e) ≤
      (2 ^ (b + a) : ℝ)⁻¹ *
        ∑ st : (Fin b → Bool) × (Fin a → Bool),
          (Matrix.trace (globalGraphHamiltonian w src dst * out st.1 st.2)).re := by
  have hphysical := fun s => fairBitAverageDensity_physical a (out s) (hpos s) (htrace s)
  have ht := finite_seed_energy_of_coupling w hw src dst hne hsimple C x h
    (PMF.uniformOfFintype' (Fin b → Bool)).toMeasure
    (fun s => fairBitAverageDensity a (out s)) (fun s => (hphysical s).1)
    (fun s => (hphysical s).2) μ Z seed hZ hseed good hgood
    ((176 / 15625 : ℝ) * β + ε_out) ((37 / 500 : ℝ) * β)
    (add_nonneg (mul_nonneg (by norm_num) hβ) hε_out) hprob hlocal
  rw [fair_bits_expectation, fairBitAverageDensity_joint_energy] at ht
  convert ht using 1
  ring


end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteSamplingEnergy
