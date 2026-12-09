import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLaws.FiniteMaximalCoupling
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-!
# Finite-label coupling lifted to the actual sample spaces

The coupling is a concrete finite mixture of normalized restrictions. Its
marginals are the original measures on the whole spaces, not merely their
finite labels. In particular conditioning the uniform bit law on decoder
fibers preserves the complete fair-bit marginal after mixing. Empty fibers
are allowed and have zero coupling coefficients. This analytical coupling
is not a runtime oracle or an additional input to the graph algorithm.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Qatlib

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteSeedCoupling

variable {X Y J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [Fintype J] [DecidableEq J] [MeasurableSpace J] [DiscreteMeasurableSpace J]

/-- The finite label law is computed from the actual measurable fibers. -/
noncomputable def labelLaw (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → J) (hf : Measurable f) : FinDist J where
  prob i := μ.real (f ⁻¹' {i})
  nonneg i := measureReal_nonneg
  sum_one := by
    simpa using sum_measureReal_preimage_singleton (μ := μ) Finset.univ
      (fun i _ => hf (MeasurableSet.singleton i))

/-- The explicitly constructed finite mixture on the original sample spaces. -/
noncomputable def labelMixture (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X → J) (g : Y → J) (hf : Measurable f) (hg : Measurable g) : Measure (X × Y) :=
  ∑ ij : J × J,
    ENNReal.ofReal ((Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling (labelLaw μ f hf) (labelLaw ν g hg)).prob ij) •
      (cond μ (f ⁻¹' {ij.1})).prod (cond ν (g ⁻¹' {ij.2}))

private theorem positive_coefficient_fibers
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X → J) (g : Y → J) (hf : Measurable f) (hg : Measurable g) (i j : J)
    (hc : (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling (labelLaw μ f hf) (labelLaw ν g hg)).prob (i,j) ≠ 0) :
    μ (f ⁻¹' {i}) ≠ 0 ∧ ν (g ⁻¹' {j}) ≠ 0 := by
  let c := Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling (labelLaw μ f hf) (labelLaw ν g hg)
  have hp : 0 < c.prob (i,j) := lt_of_le_of_ne (c.nonneg _) (Ne.symm hc)
  have hl : c.prob (i,j) ≤ μ.real (f ⁻¹' {i}) := by
    calc
      _ ≤ ∑ k : J, c.prob (i,k) := Finset.single_le_sum (fun k _ => c.nonneg _) (Finset.mem_univ j)
      _ = _ := Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling_row _ _ i
  have hr : c.prob (i,j) ≤ ν.real (g ⁻¹' {j}) := by
    calc
      _ ≤ ∑ k : J, c.prob (k,j) := Finset.single_le_sum (fun k _ => c.nonneg _) (Finset.mem_univ i)
      _ = _ := Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling_col _ _ j
  constructor
  · intro hz
    have : μ.real (f ⁻¹' {i}) = 0 := by simp [measureReal_def, hz]
    linarith
  · intro hz
    have : ν.real (g ⁻¹' {j}) = 0 := by simp [measureReal_def, hz]
    linarith

private theorem term_map_fst
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X → J) (g : Y → J) (hf : Measurable f) (hg : Measurable g) (i j : J) :
    (ENNReal.ofReal ((Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling (labelLaw μ f hf) (labelLaw ν g hg)).prob (i,j)) •
      (cond μ (f ⁻¹' {i})).prod (cond ν (g ⁻¹' {j}))).map Prod.fst =
    ENNReal.ofReal ((Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling (labelLaw μ f hf) (labelLaw ν g hg)).prob (i,j)) •
      cond μ (f ⁻¹' {i}) := by
  by_cases hc : (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling (labelLaw μ f hf) (labelLaw ν g hg)).prob (i,j) = 0
  · simp [hc]
  · have : IsProbabilityMeasure (cond ν (g ⁻¹' {j})) :=
      cond_isProbabilityMeasure (positive_coefficient_fibers μ ν f g hf hg i j hc).2
    rw [Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_fst_prod, measure_univ, one_smul]

private theorem term_map_snd
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X → J) (g : Y → J) (hf : Measurable f) (hg : Measurable g) (i j : J) :
    (ENNReal.ofReal ((Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling (labelLaw μ f hf) (labelLaw ν g hg)).prob (i,j)) •
      (cond μ (f ⁻¹' {i})).prod (cond ν (g ⁻¹' {j}))).map Prod.snd =
    ENNReal.ofReal ((Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling (labelLaw μ f hf) (labelLaw ν g hg)).prob (i,j)) •
      cond ν (g ⁻¹' {j}) := by
  by_cases hc : (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling (labelLaw μ f hf) (labelLaw ν g hg)).prob (i,j) = 0
  · simp [hc]
  · have : IsProbabilityMeasure (cond μ (f ⁻¹' {i})) :=
      cond_isProbabilityMeasure (positive_coefficient_fibers μ ν f g hf hg i j hc).1
    rw [Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_snd_prod, measure_univ, one_smul]

theorem labelMixture_map_fst
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X → J) (g : Y → J) (hf : Measurable f) (hg : Measurable g) :
    (labelMixture μ ν f g hf hg).map Prod.fst = μ := by
  rw [labelMixture, Measure.map_finset_sum' measurable_fst.aemeasurable]
  rw [Fintype.sum_prod_type]
  simp_rw [term_map_fst]
  have hrow (i : J) :
      (∑ j : J, ENNReal.ofReal
        ((Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling (labelLaw μ f hf) (labelLaw ν g hg)).prob (i,j))) =
      μ (f ⁻¹' {i}) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
      (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling (labelLaw μ f hf) (labelLaw ν g hg)).nonneg (i,j)),
      Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling_row]
    exact ofReal_measureReal
  simp_rw [← Finset.sum_smul, hrow]
  exact sum_meas_smul_cond_fiber hf μ

theorem labelMixture_map_snd
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X → J) (g : Y → J) (hf : Measurable f) (hg : Measurable g) :
    (labelMixture μ ν f g hf hg).map Prod.snd = ν := by
  rw [labelMixture, Measure.map_finset_sum' measurable_snd.aemeasurable]
  rw [Fintype.sum_prod_type]
  simp_rw [term_map_snd]
  rw [Finset.sum_comm]
  have hcol (j : J) :
      (∑ i : J, ENNReal.ofReal
        ((Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling (labelLaw μ f hf) (labelLaw ν g hg)).prob (i,j))) =
      ν (g ⁻¹' {j}) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling (labelLaw μ f hf) (labelLaw ν g hg)).nonneg (i,j)),
      Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling_col]
    exact ofReal_measureReal
  simp_rw [← Finset.sum_smul, hcol]
  exact sum_meas_smul_cond_fiber hg ν

theorem labelMixture_probability
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X → J) (g : Y → J) (hf : Measurable f) (hg : Measurable g) :
    IsProbabilityMeasure (labelMixture μ ν f g hf hg) := by
  have : IsProbabilityMeasure ((labelMixture μ ν f g hf hg).map Prod.fst) := by
    rw [labelMixture_map_fst]
    infer_instance
  exact Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable

private theorem term_mismatch
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X → J) (g : Y → J) (hf : Measurable f) (hg : Measurable g) (i j : J) :
    (ENNReal.ofReal ((Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling (labelLaw μ f hf) (labelLaw ν g hg)).prob (i,j)) •
      (cond μ (f ⁻¹' {i})).prod (cond ν (g ⁻¹' {j}))) {xy | f xy.1 ≠ g xy.2} =
    ENNReal.ofReal (if i ≠ j then
      (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling (labelLaw μ f hf) (labelLaw ν g hg)).prob (i,j) else 0) := by
  by_cases hc : (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling (labelLaw μ f hf) (labelLaw ν g hg)).prob (i,j) = 0
  · simp [hc]
  · have hmass := positive_coefficient_fibers μ ν f g hf hg i j hc
    have : IsProbabilityMeasure (cond μ (f ⁻¹' {i})) := cond_isProbabilityMeasure hmass.1
    have : IsProbabilityMeasure (cond ν (g ⁻¹' {j})) := cond_isProbabilityMeasure hmass.2
    have ha : ∀ᵐ xy ∂(cond μ (f ⁻¹' {i})).prod (cond ν (g ⁻¹' {j})),
        f xy.1 = i ∧ g xy.2 = j := by
      have hleft := (measurePreserving_fst (μ := cond μ (f ⁻¹' {i}))
        (ν := cond ν (g ⁻¹' {j}))).quasiMeasurePreserving.ae
        (ae_cond_mem (μ := μ) (hf (MeasurableSet.singleton i)))
      have hright := (measurePreserving_snd (μ := cond μ (f ⁻¹' {i}))
        (ν := cond ν (g ⁻¹' {j}))).quasiMeasurePreserving.ae
        (ae_cond_mem (μ := ν) (hg (MeasurableSet.singleton j)))
      exact hleft.and hright
    by_cases hij : i ≠ j
    · have hm : ((cond μ (f ⁻¹' {i})).prod (cond ν (g ⁻¹' {j})))
          {xy | f xy.1 ≠ g xy.2} = 1 := by
        calc
          _ = ((cond μ (f ⁻¹' {i})).prod (cond ν (g ⁻¹' {j}))) Set.univ :=
            measure_congr (ha.mono fun xy h => by
              apply propext
              change (f xy.1 ≠ g xy.2) ↔ True
              simp [h.1, h.2, hij])
          _ = 1 := measure_univ
      simp [Measure.smul_apply, hm, hij]
    · have hm : ((cond μ (f ⁻¹' {i})).prod (cond ν (g ⁻¹' {j})))
          {xy | f xy.1 ≠ g xy.2} = 0 := by
        calc
          _ = ((cond μ (f ⁻¹' {i})).prod (cond ν (g ⁻¹' {j}))) ∅ :=
            measure_congr (ha.mono fun xy h => by
              apply propext
              change (f xy.1 ≠ g xy.2) ↔ False
              simp [h.1, h.2, hij])
          _ = 0 := measure_empty
      simp [Measure.smul_apply, hm, hij]

theorem labelMixture_mismatch
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X → J) (g : Y → J) (hf : Measurable f) (hg : Measurable g) :
    (labelMixture μ ν f g hf hg).real {xy | f xy.1 ≠ g xy.2} =
      (1/2 : ℝ) * ∑ j : J, |μ.real (f ⁻¹' {j}) - ν.real (g ⁻¹' {j})| := by
  have hmeasure : (labelMixture μ ν f g hf hg) {xy | f xy.1 ≠ g xy.2} =
      ENNReal.ofReal (Qatlib.Concepts.MonteCarloMean.FinDistBounds.tvDist (labelLaw μ f hf) (labelLaw ν g hg)) := by
    unfold labelMixture
    simp only [Measure.coe_finsetSum, Finset.sum_apply]
    have hm (ij : J × J) := term_mismatch μ ν f g hf hg ij.1 ij.2
    simp_rw [hm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ij _ => by
      split_ifs
      · exact (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling (labelLaw μ f hf) (labelLaw ν g hg)).nonneg ij
      · exact le_rfl), Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling_mismatch]
  rw [measureReal_def, hmeasure, ENNReal.toReal_ofReal (by
    unfold Qatlib.Concepts.MonteCarloMean.FinDistBounds.tvDist
    positivity)]
  rfl

/-- Both whole-space marginals and the sharp finite-label mismatch are derived
from a concrete mixture. No positivity of individual fibers is assumed. -/
theorem exists_finite_label_coupling
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X → J) (g : Y → J) (hf : Measurable f) (hg : Measurable g) :
    ∃ κ : Measure (X × Y), IsProbabilityMeasure κ ∧
      MeasurePreserving Prod.fst κ μ ∧ MeasurePreserving Prod.snd κ ν ∧
      κ.real {xy | f xy.1 ≠ g xy.2} =
        (1/2 : ℝ) * ∑ j : J, |μ.real (f ⁻¹' {j}) - ν.real (g ⁻¹' {j})| :=
  ⟨labelMixture μ ν f g hf hg, labelMixture_probability μ ν f g hf hg,
    ⟨measurable_fst, labelMixture_map_fst μ ν f g hf hg⟩,
    ⟨measurable_snd, labelMixture_map_snd μ ν f g hf hg⟩,
    labelMixture_mismatch μ ν f g hf hg⟩

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteSeedCoupling
