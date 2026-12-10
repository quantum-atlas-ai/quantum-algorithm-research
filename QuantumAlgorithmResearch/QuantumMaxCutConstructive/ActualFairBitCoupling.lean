import Qatlib.Concepts.FairRandomBits.RationalReject.FiniteLaws
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteSeedCoupling
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Algebra.BigOperators.Option
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-!
# Coupling actual fair-bit decoder fibers to a measurable bin map

The finite sampler's label masses are derived from its actual Boolean fibers.
The lifted coupling retains the whole uniform bit-string marginal, rather
than only a categorical output law. For an Option-valued bin map, the `none`
mass is displayed explicitly: the actual decoder never returns that label.

Specializing the first marginal to a standard Gaussian gives a one-coordinate
Gaussian/fair-bit coupling. The bin map's geometry, the rational table's
Gaussian approximation bound, and the product over all matrix coordinates
remain separate obligations. The coupling is analytical and is not a source
of extra random bits or a runtime Gaussian oracle.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Qatlib


namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualFairBitCoupling

noncomputable section

variable {N : ℕ}

/-- Finite bin labels use the discrete measurable space, including the tail label. -/
instance optionFinMeasurableSpace (N : ℕ) : MeasurableSpace (Option (Fin N)) := ⊤

instance optionFinDiscreteMeasurableSpace (N : ℕ) :
    DiscreteMeasurableSpace (Option (Fin N)) := ⟨fun _ => trivial⟩

/-- Uniform measure on the full input bit string, including all decoder fibers. -/
def fairBitMeasure (b : ℕ) : Measure (Reg b) :=
  (PMF.uniformOfFintype' (Reg b)).toMeasure

instance fairBitMeasure_probability (b : ℕ) : IsProbabilityMeasure (fairBitMeasure b) := by
  unfold fairBitMeasure
  infer_instance

/-- The actual counted decoder's output, with its Option type retained. -/
def actualDecoder (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF N) (b : ℕ) (bits : Reg b) : Option (Fin N) :=
  (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted C b bits).1

theorem measurable_actualDecoder (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF N) (b : ℕ) :
    Measurable (actualDecoder C b) := measurable_of_finite _

theorem actualDecoder_ne_none (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF N) (b : ℕ) (bits : Reg b) :
    actualDecoder C b bits ≠ none := Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted_no_rejection C b bits

theorem actualDecoder_mass_none (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF N) (b : ℕ) :
    fairBitMeasure b (actualDecoder C b ⁻¹' {none}) = 0 := by
  have he : actualDecoder C b ⁻¹' {none} = ∅ := by
    ext bits
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    exact actualDecoder_ne_none C b bits
  rw [he, measure_empty]

/-- Exact output masses follow from the proved fibers over actual Boolean inputs. -/
theorem actualDecoder_mass_some (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF N) (b : ℕ) (j : Fin N) :
    fairBitMeasure b (actualDecoder C b ⁻¹' {some j}) =
      (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.bucketWeight C b j : ℝ≥0∞) / (2 ^ b : ℝ≥0∞) := by
  have hm : MeasurableSet (actualDecoder C b ⁻¹' {some j}) :=
    (measurable_actualDecoder C b) (MeasurableSet.singleton _)
  unfold fairBitMeasure
  rw [PMF.toMeasure_apply_fintype]
  simp [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, actualDecoder,
    PMF.uniformOfFintype'_apply,
    Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted_fiber,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted_fiber]
  rfl

theorem actualDecoder_fiber_none (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF N) (b : ℕ) :
    (fairBitMeasure b).real (actualDecoder C b ⁻¹' {none}) = 0 := by
  rw [measureReal_def, actualDecoder_mass_none, ENNReal.toReal_zero]

theorem actualDecoder_fiber_some (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF N) (b : ℕ) (j : Fin N) :
    (fairBitMeasure b).real (actualDecoder C b ⁻¹' {some j}) =
      (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.outputMass C b j : ℝ) := by
  rw [measureReal_def, actualDecoder_mass_some]
  simp [Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.outputMass, ENNReal.toReal_div]

/-- All Option-label masses, including the absent rejection/tail label. -/
def actualLabelMass (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF N) (b : ℕ) : Option (Fin N) → ℝ
  | none => 0
  | some j => (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.outputMass C b j : ℝ)

theorem actualDecoder_fiber_mass (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF N) (b : ℕ) (j : Option (Fin N)) :
    (fairBitMeasure b).real (actualDecoder C b ⁻¹' {j}) = actualLabelMass C b j := by
  cases j with
  | none => exact actualDecoder_fiber_none C b
  | some j => exact actualDecoder_fiber_some C b j

/-- Couple an arbitrary measurable bin map to the actual decoder input.
The second marginal is the whole uniform bit law. The exact mismatch formula
includes the bin map's `none` mass, since no actual bit string decodes to none. -/
theorem exists_actual_fair_bit_coupling
    {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF N) (b : ℕ)
    (bin : X → Option (Fin N)) (hbin : Measurable bin) :
    ∃ κ : Measure (X × Reg b), IsProbabilityMeasure κ ∧
      MeasurePreserving Prod.fst κ μ ∧
      MeasurePreserving Prod.snd κ (fairBitMeasure b) ∧
      κ.real {xb | bin xb.1 ≠ actualDecoder C b xb.2} =
        (1 / 2 : ℝ) * (μ.real (bin ⁻¹' {none}) +
          ∑ j : Fin N, |μ.real (bin ⁻¹' {some j}) - (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.outputMass C b j : ℝ)|) := by
  obtain ⟨κ, hκ, hfst, hsnd, hmis⟩ :=
    FiniteSeedCoupling.exists_finite_label_coupling μ (fairBitMeasure b)
      bin (actualDecoder C b) hbin (measurable_actualDecoder C b)
  refine ⟨κ, hκ, hfst, hsnd, ?_⟩
  rw [hmis, univ_option, Finset.sum_insertNone]
  simp only [actualDecoder_fiber_none, sub_zero, abs_of_nonneg measureReal_nonneg,
    actualDecoder_fiber_some]

/-- A standard Gaussian and the actual fair-bit string on one common space.
This supplies both marginals and exposes the exact finite-bin discrepancy;
it does not compare the continuous and discrete laws in total variation. -/
theorem exists_gaussian_fair_bit_coupling
    (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF N) (b : ℕ)
    (bin : ℝ → Option (Fin N)) (hbin : Measurable bin) :
    ∃ κ : Measure (ℝ × Reg b), IsProbabilityMeasure κ ∧
      MeasurePreserving Prod.fst κ (gaussianReal 0 1) ∧
      MeasurePreserving Prod.snd κ (fairBitMeasure b) ∧
      κ.real {xb | bin xb.1 ≠ actualDecoder C b xb.2} =
        (1 / 2 : ℝ) * ((gaussianReal 0 1).real (bin ⁻¹' {none}) +
          ∑ j : Fin N,
            |(gaussianReal 0 1).real (bin ⁻¹' {some j}) - (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.outputMass C b j : ℝ)|) :=
  exists_actual_fair_bit_coupling (gaussianReal 0 1) C b bin hbin

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualFairBitCoupling
