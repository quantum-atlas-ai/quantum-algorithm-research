import QuantumAlgorithmResearch.QuantumMaxCutConstructive.CommonGaussianBitCoupling
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualFairBitCoupling
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RationalGaussianDensity
import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLaws.FiniteMaximalCoupling
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteSeedCoupling
import Qatlib.Concepts.FairRandomBits.RationalReject.FiniteLaws
import Mathlib.MeasureTheory.Measure.MeasureSpace
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

set_option autoImplicit false

open scoped BigOperators
open Qatlib MeasureTheory
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling FiniteSeedCoupling

private def pointZero : FinDist (Fin 3) where
  prob := ![1,0,0]
  nonneg := by intro i; fin_cases i <;> norm_num
  sum_one := by norm_num [Fin.sum_univ_succ]

private def pointTwo : FinDist (Fin 3) where
  prob := ![0,0,1]
  nonneg := by intro i; fin_cases i <;> norm_num
  sum_one := by norm_num [Fin.sum_univ_succ]

-- Disjoint supports have unavoidable failure one, and the constructed joint
-- law sends the source mass to the actual target label, retaining the zero bin.
example : (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling pointZero pointTwo).prob (0,2) = 1 := by
  norm_num [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling_apply, Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.couplingWeight, Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.residualMass, Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.leftResidual,
    Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.rightResidual, Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.commonMass, pointZero, pointTwo, Fin.sum_univ_succ]
example : (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling pointZero pointTwo).prob (1,1) = 0 := by
  rw [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling_apply, Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.couplingWeight_diag]
  norm_num [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.commonMass, pointZero, pointTwo]
example : (∑ ij : Fin 3 × Fin 3, if ij.1 ≠ ij.2 then
    (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling pointZero pointTwo).prob ij else 0) = 1 := by
  rw [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling_mismatch]
  norm_num [Qatlib.Concepts.MonteCarloMean.FinDistBounds.tvDist, pointZero, pointTwo, Fin.sum_univ_succ]

-- The residual division remains valid at zero residual mass; no positivity
-- assumption is added when the two laws coincide.
example {J : Type*} [Fintype J] [DecidableEq J] (p : FinDist J) :
    (∑ ij : J × J, if ij.1 ≠ ij.2 then (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling p p).prob ij else 0) = 0 := by
  rw [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling.coupling_mismatch]
  simp [Qatlib.Concepts.MonteCarloMean.FinDistBounds.tvDist]

-- Literal whole-space coupling target. Both projections preserve the full
-- measures, which is stronger than preserving only their categorical labels.
example {X Y J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype J] [DecidableEq J] [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X → J) (g : Y → J) (hf : Measurable f) (hg : Measurable g) :
    ∃ κ : Measure (X × Y), IsProbabilityMeasure κ ∧
      MeasurePreserving Prod.fst κ μ ∧ MeasurePreserving Prod.snd κ ν ∧
      κ.real {xy | f xy.1 ≠ g xy.2} =
        (1/2 : ℝ) * ∑ j : J, |μ.real (f ⁻¹' {j}) - ν.real (g ⁻¹' {j})| :=
  exists_finite_label_coupling μ ν f g hf hg

open Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling ActualFairBitCoupling RationalGaussianDensity

-- The second marginal contains every bit string, not only one representative
-- per bucket. The outside-bin mass is visible because no bit string rejects.
example {N : ℕ} (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF N) (b : ℕ)
    (bin : ℝ → Option (Fin N)) (hbin : Measurable bin) :
    ∃ κ : Measure (ℝ × (Fin b → Bool)), IsProbabilityMeasure κ ∧
      MeasurePreserving Prod.fst κ (ProbabilityTheory.gaussianReal 0 1) ∧
      MeasurePreserving Prod.snd κ (PMF.uniformOfFintype' (Fin b → Bool)).toMeasure ∧
      κ.real {xb | bin xb.1 ≠ (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted C b xb.2).1} =
        (1/2 : ℝ) * ((ProbabilityTheory.gaussianReal 0 1).real (bin ⁻¹' {none}) +
          ∑ j : Fin N, |(ProbabilityTheory.gaussianReal 0 1).real (bin ⁻¹' {some j}) -
            ((Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.bucketWeight C b j : ℚ) / (2 ^ b : ℚ) : ℝ)|) :=
  by simpa only [fairBitMeasure, actualDecoder, Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.outputMass, Rat.cast_div] using
    exists_gaussian_fair_bit_coupling C b bin hbin

-- Exact arithmetic fixtures for the actual reciprocal-Taylor table; the
-- chosen degree satisfies the same R05 density rule for T=2.
example : tableWeight 2 1 23 0 = 1 := by
  norm_num [tableWeight, RationalGaussianDensity.midpoint, rationalTaylorSum,
    Finset.sum_range_succ]
example (j : Fin 5) :
    |(tableWeight 2 5 23 j : ℝ) - Real.exp (-((midpoint 2 5 j : ℝ) ^ 2 / 2))| ≤
      (1 / 1000000 : ℝ) := by
  simpa using tableWeight_error_le 2 (by norm_num) 5 23 (by norm_num)
    (1 / 1000000) (by norm_num) j

-- The precision premise is only a rational dyadic comparison. The desired
-- exponential approximation itself is proved, including its error sign.
example (T : ℚ) (hT : 0 ≤ T) (N K : ℕ)
    (hK : 6 * (T : ℝ) ^ 2 ≤ ((K + 1 : ℕ) : ℝ)) (j : Fin N) :
    0 ≤ (tableWeight T N K j : ℝ) - Real.exp (-((midpoint T N j : ℝ) ^ 2 / 2)) ∧
      (tableWeight T N K j : ℝ) - Real.exp (-((midpoint T N j : ℝ) ^ 2 / 2)) ≤
        (1 / 2 : ℝ) ^ K := tableWeight_error T hT N K hK j

example (b : ℕ) (bits : Fin b → Bool) :
    (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted (tableCDF 2 5 23 (by decide)) b bits).1 ≠ none :=
  tableCDF_no_rejection 2 5 23 (by decide) b bits

open CommonGaussianBitCoupling StarBoundsAndGramRounding

-- One source measure supplies both the original joint Gaussian law and the
-- entire row-major fair tape. Neither marginal is an input hypothesis.
example {N : ℕ} (n : ℕ) (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF N) (b : ℕ)
    (bin : ℝ → Option (Fin N)) (hbin : Measurable bin) :
    ∃ μ : Measure (Fin 3 → Fin n → (ℝ × (Fin b → Bool))), IsProbabilityMeasure μ ∧
      MeasurePreserving (gaussianMatrix (n := n) (b := b)) μ (threeRowLaw (Fin n)) ∧
      MeasurePreserving (fullSeed (n := n) (b := b)) μ
        (PMF.uniformOfFintype' (Fin (3 * n * b) → Bool)).toMeasure ∧
      MeasurableSet {ω : SampleSpace n b |
        ∀ a k, bin (ω a k).1 = (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted C b (ω a k).2).1} ∧
      μ.real {ω : SampleSpace n b |
        ∀ a k, bin (ω a k).1 = (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted C b (ω a k).2).1}ᶜ ≤
        (3 * n : ℝ) * ((1 / 2 : ℝ) *
          ((ProbabilityTheory.gaussianReal 0 1).real (bin ⁻¹' {none}) +
            ∑ j : Fin N, |(ProbabilityTheory.gaussianReal 0 1).real (bin ⁻¹' {some j}) -
              (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.outputMass C b j : ℝ)|)) :=
  exists_common_gaussian_bit_coupling n C b bin hbin

-- The bit at the end of row 2/column 1 is the final bit of the 18-bit tape.
example : (flatIndex (n := 2) (b := 3) 2 1 2).val = 17 := rfl
example {n b : ℕ} (s : Fin 3 → Fin n → (Fin b → Bool))
    (a : Fin 3) (k : Fin n) (t : Fin b) :
    flattenBitsEquiv n b s (flatIndex a k t) = s a k t :=
  flattenBitsEquiv_apply_index n b s a k t

example {N : ℕ} (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF N) (b : ℕ) (bin : ℝ → Option (Fin N)) :
    goodBins 0 C b bin = Set.univ := by
  ext ω
  simp [goodBins]

example (n : ℕ) (ω ω' : SampleSpace n 0) : fullSeed ω = fullSeed ω' := by
  funext i
  have hi := i.isLt
  simp at hi

-- Agreement is with the decoder block extracted from that very same full
-- tape; an unrelated seed with the same category is not substituted.
example {N n b : ℕ} (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF N) (bin : ℝ → Option (Fin N))
    (ω : SampleSpace n b) (hω : ω ∈ goodBins n C b bin) (a : Fin 3) (k : Fin n) :
    bin (gaussianMatrix ω a k) =
      (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted C b ((flattenBitsEquiv n b).symm (fullSeed ω) a k)).1 :=
  goodBins_fullSeed C bin ω hω a k
