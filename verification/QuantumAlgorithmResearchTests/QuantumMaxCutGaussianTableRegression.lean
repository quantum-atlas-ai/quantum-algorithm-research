import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianTableNormalization
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianTableDiscrepancy
import Qatlib.Concepts.FairRandomBits.RationalReject.FiniteLaws
import Mathlib.MeasureTheory.Measure.MeasureSpace
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open scoped BigOperators
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling RationalGaussianDensity GaussianTableNormalization

-- This identifies the CDF consumed by the actual fair-bit decoder, rather
-- than introducing an unrelated normalized probability vector.
example (T : ℚ) (N K : ℕ) (hN : 0 < N) (j : Fin N) :
    (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.inputMass (tableCDF T N K hN) j : ℝ) =
      (tableWeight T N K j : ℝ) / ∑ i : Fin N, (tableWeight T N K i : ℝ) :=
  tableCDF_inputMass_cast T N K hN j

-- Positivity of the approximate mass suffices even when it is much smaller
-- than the true mass; no assumed accuracy of normalization is required.
example {J : Type*} [Fintype J] (a b : J → ℝ)
    (hb : ∀ j, 0 ≤ b j) (hA : 0 < ∑ j, a j) (hB : 0 < ∑ j, b j) :
    (1 / 2 : ℝ) * ∑ j, |a j / (∑ i, a i) - b j / (∑ i, b i)| ≤
      (∑ j, |a j - b j|) / (∑ j, a j) :=
  normalized_halfL1_le a b hb hA hB

private def sparseWeights : Fin 3 → ℚ := ![0, 1, 3]
private theorem sparse_nonneg (j : Fin 3) : 0 ≤ sparseWeights j := by
  fin_cases j <;> norm_num [sparseWeights]
private theorem sparse_total : 0 < ∑ j : Fin 3, sparseWeights j := by
  norm_num [sparseWeights, Fin.sum_univ_succ]
private def sparseCDF : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF 3 := Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.ofWeights sparseWeights sparse_nonneg sparse_total

-- An actual zero-width first category remains zero; the following nonzero
-- category gets its normalized mass despite the repeated CDF endpoint.
example : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.inputMass sparseCDF 0 = 0 := by
  rw [sparseCDF, inputMass_ofWeights]
  norm_num [sparseWeights, Fin.sum_univ_succ]
example : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.inputMass sparseCDF 1 = 1 / 4 := by
  rw [sparseCDF, inputMass_ofWeights]
  norm_num [sparseWeights, Fin.sum_univ_succ]

example {N : ℕ} (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF N) (b : ℕ) :
    (1 / 2 : ℝ) * ∑ j : Fin N,
      |(Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.inputMass C j : ℝ) - (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.outputMass C b j : ℝ)| ≤ (N : ℝ) / 2 ^ b :=
  dyadic_halfL1_bound C b

open UniformGaussianBins GaussianTableDiscrepancy
open MeasureTheory ProbabilityTheory

-- Literal endpoints distinguish the actual half-open convention: the left
-- endpoint is sampled in cell zero, the right endpoint is the tail label.
example : uniformBin 2 4 (-2) = some 0 := by
  apply (uniformBin_some_iff (by norm_num) (by norm_num) _ _).mpr
  norm_num [uniformCell, uniformEndpoint, uniformWidth]
example : uniformBin 2 4 2 = none := by
  rw [uniformBin_none_iff (by norm_num) (by norm_num)]
  norm_num
example : uniformBin 2 4 (-3) = none := by
  rw [uniformBin_none_iff (by norm_num) (by norm_num)]
  norm_num
example : uniformBin 2 4 0 = some 2 := by
  apply (uniformBin_some_iff (by norm_num) (by norm_num) _ _).mpr
  norm_num [uniformCell, uniformEndpoint, uniformWidth]

-- This is an analytic classification map, total also at degenerate inputs.
-- The actual positive-weight table still requires a positive cell count.
example (x : ℝ) : uniformBin 2 0 x = none := by
  simp [uniformBin, checkedBinIndex]
example (N : ℕ) (x : ℝ) : uniformBin 0 N x = none := by
  simp [uniformBin]

example (j : Fin 4) (x : ℝ) (hx : uniformBin 2 4 x = some j) :
    |x - (midpoint 2 4 j : ℝ)| ≤ (1 / 2 : ℝ) := by
  have he := abs_sub_midpoint_le (by norm_num) (by norm_num) j hx
  norm_num [uniformWidth] at he
  exact he

-- No supplied density, integration, normalization or TV error occurs in the
-- premises; the only precision condition is a rational dyadic comparison.
example (T δ : ℚ) (hT : 2 ≤ T) (N K b : ℕ) (hN : 0 < N)
    (hK : 6 * (T : ℝ) ^ 2 ≤ ((K + 1 : ℕ) : ℝ))
    (hδ : (1 / 2 : ℚ) ^ K ≤ δ) :
    (1 / 2 : ℝ) * ∑ j : Fin N,
      |(cond (gaussianReal 0 1) (Set.Ico (-(T : ℝ)) (T : ℝ))).real
          (uniformCell T N j) - (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.outputMass (tableCDF T N K hN) b j : ℝ)| ≤
      (T : ℝ) * (2 * (T : ℝ) / (N : ℝ)) + 2 * (T : ℝ) * (δ : ℝ) +
        (N : ℝ) / 2 ^ b :=
  conditional_gaussian_table_tv_bound T δ hT N K b hN hK hδ

open CommonGaussianBitCoupling StarBoundsAndGramRounding

-- Both full marginals and the numerical failure estimate are conclusions
-- for one measure. The Gaussian is not conditioned in this final consumer.
example (T δ : ℚ) (hT : 2 ≤ T) (n N K b : ℕ) (hN : 0 < N)
    (hK : 6 * (T : ℝ) ^ 2 ≤ ((K + 1 : ℕ) : ℝ))
    (hδ : (1 / 2 : ℚ) ^ K ≤ δ) :
    ∃ μ : Measure (Fin 3 → Fin n → (ℝ × (Fin b → Bool))), IsProbabilityMeasure μ ∧
      MeasurePreserving (gaussianMatrix (n := n) (b := b)) μ (threeRowLaw (Fin n)) ∧
      MeasurePreserving (fullSeed (n := n) (b := b)) μ
        (PMF.uniformOfFintype' (Fin (3 * n * b) → Bool)).toMeasure ∧
      MeasurableSet {ω : SampleSpace n b | ∀ a k,
        uniformBin T N (ω a k).1 = (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted (tableCDF T N K hN) b (ω a k).2).1} ∧
      μ.real {ω : SampleSpace n b | ∀ a k,
        uniformBin T N (ω a k).1 = (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted (tableCDF T N K hN) b (ω a k).2).1}ᶜ ≤
        (3 * n : ℝ) * (1 / (T : ℝ) ^ 2 + (T : ℝ) * (2 * (T : ℝ) / (N : ℝ)) +
          2 * (T : ℝ) * (δ : ℝ) + (N : ℝ) / 2 ^ b) :=
  exists_actual_table_common_coupling T δ hT n N K b hN hK hδ

-- The good-event estimate refers to the actual midpoint of the decoded
-- block from this same full seed, not another seed with the same law.
example (T : ℚ) (hT : 0 < T) (n N K b : ℕ) (hN : 0 < N)
    (ω : SampleSpace n b)
    (hω : ∀ a k, uniformBin T N (ω a k).1 =
      (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted (tableCDF T N K hN) b (ω a k).2).1)
    (a : Fin 3) (k : Fin n) :
    |(ω a k).1 - (sampleMidpoint T N K hN b
      ((flattenBitsEquiv n b).symm (fullSeed ω) a k) : ℝ)| ≤
      (2 * (T : ℝ) / (N : ℝ)) / 2 :=
  goodBins_sampleMidpoint_error T hT n N K b hN ω hω a k
