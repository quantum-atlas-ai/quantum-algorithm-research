import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianBinIntegration
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianTableNormalization
import Qatlib.Concepts.FairRandomBits.RationalReject.FiniteLaws
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-!
# Actual Gaussian table discrepancy

The actual rational Taylor table is compared with the conditional Gaussian
cell masses, then with the masses produced by its actual finite-bit decoder.
The only numerical approximation premises are the degree and rational dyadic
precision inequalities. Density, integration and normalization errors are
conclusions of the preceding concrete implementations.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianTableDiscrepancy

open Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling RationalGaussianDensity UniformGaussianBins
open GaussianBinIntegration GaussianTableNormalization
open CommonGaussianBitCoupling ActualFairBitCoupling StarBoundsAndGramRounding

noncomputable section

private theorem normalized_table_halfL1_le {N : ℕ}
    (T : ℚ) (K : ℕ) (hN : 0 < N) (a : Fin N → ℝ) (hA : 0 < ∑ j, a j)
    (h : ℝ) (hh : 0 < h) :
    (1 / 2 : ℝ) * ∑ j : Fin N,
      |a j / (∑ i, a i) - (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.inputMass (tableCDF T N K hN) j : ℝ)| ≤
      (∑ j : Fin N, |a j - h * (tableWeight T N K j : ℝ)|) / (∑ i, a i) := by
  let w : Fin N → ℝ := fun j => (tableWeight T N K j : ℝ)
  have hw (j : Fin N) : 0 < w j := by
    change (0 : ℝ) < (tableWeight T N K j : ℝ)
    exact_mod_cast tableWeight_pos T N K j
  have hB : 0 < ∑ j : Fin N, h * w j :=
    Finset.sum_pos (fun j _ => mul_pos hh (hw j)) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hnorm (j : Fin N) :
      h * w j / (∑ i : Fin N, h * w i) = (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.inputMass (tableCDF T N K hN) j : ℝ) := by
    rw [tableCDF_inputMass_cast, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ hh.ne'
  have hbound := normalized_halfL1_le a (fun j => h * w j)
    (fun j => (mul_pos hh (hw j)).le) hA hB
  simpa only [hnorm] using hbound

/-- Conditional Gaussian bin error for the actual rational CDF. -/
theorem conditional_table_halfL1_bound
    (T δ : ℚ) (hT : 2 ≤ T) (N K : ℕ) (hN : 0 < N)
    (hK : 6 * (T : ℝ) ^ 2 ≤ ((K + 1 : ℕ) : ℝ))
    (hδ : (1 / 2 : ℚ) ^ K ≤ δ) :
    (1 / 2 : ℝ) * ∑ j : Fin N,
      |(cond (gaussianReal 0 1) (Set.Ico (-(T : ℝ)) (T : ℝ))).real
          (uniformCell T N j) - (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.inputMass (tableCDF T N K hN) j : ℝ)| ≤
      (T : ℝ) * uniformWidth T N + 2 * (T : ℝ) * (δ : ℝ) := by
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have hZ : 1 ≤ ∑ j : Fin N, cellKernelMass T N j := by
    rw [sum_cellKernelMass T hN]
    exact one_le_truncatedKernelMass (by exact_mod_cast hT)
  have hpos : 0 < ∑ j : Fin N, cellKernelMass T N j := lt_of_lt_of_le zero_lt_one hZ
  have hb := normalized_table_halfL1_le T K hN (cellKernelMass T N) hpos
    (uniformWidth T N) (uniformWidth_pos hT0 hN)
  have herror := table_integral_error_sum hT0 hN K hK δ hδ
  have he_nonneg : 0 ≤ ∑ j : Fin N,
      |cellKernelMass T N j - uniformWidth T N * (tableWeight T N K j : ℝ)| :=
    Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hdiv := div_le_self he_nonneg hZ
  simp only [conditional_gaussian_cell_mass hT hN,
    sum_cellKernelMass T hN] at hb hdiv ⊢
  exact hb.trans (hdiv.trans herror)

/-- The categorical discrepancy of the actual fair-bit output, after paying
both actual table integration and its cumulative-floor discretization. -/
theorem conditional_gaussian_table_tv_bound
    (T δ : ℚ) (hT : 2 ≤ T) (N K b : ℕ) (hN : 0 < N)
    (hK : 6 * (T : ℝ) ^ 2 ≤ ((K + 1 : ℕ) : ℝ))
    (hδ : (1 / 2 : ℚ) ^ K ≤ δ) :
    (1 / 2 : ℝ) * ∑ j : Fin N,
      |(cond (gaussianReal 0 1) (Set.Ico (-(T : ℝ)) (T : ℝ))).real
          (uniformCell T N j) - (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.outputMass (tableCDF T N K hN) b j : ℝ)| ≤
      (T : ℝ) * uniformWidth T N + 2 * (T : ℝ) * (δ : ℝ) +
        (N : ℝ) / 2 ^ b := by
  have htriangle := halfL1_triangle
    (fun j : Fin N => (cond (gaussianReal 0 1) (Set.Ico (-(T : ℝ)) (T : ℝ))).real
      (uniformCell T N j))
    (fun j : Fin N => (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.inputMass (tableCDF T N K hN) j : ℝ))
    (fun j : Fin N => (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.outputMass (tableCDF T N K hN) b j : ℝ))
  exact htriangle.trans (add_le_add (conditional_table_halfL1_bound T δ hT N K hN hK hδ)
    (dyadic_halfL1_bound (tableCDF T N K hN) b))

/-- Include the outside label exactly once, returning to the full Gaussian. -/
theorem oneCoordinateMismatch_table_bound
    (T δ : ℚ) (hT : 2 ≤ T) (N K b : ℕ) (hN : 0 < N)
    (hK : 6 * (T : ℝ) ^ 2 ≤ ((K + 1 : ℕ) : ℝ))
    (hδ : (1 / 2 : ℚ) ^ K ≤ δ) :
    oneCoordinateMismatch (tableCDF T N K hN) b (uniformBin T N) ≤
      1 / (T : ℝ) ^ 2 + (T : ℝ) * uniformWidth T N +
        2 * (T : ℝ) * (δ : ℝ) + (N : ℝ) / 2 ^ b := by
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have hb := (oneCoordinateMismatch_le_inv_sq_add_conditional hT0 hN
    (tableCDF T N K hN) b).trans
      (add_le_add le_rfl (conditional_gaussian_table_tv_bound T δ hT N K b hN hK hδ))
  simpa only [add_assoc] using hb

/-- One common Gaussian and the complete actual fair-bit seed, now with a
proved numerical failure bound for the actual table and bin implementation. -/
theorem exists_actual_table_common_coupling
    (T δ : ℚ) (hT : 2 ≤ T) (n N K b : ℕ) (hN : 0 < N)
    (hK : 6 * (T : ℝ) ^ 2 ≤ ((K + 1 : ℕ) : ℝ))
    (hδ : (1 / 2 : ℚ) ^ K ≤ δ) :
    ∃ μ : Measure (SampleSpace n b), IsProbabilityMeasure μ ∧
      MeasurePreserving (gaussianMatrix (n := n) (b := b)) μ (threeRowLaw (Fin n)) ∧
      MeasurePreserving (fullSeed (n := n) (b := b)) μ (fairBitMeasure (3 * n * b)) ∧
      MeasurableSet (goodBins n (tableCDF T N K hN) b (uniformBin T N)) ∧
      μ.real (goodBins n (tableCDF T N K hN) b (uniformBin T N))ᶜ ≤
        (3 * n : ℝ) * (1 / (T : ℝ) ^ 2 + (T : ℝ) * uniformWidth T N +
          2 * (T : ℝ) * (δ : ℝ) + (N : ℝ) / 2 ^ b) := by
  obtain ⟨μ, hμ, hZ, hseed, hg, hbad⟩ := exists_common_gaussian_bit_coupling
    n (tableCDF T N K hN) b (uniformBin T N) (measurable_uniformBin T N)
  exact ⟨μ, hμ, hZ, hseed, hg, hbad.trans (mul_le_mul_of_nonneg_left
    (oneCoordinateMismatch_table_bound T δ hT N K b hN hK hδ) (by positivity))⟩

/-- The actual decoder label is replaced by its exact rational midpoint.
The default is unreachable, by `tableCDF_no_rejection`. -/
def sampleMidpoint (T : ℚ) (N K : ℕ) (hN : 0 < N)
    (b : ℕ) (bits : Qatlib.Foundations.PureStateMath.Reg b) : ℚ :=
  ((Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted (tableCDF T N K hN) b bits).1.map (midpoint T N)).getD 0

/-- On the constructed agreement event, the rational coordinate read from
the same complete seed is within half a cell of its Gaussian coordinate. -/
theorem goodBins_sampleMidpoint_error
    (T : ℚ) (hT : 0 < T) (n N K b : ℕ) (hN : 0 < N)
    (ω : SampleSpace n b)
    (hω : ω ∈ goodBins n (tableCDF T N K hN) b (uniformBin T N))
    (a : Fin 3) (k : Fin n) :
    |gaussianMatrix ω a k -
      (sampleMidpoint T N K hN b ((flattenBitsEquiv n b).symm (fullSeed ω) a k) : ℝ)| ≤
      uniformWidth T N / 2 := by
  have hagree := goodBins_fullSeed (tableCDF T N K hN) (uniformBin T N) ω hω a k
  let bits := (flattenBitsEquiv n b).symm (fullSeed ω) a k
  cases hj : (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted (tableCDF T N K hN) b bits).1 with
  | none => exact (tableCDF_no_rejection T N K hN b bits hj).elim
  | some j =>
    have hbin : uniformBin T N (gaussianMatrix ω a k) = some j := hagree.trans hj
    have he := abs_sub_midpoint_le hT hN j hbin
    dsimp [bits] at hj
    simpa only [sampleMidpoint, hj, Option.map_some, Option.getD_some] using he

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianTableDiscrepancy
