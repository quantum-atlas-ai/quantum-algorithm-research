module

public import QuantumAlgorithmResearch.QlsParallelDepth.FilterLcu
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option warningAsError true

/-!
oq_verifies: qls-high-precision-parallel-depth

Strict consumer for the general Fourier-filter LCU bounds of the parallel QLS depth line.
-/

@[expose] public section

open scoped BigOperators
open QuantumAlgorithmResearch.QlsParallelDepth.FilterLcu

namespace QuantumAlgorithmResearchTests.QlsParallelDepthFilterLcu

/-- A nonnegative filter bounded by one at the origin has LCU weight at most one. -/
theorem filterWeightConsumer (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (h : filterValue w 5 0 ≤ 1) :
    ∑ k ∈ Finset.range 6, mult k * |w k| ≤ 1 :=
  lcuWeight_le_one w 5 hw h

/-- The stopband tail at block length three is uniformly bounded by `4^{-⌊(ν - 10)/3⌋}`. -/
theorem stopbandConsumer (g : ℕ → ℝ) (hmono : Antitone g)
    (hstep : ∀ ν, g (ν + 3) ≤ (1 / 4 : ℝ) * g ν) (ν : ℕ) (hν : 10 ≤ ν) (he : g 10 ≤ 1) :
    g ν ≤ (1 / 4 : ℝ) ^ ((ν - 10) / 3) :=
  stopband_uniform_tail g 3 hmono hstep 10 ν hν he

/-- The Bell bridge on `m` qubits costs `2^{-m}`, restored by the `2^{m(s-1)}` preweight. -/
theorem bellConsumer (m s : ℕ) :
    (((2 : ℝ) ^ m)⁻¹) ^ (s - 1) * (2 : ℝ) ^ (m * (s - 1)) = 1 :=
  preweight_restores_amplitude m s

/-- Premultiplied segment weights dominated by the trigonometric coefficients sum to at most one. -/
theorem lcuConsumer (m s : ℕ) (γ : ℕ → ℝ) (β : Fin s → ℕ → ℝ)
    (hdom : ∀ k ∈ Finset.range 7, (2 : ℝ) ^ (m * (s - 1)) * ∑ seg, |β seg k| ≤ γ k)
    (hnorm : ∑ k ∈ Finset.range 7, γ k ≤ 1) :
    ∑ seg, ∑ k ∈ Finset.range 7, (2 : ℝ) ^ (m * (s - 1)) * |β seg k| ≤ 1 :=
  lcuWeight_premultiplied_le_one m γ β hdom hnorm

/-- Repeated active-weight-normalized postselection succeeds with probability at least `1/2` in twelve attempts. -/
theorem successConsumer {weight c : ℝ} (hweight0 : 0 < weight) (hweight : weight ≤ 1) (hc0 : 0 ≤ c) (hcweight : c ≤ weight)
    (hc : 1 / 10 ≤ c ^ 2) : (1 : ℝ) / 2 ≤ 1 - (1 - c ^ 2 / weight ^ 2) ^ 12 :=
  general_A_unified_success hweight0 hweight hc0 hcweight hc

/-- Sixteen segments of error `ε/(128 * 16)` give operator error at most `ε/128`, and the
unified postselection still meets the budget `ε`. -/
theorem errorConsumer {ε : ℝ} (e : ℕ → ℝ)
    (he : ∀ i ∈ Finset.range 16, e i ≤ ε / (128 * (16 : ℝ))) :
    ∑ i ∈ Finset.range 16, e i ≤ ε / 128 ∧ 128 * (∑ i ∈ Finset.range 16, e i) ≤ ε :=
  ⟨segmented_operator_error_le 16 (by norm_num) e he,
    final_operator_error_le (segmented_operator_error_le 16 (by norm_num) e he)⟩

/-- With virtual-branch padding, the mass and overlap assumptions give the advertised trial
and repeated success probabilities at the specified perturbation budget. -/
theorem paddedSuccessConsumer (mass overlap p ε : ℝ) (hε : ε ≤ 1)
    (hmass : 1 / 2 ≤ mass) (hoverlap : 1 / 2 ≤ overlap)
    (hp : mass ^ 2 * overlap - 2 * (ε / 128) ≤ p) (hp1 : p ≤ 1) :
    (1 / 10 : ℝ) ≤ p ∧ (2 / 3 : ℝ) ≤ 1 - (1 - p) ^ 12 :=
  padded_filter_success hmass hoverlap (by linarith) hp hp1

/-- The concrete Fourier cutoff and bridge schedule give a normalized padded PREP,
whose active terms recover the original trigonometric polynomial. -/
theorem normalizationConsumer (u m J : ℕ) (hu : 0 < u) (a base : ℕ → ℝ) (θ : ℝ)
    (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ base k)
    (ha : ∀ k, a k ≤ base k * (1 / 4 : ℝ) ^ min J (k / u))
    (hb : filterValue base (u * J) 0 ≤ 1) :
    let w := fun k => mult k * (a k * (2 : ℝ) ^ (m * ((k - 1) / (u * m))))
    let total := ∑ k ∈ Finset.range (u * J + 1), w k
    (∀ k, 0 ≤ w k) ∧ 0 ≤ 1 - total ∧ total + (1 - total) = 1 ∧
      (∑ k ∈ Finset.range (u * J + 1),
        w k * ((2 : ℝ) ^ (m * ((k - 1) / (u * m))))⁻¹ * Real.cos ((k : ℝ) * θ)) =
        filterValue a (u * J) θ := by
  obtain ⟨hweights, hvirtual, htotal⟩ := normalized_filter_weights u m J hu a base ha0 hb0 ha hb
  exact ⟨hweights, hvirtual, htotal, compensated_filter_eq u m J a θ⟩

/-- The explicit triangular-window coefficients have admissible PREP weight and
a uniform omitted-tail bound at every angle under the base-mass bounds. -/
theorem windowedConsumer (u m J : ℕ) (hu : 0 < u) (base : ℕ → ℝ)
    (hb0 : ∀ k, 0 ≤ base k) (hb : filterValue base (u * J) 0 ≤ 1)
    (tail : Finset ℕ) (htail : ∀ k ∈ tail, u * J ≤ k)
    (htailMass : ∑ k ∈ tail, mult k * base k ≤ 1) (θ : ℝ) :
    (∑ k ∈ Finset.range (u * J + 1),
        mult k * (windowedCoeff u J base k * (2 : ℝ) ^ (m * ((k - 1) / (u * m))))) ≤ 1 ∧
      |∑ k ∈ tail, mult k * windowedCoeff u J base k * Real.cos ((k : ℝ) * θ)| ≤
        (1 / 4 : ℝ) ^ J := by
  refine ⟨?_, windowed_tail_le u J hu base hb0 tail htail htailMass θ⟩
  exact sub_nonneg.mp (normalized_filter_weights u m J hu (windowedCoeff u J base) base
    (fun k => (windowedCoeff_bounds u J k hu base (hb0 k)).1) hb0
    (fun k => (windowedCoeff_bounds u J k hu base (hb0 k)).2) hb).2.1

#print axioms windowedCoeff
#print axioms windowedCoeff_bounds
#print axioms windowed_tail_le
#print axioms windowedConsumer
#print axioms normalizationConsumer
#print axioms mult
#print axioms filterValue
#print axioms bellExponent
#print axioms bellExponent_le_blocks
#print axioms damped_weight_le_base
#print axioms normalized_filter_weights
#print axioms compensated_filter_eq
#print axioms padded_filter_success
#print axioms paddedSuccessConsumer
#print axioms lcuWeight_eq_filter_zero
#print axioms lcuWeight_le_one
#print axioms stopband_decay
#print axioms stopband_tail_le
#print axioms stopband_uniform_tail
#print axioms bell_amplitude_shrink
#print axioms bell_factor_fin_two_pow
#print axioms preweight_restores_amplitude
#print axioms lcuWeight_premultiplied_le_one
#print axioms unified_success_at_least_half
#print axioms postselection_keeps_overlap
#print axioms single_trial_success_at_least_tenth
#print axioms general_A_unified_success
#print axioms segmented_operator_error_le
#print axioms final_operator_error_le
#print axioms filterWeightConsumer
#print axioms stopbandConsumer
#print axioms bellConsumer
#print axioms lcuConsumer
#print axioms successConsumer
#print axioms errorConsumer

end QuantumAlgorithmResearchTests.QlsParallelDepthFilterLcu
