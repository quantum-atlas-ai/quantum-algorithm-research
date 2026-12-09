import QuantumAlgorithmResearch.CouplingCPCharacterization.OriginalTraceDistance
import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelRetrySchedule
set_option backward.isDefEq.respectTransparency false
/-! # Ideal convergence at the actual emitted iteration count

This is the same integer count as fixed_angle_compiler.py, with its real
labelBits n. It is not yet the semantics of that physical repeated program.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
open scoped BigOperators Classical ComplexOrder
open General

def compilerMixingSteps (n K : ℕ) : ℕ :=
  128 * n * (4 * n + 2 * labelBits n + 2 * K + 2)

theorem compilerMixingSteps_pos (n K : ℕ) (hn : 0 < n) : 0 < compilerMixingSteps n K := by
  unfold compilerMixingSteps
  positivity

private theorem ideal_precision_scalar (n q K : ℕ) (hn : 0 < n) (hq : n ≤ 2 ^ q) :
    (n : ℝ) ^ 2 * 16 ^ n *
        Real.exp (-((128 * n * (4 * n + 2 * q + 2 * K + 2) : ℕ) : ℝ) / (128 * (n : ℝ))) ≤
      ((1 / 2 : ℝ) ^ K / 2) ^ 2 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  have hexp : -((128 * n * (4 * n + 2 * q + 2 * K + 2) : ℕ) : ℝ) / (128 * (n : ℝ)) =
      -((4 * n + 2 * q + 2 * K + 2 : ℕ) : ℝ) := by
    push_cast
    field_simp
  have he : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hp := pow_le_pow_left₀ (Real.exp_pos (-1)).le he (4 * n + 2 * q + 2 * K + 2)
  have hep : Real.exp (-1) ^ (4 * n + 2 * q + 2 * K + 2) =
      Real.exp (-((4 * n + 2 * q + 2 * K + 2 : ℕ) : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hep] at hp
  have hnr : (n : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast hq
  have hn2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hnr 2
  have hfactor : ((2 : ℝ) ^ q) ^ 2 * 16 ^ n = (2 : ℝ) ^ (4 * n + 2 * q) := by
    rw [← pow_mul, Nat.mul_comm q 2, pow_add, pow_mul 2 4 n]
    norm_num
    ring
  rw [hexp]
  calc
    _ ≤ (n : ℝ) ^ 2 * 16 ^ n * (1 / 2 : ℝ) ^ (4 * n + 2 * q + 2 * K + 2) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ ((2 : ℝ) ^ q) ^ 2 * 16 ^ n * (1 / 2 : ℝ) ^ (4 * n + 2 * q + 2 * K + 2) := by
      gcongr
    _ = _ := by
      rw [hfactor, show 4 * n + 2 * q + 2 * K + 2 = (4 * n + 2 * q) + (2 * K + 2) by omega, pow_add]
      have hc : (2 : ℝ) ^ (4 * n + 2 * q) * (1 / 2 : ℝ) ^ (4 * n + 2 * q) = 1 := by
        rw [← mul_pow]
        norm_num
      calc
        _ = ((2 : ℝ) ^ (4 * n + 2 * q) * (1 / 2 : ℝ) ^ (4 * n + 2 * q)) *
            (1 / 2 : ℝ) ^ (2 * K + 2) := by ring
        _ = (1 / 2 : ℝ) ^ (2 * K + 2) := by rw [hc, one_mul]
        _ = _ := by rw [pow_add, mul_comm 2 K, pow_mul]; ring

/-- Arbitrary legal initial density, actual emitted count, and the requested
ideal half-error budget. No D_pi loader, mixing input or π_min certificate. -/
theorem original_density_mixing_precision {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ u, G.degree u ≤ 6) (hn : 0 < n) (K : ℕ)
    (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ)
    (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    Matrix.traceNorm (originalLiftIterate G hn (compilerMixingSteps n K) A -
      sourceTarget (augmentedGraphStationaryLaw G hn)) / 2 ≤ (1 / 2 : ℝ) ^ K / 2 := by
  have hm := compilerMixingSteps_pos n K hn
  have h := original_density_trace_distance_exp G hdeg hn (compilerMixingSteps n K - 1) A hA htr
  rw [Nat.sub_add_cancel hm] at h
  apply h.trans
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, ideal_precision_scalar n (labelBits n) K hn (labelBits_bounds n hn).1⟩

/-- The ideal convergence guarantee consumes the SAME complete, duplicate-free
adjacency rows as the actual emitter, rather than a separate degree oracle. -/
theorem original_density_mixing_precision_from_rows {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (hmax : degree ≤ 6) (K : ℕ)
    (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ)
    (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    Matrix.traceNorm (originalLiftIterate G hn (compilerMixingSteps n K) A -
      sourceTarget (augmentedGraphStationaryLaw G hn)) / 2 ≤ (1 / 2 : ℝ) ^ K / 2 := by
  apply original_density_mixing_precision G _ hn K A hA htr
  intro site
  exact (graph_degree_bound_of_rows G degree rows hrows hmem hdegree site).trans hmax

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
