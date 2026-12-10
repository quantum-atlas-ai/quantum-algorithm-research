import QuantumAlgorithmResearch.CouplingCPCharacterization.OriginalDensityDomination
import QuantumAlgorithmResearch.CouplingCPCharacterization.OriginalDiagonalLeakage
import QuantumInfo.Channels.Dual
set_option backward.isDefEq.respectTransparency false
/-! # Arbitrary legal-density target leakage for the same original lift

The minimum mass, positive order and normalization are derived from the actual
source; there is no D_pi-preparation or input-domination certificate.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
open scoped BigOperators Classical ComplexOrder
open General

private theorem complement_trace {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) :
    Matrix.trace ((1 - sourceTarget (augmentedGraphStationaryLaw G hn)) * A) =
      Matrix.trace A - Matrix.trace (sourceTarget (augmentedGraphStationaryLaw G hn) * A) := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]

theorem original_density_leakage_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (m : ℕ) (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ)
    (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    0 ≤ 1 - (Matrix.trace (sourceTarget (augmentedGraphStationaryLaw G hn) *
      originalLiftIterate G hn m A)).re := by
  have h := (originalTarget_complement_posSemidef G hn).trace_mul_nonneg
    (originalLiftIterate_posSemidef G hn m A hA)
  rw [complement_trace, originalLiftIterate_trace, htr] at h
  simpa only [Complex.sub_re, Complex.one_re] using (Complex.nonneg_iff.mp h).1

/-- Domination is propagated by the actual ideal powers, then tested against
the actual positive complement I-Q. No arbitrary-reference claim is made. -/
theorem original_density_leakage_le_diagonal {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (m : ℕ) (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ)
    (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    1 - (Matrix.trace (sourceTarget (augmentedGraphStationaryLaw G hn) * originalLiftIterate G hn m A)).re ≤
      ((n : ℝ) * 16 ^ n) *
        (1 - (Matrix.trace (sourceTarget (augmentedGraphStationaryLaw G hn) *
          originalLiftIterate G hn m (originalGibbsDiagonal G))).re) := by
  have h := (originalTarget_complement_posSemidef G hn).trace_mul_nonneg
    (original_density_power_domination G hn m A hA htr)
  have hc : (n : ℂ) * 16 ^ n = (((n : ℝ) * 16 ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, hc,
    complement_trace, complement_trace, originalLiftIterate_trace, originalLiftIterate_trace,
    originalGibbsDiagonal_trace G hn, htr] at h
  have hr := (Complex.nonneg_iff.mp h).1
  simp only [smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re] at hr
  linarith

/-- Uniform target leakage for EVERY legal initial density, using the real
two-colour minimum mass and the SAME source's coalescence bound. -/
theorem original_density_leakage_exp {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ u, G.degree u ≤ 6) (hn : 0 < n) (m : ℕ)
    (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ)
    (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    0 ≤ 1 - (Matrix.trace (sourceTarget (augmentedGraphStationaryLaw G hn) *
        originalLiftIterate G hn (m + 1) A)).re ∧
      1 - (Matrix.trace (sourceTarget (augmentedGraphStationaryLaw G hn) *
        originalLiftIterate G hn (m + 1) A)).re ≤
      (n : ℝ) ^ 2 * 16 ^ n * Real.exp (-((m + 1 : ℕ) : ℝ) / (128 * (n : ℝ))) := by
  refine ⟨original_density_leakage_nonneg G hn _ A hA htr, ?_⟩
  have hd := original_density_leakage_le_diagonal G hn (m + 1) A hA htr
  have hb := mul_le_mul_of_nonneg_left (originalDiagonal_leakage_exp G hdeg hn m).2
    (by positivity : (0 : ℝ) ≤ (n : ℝ) * 16 ^ n)
  exact hd.trans (hb.trans_eq (by ring))

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
