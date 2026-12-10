module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticWeightedNorm
public import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP

/-! # Weighted physical normalization and error tradeoffs -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

/-- G141: only the normalized residual is assumed, for all finite ambient spaces. -/
theorem quadratic_weighted_approximation_floor (lam mu : ℂ)
    (H : Type) [Fintype H] [DecidableEq H] (a ε : ℝ) (ha : 0 < a)
    (W : Matrix H H ℂ) (L R : Matrix H (Fin 3) ℂ)
    (hL : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry L) (hW : W ∈ Matrix.unitaryGroup H ℂ) (hR : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry R)
    (herr : ‖(a : ℂ)⁻¹ •
      (lam • (quadraticWeightedTuple lam mu false * quadraticWeightedTuple lam mu true) +
       mu • (quadraticWeightedTuple lam mu true * quadraticWeightedTuple lam mu false)) -
      compress L W R‖ ≤ ε) : quadraticMixedBound lam mu ≤ a * (1 + ε) := by
  let P := lam • (quadraticWeightedTuple lam mu false * quadraticWeightedTuple lam mu true) +
    mu • (quadraticWeightedTuple lam mu true * quadraticWeightedTuple lam mu false)
  change ‖(a : ℂ)⁻¹ • P - compress L W R‖ ≤ ε at herr
  have hnorm : ‖P‖ = quadraticMixedBound lam mu := quadratic_weighted_norm lam mu
  have hc := l2_norm_compress_le_one hL hW hR
  have ht : ‖(a : ℂ)⁻¹ • P‖ ≤ ε + 1 := by
    calc
      _ = ‖((a : ℂ)⁻¹ • P - compress L W R) + compress L W R‖ := by rw [sub_add_cancel]
      _ ≤ ‖(a : ℂ)⁻¹ • P - compress L W R‖ + ‖compress L W R‖ := norm_add_le _ _
      _ ≤ ε + 1 := add_le_add herr hc
  rw [norm_smul, hnorm, norm_inv] at ht
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at ht
  have hd : quadraticMixedBound lam mu / a ≤ ε + 1 := by
    simpa only [div_eq_mul_inv, mul_comm] using ht
  nlinarith only [(div_le_iff₀ ha).mp hd]

/-- Exact encodings inherit the same sharp floor as the zero-error specialization. -/
theorem quadratic_weighted_normalization_floor (lam mu : ℂ)
    (H : Type) [Fintype H] [DecidableEq H] (a : ℝ) (ha : 0 < a)
    (W : Matrix H H ℂ) (L R : Matrix H (Fin 3) ℂ)
    (he : ProjectedUnitaryEncoding ((a : ℂ)⁻¹ •
      (lam • (quadraticWeightedTuple lam mu false * quadraticWeightedTuple lam mu true) +
       mu • (quadraticWeightedTuple lam mu true * quadraticWeightedTuple lam mu false))) W L R) :
    quadraticMixedBound lam mu ≤ a := by
  have h := quadratic_weighted_approximation_floor lam mu H a 0 ha W L R
    he.left_isometry he.unitary he.right_isometry (by rw [he.encoded, sub_self, norm_zero])
  simpa using h

end QuantumAlgorithmResearch.MultivarNorm
