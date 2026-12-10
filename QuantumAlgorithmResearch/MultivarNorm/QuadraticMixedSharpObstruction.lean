module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticMixedSharpNorm
public import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP

/-! # Exact and approximate normalization floors for the sharp physical tuples -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

/-- Normalized operator error epsilon permits at most the factor 1+epsilon in the scale floor.
Only the approximate residual is assumed; no exact encoding of the target is required. -/
theorem quadratic_mixed_sharp_approximation_floor (neg : Bool)
    (H : Type) [Fintype H] [DecidableEq H] (a ε : ℝ) (ha : 0 < a)
    (W : Matrix H H ℂ) (L R : Matrix H (Fin 3) ℂ)
    (hL : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry L) (hW : W ∈ Matrix.unitaryGroup H ℂ) (hR : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry R)
    (herr : ‖(a : ℂ)⁻¹ •
      (quadraticMixedSharpTuple neg false * quadraticMixedSharpTuple neg true +
        (if neg then (-1 : ℂ) else 1) •
          (quadraticMixedSharpTuple neg true * quadraticMixedSharpTuple neg false)) -
      compress L W R‖ ≤ ε) :
    Real.sqrt 7 / 4 ≤ a * (1 + ε) := by
  let P := quadraticMixedSharpTuple neg false * quadraticMixedSharpTuple neg true +
    (if neg then (-1 : ℂ) else 1) •
      (quadraticMixedSharpTuple neg true * quadraticMixedSharpTuple neg false)
  change ‖(a : ℂ)⁻¹ • P - compress L W R‖ ≤ ε at herr
  have hnorm : ‖P‖ = Real.sqrt 7 / 4 := quadratic_mixed_sharp_norm neg
  have hc := l2_norm_compress_le_one hL hW hR
  have ht : ‖(a : ℂ)⁻¹ • P‖ ≤ ε + 1 := by
    calc
      _ = ‖((a : ℂ)⁻¹ • P - compress L W R) + compress L W R‖ := by
        rw [sub_add_cancel]
      _ ≤ ‖(a : ℂ)⁻¹ • P - compress L W R‖ + ‖compress L W R‖ := norm_add_le _ _
      _ ≤ ε + 1 := add_le_add herr hc
  rw [norm_smul, hnorm, norm_inv] at ht
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at ht
  have hd : (Real.sqrt 7 / 4) / a ≤ ε + 1 := by
    simpa only [div_eq_mul_inv, mul_comm] using ht
  nlinarith only [(div_le_iff₀ ha).mp hd]

/-- Any exact unitary compression, in any finite ambient space, pays the sharp scale. -/
theorem quadratic_mixed_sharp_normalization_floor (neg : Bool)
    (H : Type) [Fintype H] [DecidableEq H] (a : ℝ) (ha : 0 < a)
    (W : Matrix H H ℂ) (L R : Matrix H (Fin 3) ℂ)
    (he : ProjectedUnitaryEncoding ((a : ℂ)⁻¹ •
      (quadraticMixedSharpTuple neg false * quadraticMixedSharpTuple neg true +
        (if neg then (-1 : ℂ) else 1) •
          (quadraticMixedSharpTuple neg true * quadraticMixedSharpTuple neg false))) W L R) :
    Real.sqrt 7 / 4 ≤ a := by
  have h := quadratic_mixed_sharp_approximation_floor neg H a 0 ha W L R
    he.left_isometry he.unitary he.right_isometry (by rw [he.encoded, sub_self, norm_zero])
  simpa using h

end QuantumAlgorithmResearch.MultivarNorm
