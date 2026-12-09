import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
/-!
# Phase-centered unitary residual logarithm

For an already phase-centered unitary V, an operator-norm gap below 2
produces a genuine Hermitian H with exp(iH)=V. The L2 operator norm bound
is dimension-free and derived from continuous functional calculus, not
assumed as a calibration certificate. Choosing a phase and paying for
the coarse estimate remain separate obligations.
-/

set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open Matrix
open scoped Matrix.Norms.L2Operator

private theorem log_phase_norm_le_two_distance (x y : ℝ)
    (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) (hy0 : 0 ≤ y)
    (hrel : 2 * (1 - Real.cos x) = y ^ 2) :
    x ≤ 2 * y := by
  have ht0 : 0 ≤ x / 2 := by linarith
  have htpi : x / 2 ≤ Real.pi / 2 := by linarith
  have hs0 : 0 ≤ Real.sin (x / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht0 (htpi.trans (by linarith [Real.pi_pos]))
  have hs2 : (2 * Real.sin (x / 2)) ^ 2 = y ^ 2 := by
    rw [mul_pow, Real.sin_sq_eq_half_sub, show 2 * (x / 2) = x by ring]
    nlinarith [hrel]
  have hs : 2 * Real.sin (x / 2) = y := by nlinarith
  have ht := Real.mul_le_sin ht0 htpi
  have ht' : x / Real.pi ≤ Real.sin (x / 2) := by
    calc
      x / Real.pi = 2 / Real.pi * (x / 2) := by ring
      _ ≤ _ := ht
  have hp : Real.pi * (x / Real.pi) = x := by field_simp [Real.pi_ne_zero]
  have hxle : x ≤ Real.pi * Real.sin (x / 2) := by
    nlinarith [mul_le_mul_of_nonneg_left ht' (le_of_lt Real.pi_pos)]
  have he := mul_le_mul_of_nonneg_right (le_of_lt Real.pi_lt_four) hy0
  nlinarith [he]

/-- Every unitary in the operator-norm ball of radius two around the identity
has a Hermitian logarithm with dimension-independent Lipschitz control. -/
theorem phase_centered_unitary_log (d : ℕ)
    (V : Matrix (Fin d) (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hclose : ‖V - 1‖ < 2) :
    ∃ H : Matrix (Fin d) (Fin d) ℂ,
      H.IsHermitian ∧ NormedSpace.exp (Complex.I • H) = V ∧
      ‖H‖ ≤ 2 * ‖V - 1‖ := by
  -- Matrix has a scoped C-star ring norm; only this proof needs its
  -- complex C-star algebra bundle, so no global instance is added.
  let : CStarAlgebra (Matrix (Fin d) (Fin d) ℂ) := {}
  let u : unitary (Matrix (Fin d) (Fin d) ℂ) := ⟨V, hV⟩
  let h := Unitary.argSelfAdjoint u
  have hu : ‖(u : Matrix (Fin d) (Fin d) ℂ) - 1‖ < 2 := hclose
  have hexp := expUnitary_argSelfAdjoint hu
  have heq := congrArg (fun x : unitary (Matrix (Fin d) (Fin d) ℂ) =>
    (x : Matrix (Fin d) (Fin d) ℂ)) hexp
  have hpi : ‖(h : Matrix (Fin d) (Fin d) ℂ)‖ ≤ Real.pi := by
    simpa only using! Unitary.norm_argSelfAdjoint_le_pi u
  have hcos : 2 * (1 - Real.cos ‖(h : Matrix (Fin d) (Fin d) ℂ)‖) =
      ‖V - 1‖ ^ 2 := by
    simpa only using! Unitary.two_mul_one_sub_cos_norm_argSelfAdjoint hu
  refine ⟨h, h.property, ?_, ?_⟩
  · simpa only [selfAdjoint.expUnitary_coe] using heq
  · exact log_phase_norm_le_two_distance ‖(h : Matrix (Fin d) (Fin d) ℂ)‖
      ‖V - 1‖ (norm_nonneg _) hpi (norm_nonneg _) hcos

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
