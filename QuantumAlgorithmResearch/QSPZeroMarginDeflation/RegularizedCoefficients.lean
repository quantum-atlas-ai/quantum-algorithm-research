module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RegularizedModel
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentGram

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! # Same-execution DC regularization certificate

The existing executable producer performs one rational addition on the DC
coefficient returned by the autocorrelation/double-suffix run.  It leaves the
input coefficients unchanged.  The identities and primitive ledger hold for
signed rational data and signed regularization, including bandwidth zero;
positivity is deliberately not asserted here.  No spectral factor, FFT output,
finite-bit bound or exact unitary completion is supplied by this certificate.
-/

set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open scoped BigOperators

/-- The update acts on the vector returned by that very execution. -/
theorem regularized_convex_coefficients_run_value {n : ℕ}
    (p : Fin (n + 2) → ℚ) (η : ℚ) :
    (regularizedConvexCoefficientsRun p η).value =
      Function.update (convexCoefficientsVectorRun p).value 0
        ((convexCoefficientsVectorRun p).value 0 + η) := rfl

/-- Only DC changes; the updated vector is identified with the literal profile
coefficients without imposing acceptance or a sign on the floor. -/
theorem regularized_convex_coefficients_run_correct
    (n : ℕ) (p : Fin (n + 2) → ℚ) (η : ℚ) :
    (regularizedConvexCoefficientsRun p η).value =
      Function.update (convexProfileCoefficients p) 0
        (convexProfileCoefficients p 0 + η) := by
  rw [regularized_convex_coefficients_run_value,
    convex_coefficients_vector_run_correct]

/-- The new `ratBind` executes `ratAdd` once: no new multiplication and exactly
one additional rational addition.  All other counters come from the old run. -/
theorem regularized_convex_coefficients_run_cost
    (n : ℕ) (p : Fin (n + 2) → ℚ) (η : ℚ) :
    (regularizedConvexCoefficientsRun p η).multiplications =
        (n + 1) * (n + 2) / 2 ∧
      (regularizedConvexCoefficientsRun p η).additions =
        (n + 1) * (n + 2) / 2 + 2 * (n + 1) + 1 := by
  have hc := convex_coefficients_run_cost n p
  constructor
  · exact hc.1
  · exact congrArg (fun k : ℕ => k + 1) hc.2

private theorem laurent_dc_update (n : ℕ) (c : Fin (n + 1) → ℚ)
    (η : ℚ) (z : ℂ) :
    Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval
      (fun l => (Function.update c 0 (c 0 + η) l : ℝ)) z =
    Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval (fun l => (c l : ℝ)) z +
      ((η : ℝ) : ℂ) := by
  classical
  unfold Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval
  calc
    _ = ∑ l : Fin (n + 1),
        ((if l.val = 0 then ((c l : ℝ) : ℂ)
          else ((c l : ℝ) : ℂ) * (z ^ (l.val : ℤ) + z ^ (-(l.val : ℤ)))) +
        (if l = 0 then ((η : ℝ) : ℂ) else 0)) := by
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : l = 0
      · subst l
        simp only [Function.update_self, Fin.val_zero, if_true,
          Rat.cast_add, Complex.ofReal_add]
      · have hv : l.val ≠ 0 := by
          intro hv
          apply hl
          apply Fin.ext
          exact hv
        simp [hl, hv]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp

/-- Whole-circle semantics of the same actual updated coefficient vector. -/
theorem regularized_convex_coefficients_run_laurent_correct
    (n : ℕ) (p : Fin (n + 2) → ℚ) (η : ℚ)
    (z : ℂ) (hz : ‖z‖ = 1) :
    Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval
      (fun l => ((regularizedConvexCoefficientsRun p η).value l : ℝ)) z =
      ((convexProfile p z + (η : ℝ) : ℝ) : ℂ) := by
  rw [regularized_convex_coefficients_run_value, laurent_dc_update,
    convex_coefficients_run_laurent_correct n p z hz, Complex.ofReal_add]

/-- G14: the actual single-DC-add execution, its full signed-data semantics and
its inherited primitive ledger, with no positivity or factor hypothesis. -/
theorem regularized_convex_coefficients_run_certificate
    (n : ℕ) (p : Fin (n + 2) → ℚ) (η : ℚ) :
    (regularizedConvexCoefficientsRun p η).value =
      Function.update (convexProfileCoefficients p) 0
        (convexProfileCoefficients p 0 + η) ∧
    (regularizedConvexCoefficientsRun p η).multiplications =
      (n + 1) * (n + 2) / 2 ∧
    (regularizedConvexCoefficientsRun p η).additions =
      (n + 1) * (n + 2) / 2 + 2 * (n + 1) + 1 ∧
    (∀ z : ℂ, ‖z‖ = 1 → Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval
      (fun l => ((regularizedConvexCoefficientsRun p η).value l : ℝ)) z =
      ((convexProfile p z + (η : ℝ) : ℝ) : ℂ)) :=
  ⟨regularized_convex_coefficients_run_correct n p η,
    (regularized_convex_coefficients_run_cost n p η).1,
    (regularized_convex_coefficients_run_cost n p η).2,
    regularized_convex_coefficients_run_laurent_correct n p η⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
