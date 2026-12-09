module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.CountedCorrectness
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.CountedCost
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ConvexCoefficients
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentGram

/-! # Same-execution profile output, exact arithmetic ledger and circle semantics

The real/complex circle semantics consume the coefficients produced by the
actual rational program. No spectral factor is read by that program. The
ledger counts rational add/multiply primitives only; vector indexing has no
additional rational arithmetic but is not claimed to have free bit/space cost.
-/

@[expose] public section

set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- G10: semantic correctness and exact cost for one execution, not two outputs. -/
theorem convex_coefficients_run_certificate (n : ℕ) (p : Fin (n + 2) → ℚ) :
    (convexCoefficientsRun p).value = List.ofFn (convexProfileCoefficients p) ∧
    (convexCoefficientsRun p).multiplications = (n + 1) * (n + 2) / 2 ∧
    (convexCoefficientsRun p).additions = (n + 1) * (n + 2) / 2 + 2 * (n + 1) :=
  ⟨convex_coefficients_run_correct n p, convex_coefficients_run_cost n p⟩

/-- Expose the actual returned list in the finite Laurent interface. -/
def convexCoefficientsVectorRun {n : ℕ} (p : Fin (n + 2) → ℚ) :
    RatRun (Fin (n + 1) → ℚ) :=
  ratBind (convexCoefficientsRun p) fun cs =>
    ratReturn (fun l => (cs[l.val]?).getD 0)

theorem convex_coefficients_vector_run_correct (n : ℕ) (p : Fin (n + 2) → ℚ) :
    (convexCoefficientsVectorRun p).value = convexProfileCoefficients p := by
  funext l
  simp only [convexCoefficientsVectorRun, ratBind, ratReturn]
  rw [convex_coefficients_run_correct]
  simp only [List.getElem?_ofFn, dif_pos l.isLt, Option.getD_some]

/-- The Laurent evaluator uses the coefficients returned by the real program,
for arbitrary signed rational input; no acceptance assumption is hidden. -/
theorem convex_coefficients_run_laurent_correct
    (n : ℕ) (p : Fin (n + 2) → ℚ) (z : ℂ) (hz : ‖z‖ = 1) :
    Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval
      (fun l => ((convexCoefficientsVectorRun p).value l : ℝ)) z =
      ((convexProfile p z : ℝ) : ℂ) := by
  rw [convex_coefficients_vector_run_correct]
  exact convex_profile_coefficients_correct n p z hz

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
