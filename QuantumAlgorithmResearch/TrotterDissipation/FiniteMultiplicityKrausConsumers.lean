module

public import QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicityKraus
public import Mathlib.Tactic.Ring

@[expose] public section

open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# Physical and trace consumers of the fixed Kraus instrument

The CP/TNI and total-TP guarantees below come from the constructed instrument,
not from certificates supplied by a caller. The trace identities retain the
full complex trace on arbitrary matrices. They do not silently normalize a
zero-mass success branch or assert the yet separate target-error theorem.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity
open Matrix
open scoped BigOperators

/-- The success effect gives a complex trace formula for every raw input matrix. -/
theorem lift_success_trace (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (he : 0 ≤ e) (hc : c ^ 2 ≤ C - (m : ℝ) * e)
    (X : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    Matrix.trace (liftSuccessMap l m κ p C e c X) =
      ((p * C / κ ^ 2 : ℝ) : ℂ) * Matrix.trace (Matrix.toBlocks₁₁ X) +
        (p : ℂ) * Matrix.trace (Matrix.toBlocks₂₂ X) := by
  rw [lift_success_output l m κ p C e c hκ hp he hc]
  have hblocks (A : Matrix (Fin l) (Fin l) ℂ) (B : Matrix (Fin l) (Fin m) ℂ)
      (D : Matrix (Fin m) (Fin l) ℂ) (E : Matrix (Fin m) (Fin m) ℂ) :
      Matrix.trace (Matrix.fromBlocks A B D E) = Matrix.trace A + Matrix.trace E := by
    simp [Matrix.trace, Fintype.sum_sum_type]
  have hI : Matrix.trace (1 : Matrix (Fin m) (Fin m) ℂ) = (m : ℂ) := by
    simp [Matrix.trace]
  unfold liftExpectedOutput
  rw [hblocks]
  simp only [Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, hI]
  push_cast
  ring

/-- The fixed index relabeling preserves the complete complex trace. -/
theorem liftSplitToFin_trace (l m : ℕ)
    (X : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    Matrix.trace (liftSplitToFin l m X) = Matrix.trace X := by
  change (∑ i : Fin (l + m),
    X ((finSumFinEquiv : Fin l ⊕ Fin m ≃ Fin (l + m)).symm i)
      ((finSumFinEquiv : Fin l ⊕ Fin m ≃ Fin (l + m)).symm i)) =
    ∑ i : Fin l ⊕ Fin m, X i i
  exact (finSumFinEquiv : Fin l ⊕ Fin m ≃ Fin (l + m)).symm.sum_comp (fun i => X i i)

/-- Both flags are physical branches; only their total is asserted to be trace preserving. -/
theorem lift_instrument_physical (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2) :
    let I := liftInstrument l m κ p C e c hκ hp hp1 he hc htni
    Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive (I.branch true) ∧
      Qatlib.Concepts.AdaptiveCP.BranchTrace.TraceNonIncreasing (I.branch true) ∧
      Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive (I.branch false) ∧
      Qatlib.Concepts.AdaptiveCP.BranchTrace.TraceNonIncreasing (I.branch false) ∧
      ∀ X, Matrix.trace (I.branch false X + I.branch true X) = Matrix.trace X := by
  let I := liftInstrument l m κ p C e c hκ hp hp1 he hc htni
  refine ⟨I.cp true, I.tni true, I.cp false, I.tni false, ?_⟩
  intro X
  simpa only [Fintype.sum_bool, add_comm] using I.total X

/-- The aggregate physical success flag has the same exact complex trace formula. -/
theorem liftInstrument_success_trace (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2)
    (X : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    Matrix.trace ((liftInstrument l m κ p C e c hκ hp hp1 he hc htni).branch true
      (liftSplitToFin l m X)) =
      ((p * C / κ ^ 2 : ℝ) : ℂ) * Matrix.trace (Matrix.toBlocks₁₁ X) +
        (p : ℂ) * Matrix.trace (Matrix.toBlocks₂₂ X) := by
  rw [liftInstrument_success, liftSplitToFin_trace]
  exact lift_success_trace l m κ p C e c hκ hp he hc X

end QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity
