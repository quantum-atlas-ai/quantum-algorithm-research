module

public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeCleanAncillaBridge

@[expose] public section
open Qatlib.Foundations.OperatorErrors.OperatorError

/-! Full square-matrix certificates imply composable clean-input certificates.
This is a matrix consumer, not a finite-alphabet compiler or a replacement for
the existing no-ancilla physical-provider contract. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The clean-input inclusion is a contraction, including empty data spaces. -/
theorem cleanAncillaInput_norm_le_one :
    ‖cleanAncillaInput (I := I)‖ ≤ 1 := by
  have hs : ‖cleanAncillaInput (I := I)‖ * ‖cleanAncillaInput (I := I)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, cleanAncillaInput_isometry]
    exact l2_norm_one_le
  have hn := norm_nonneg (cleanAncillaInput (I := I))
  nlinarith

/-- No sign assumption on the certified error is added. -/
theorem cleanAncilla_square_error (C : Matrix (I ⊕ I) (I ⊕ I) ℂ)
    (U : Matrix I I ℂ) (η : ℝ) (h : ‖C - cleanAncillaLift U‖ ≤ η) :
    ‖C * (cleanAncillaInput (I := I)) - (cleanAncillaInput (I := I)) * U‖ ≤ η := by
  calc
    _ = ‖(C - cleanAncillaLift U) * (cleanAncillaInput (I := I))‖ := by
      rw [Matrix.sub_mul, cleanAncillaLift_input]
    _ ≤ ‖C - cleanAncillaLift U‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) cleanAncillaInput_norm_le_one)
    _ ≤ η := h

/-- The same list of square certificates controls the actual program on the
shared clean-input sector without any intermediate exact-reset assumption. -/
theorem cleanAncilla_square_product_error_sum {α : Type*} (xs : List α)
    (C : α → Matrix (I ⊕ I) (I ⊕ I) ℂ) (U : α → Matrix I I ℂ)
    (η : α → ℝ)
    (hC : ∀ x ∈ xs, C x ∈ Matrix.unitaryGroup (I ⊕ I) ℂ)
    (hU : ∀ x ∈ xs, U x ∈ Matrix.unitaryGroup I ℂ)
    (herr : ∀ x ∈ xs, ‖C x - cleanAncillaLift (U x)‖ ≤ η x) :
    ‖(xs.map C).prod * (cleanAncillaInput (I := I)) -
      (cleanAncillaInput (I := I)) * (xs.map U).prod‖ ≤ (xs.map η).sum := by
  apply cleanAncilla_product_error_sum xs C U η hC hU
  intro x hx
  exact cleanAncilla_square_error (C x) (U x) (η x) (herr x hx)

/-- Two arbitrary target unitaries retain their order. In particular, this
does not assert that the special-unitary lift is multiplicative. -/
theorem cleanAncilla_square_two_factor_error
    (C D : Matrix (I ⊕ I) (I ⊕ I) ℂ) (U V : Matrix I I ℂ)
    (ηC ηD : ℝ)
    (hC : C ∈ Matrix.unitaryGroup (I ⊕ I) ℂ)
    (hD : D ∈ Matrix.unitaryGroup (I ⊕ I) ℂ)
    (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (hV : V ∈ Matrix.unitaryGroup I ℂ)
    (heC : ‖C - cleanAncillaLift U‖ ≤ ηC)
    (heD : ‖D - cleanAncillaLift V‖ ≤ ηD) :
    ‖C * D * (cleanAncillaInput (I := I)) -
      (cleanAncillaInput (I := I)) * (U * V)‖ ≤ ηC + ηD := by
  have h := cleanAncilla_square_product_error_sum [false, true]
    (fun b => if b then D else C) (fun b => if b then V else U)
    (fun b => if b then ηD else ηC)
    (by intro b _; cases b <;> assumption)
    (by intro b _; cases b <;> assumption)
    (by intro b _; cases b <;> assumption)
  simpa using! h

#print axioms cleanAncillaInput_norm_le_one
#print axioms cleanAncilla_square_error
#print axioms cleanAncilla_square_product_error_sum
#print axioms cleanAncilla_square_two_factor_error
end TrotterLongRangeResearch
