import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
import Mathlib.Tactic.Linarith
import Qatlib.Concepts.BlockEncoding.Basic
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.BlockEncoding

/-!
# A normalization barrier for unscaled orthogonal Ritz detail coordinates

If the detail frame is an isometry orthogonal to the coarse frame, subtracting
any coarse correction cannot make its operator norm smaller than one. This
rules out small-normalization encodings of *these unscaled coordinates*, not
of the Ritz inverse correction or of energy-rescaled coordinates.
All norms below are spectral L2 operator norms. No circuit-cost claim is made.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix
open scoped Matrix.Norms.L2Operator

variable {F C D H : Type*}
  [Fintype F] [DecidableEq F] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Fintype H] [DecidableEq H]

omit [DecidableEq F] [DecidableEq C] [Fintype D] in
/-- Coarse subtraction preserves the unit detail projection. -/
theorem detail_projection (P : Matrix F C ℂ) (W : Matrix F D ℂ)
    (X : Matrix C D ℂ) (hW : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry W) (horth : Wᴴ * P = 0) :
    Wᴴ * (W - P * X) = 1 := by
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, horth, Matrix.zero_mul, sub_zero]
  exact hW

omit [DecidableEq C] in
/-- A nonempty unscaled orthogonal detail frame has correction norm at least one. -/
theorem one_le_detail_norm [Nonempty D] (P : Matrix F C ℂ) (W : Matrix F D ℂ)
    (X : Matrix C D ℂ) (hW : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry W) (horth : Wᴴ * P = 0) :
    1 ≤ ‖W - P * X‖ := by
  have hproj := detail_projection P W X hW horth
  have hWnorm : ‖Wᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact isometry_norm_le hW
  calc
    1 = ‖(1 : Matrix D D ℂ)‖ := (l2_norm_one_eq).symm
    _ = ‖Wᴴ * (W - P * X)‖ := by rw [hproj]
    _ ≤ ‖Wᴴ‖ * ‖W - P * X‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * ‖W - P * X‖ := mul_le_mul_of_nonneg_right hWnorm (norm_nonneg _)
    _ = ‖W - P * X‖ := one_mul _

omit [DecidableEq C] in
/-- The actual approximate block-encoding contract forces normalization plus
absolute operator error to be at least one for an unscaled detail correction. -/
theorem detail_encoding_normalization [Nonempty D]
    (P : Matrix F C ℂ) (W : Matrix F D ℂ) (X : Matrix C D ℂ)
    (hW : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry W) (horth : Wᴴ * P = 0)
    (U : Matrix H H ℂ) (L : Matrix H F ℂ) (R : Matrix H D ℂ)
    (α ε : ℝ) (henc : BlockEncoding (W - P * X) U L R α ε) :
    1 ≤ α + ε := by
  have hc : ‖compress L U R‖ ≤ 1 :=
    l2_norm_compress_le_one henc.left_isometry henc.unitary henc.right_isometry
  have hn : ‖W - P * X‖ ≤ ε + α := by
    calc
      ‖W - P * X‖ = ‖((W - P * X) - α • compress L U R) +
          α • compress L U R‖ := by rw [sub_add_cancel]
      _ ≤ ‖(W - P * X) - α • compress L U R‖ + ‖α • compress L U R‖ :=
        norm_add_le _ _
      _ ≤ ε + α := by
        rw [norm_smul, Real.norm_of_nonneg henc.normalization_pos.le]
        exact add_le_add henc.error_le
          ((mul_le_mul_of_nonneg_left hc henc.normalization_pos.le).trans_eq (mul_one α))
  have hl := one_le_detail_norm P W X hW horth
  linarith

omit [DecidableEq C] in
/-- Finite-scale consumer: a promised O(h)-style normalization is impossible
once its explicit constant and error sum to less than one. -/
theorem no_small_detail_encoding [Nonempty D]
    (P : Matrix F C ℂ) (W : Matrix F D ℂ) (X : Matrix C D ℂ)
    (hW : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry W) (horth : Wᴴ * P = 0)
    (U : Matrix H H ℂ) (L : Matrix H F ℂ) (R : Matrix H D ℂ)
    (α ε K h : ℝ) (hα : α ≤ K * h) (hsmall : K * h + ε < 1) :
    ¬ BlockEncoding (W - P * X) U L R α ε := by
  intro henc
  have hl := detail_encoding_normalization P W X hW horth U L R α ε henc
  linarith

end QuantumAlgorithmResearch.RitzQuantumAccess
