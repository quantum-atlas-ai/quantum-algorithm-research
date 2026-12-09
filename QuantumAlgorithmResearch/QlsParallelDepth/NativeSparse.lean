module

public import QuantumAlgorithmResearch.QlsParallelDepth.NativeFilter

/-!

Use the guarded integer-ticket block on the original point walk and
its actual upper-sector signal coordinates.
-/

@[expose] public section

open Matrix
open scoped Classical Matrix.Norms.L2Operator
open scoped QuantumAlgorithmResearch.QlsParallelDepth.RoutedFrames

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.NativeSparse

open SparseRefinement SparsePointWalk CarrierProjection

/-- Derive the compressed success block of the native guarded
ticket construction from the original point-input walk. -/
noncomputable def block {aw slots ticks vw : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw)
    (gap : ℚ) (p n u J bits : ℕ) : Matrix (BitVec aw) (BitVec aw) ℂ :=
  let L := embedding aw slots ticks
  let V := SpectralPadding.extend L (MaskedAccess.walk D b)
  let X : Matrix (Fin (2 ^ registerBits aw slots ticks)) (BitVec aw) ℂ :=
    L * MaskedFrame.signal aw slots ticks * upper
  Xᴴ * NativeFilter.block V gap p n u J bits * X

private theorem compress_le {F I : Type} [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]
    (X : Matrix F I ℂ) (A : Matrix F F ℂ) (hX : ‖X‖ ≤ 1) :
    ‖Xᴴ * A * X‖ ≤ ‖A‖ := by
  calc
    _ ≤ ‖Xᴴ * A‖ * ‖X‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖Xᴴ‖ * ‖A‖ * ‖X‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ ‖A‖ := by
      rw [Matrix.l2_opNorm_conjTranspose]
      have h := mul_le_of_le_one_left (norm_nonneg A) hX
      exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans
        (mul_le_of_le_one_right (norm_nonneg A) hX)

/-- The native interval-gate output is a contraction and carries the
size of its own arithmetic certificate all the way to the original
input register. -/
theorem block_bound {aw slots ticks vw : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw)
    (he : D.encode = id) (h0 : ∀ c, D.threshold 0 c = 0)
    (hcover : ∀ i j, decodedMatrix D i j ≠ 0 → D.matched i j = true)
    (hherm : (decodedMatrix D)ᴴ = decodedMatrix D)
    (gap : ℚ) (hg : 0 < gap) (p n u J bits : ℕ) (hu : 0 < u)
    (hbox : (gap : ℝ) / (2 * Real.pi) ≤ 1)
    (hterms : ∀ i : Fin (CoarseTicket.supportCount u J),
      NativeWeights.EnoughTerms gap n u J (NativeTicket.frequency u J i).natAbs) :
    let m := registerBits aw slots ticks
    let h := (gap : ℝ) / (2 * Real.pi)
    let C := block D b gap p n u J bits
    ‖C‖ ≤ 1 ∧ ‖C - idealBlock D b h u J‖ ≤
      CoarseTicket.supportCount u J * ((2 : ℝ) ^ bits)⁻¹ + (NativeFilter.loss gap p n u m J : ℝ) := by
  let L := embedding aw slots ticks
  let V := SpectralPadding.extend L (MaskedAccess.walk D b)
  let S := MaskedFrame.signal aw slots ticks
  let T : Matrix (BitVec aw ⊕ BitVec aw) (BitVec aw) ℂ := upper
  let X := L * S * T
  have hL : Lᴴ * L = 1 := SpectralPadding.inclusion_gram _
  have hS : Sᴴ * S = 1 := (MaskedFrame.walk_in_sector_order D b he h0 hcover hherm).1
  have hT : Tᴴ * T = 1 := by
    unfold T upper
    rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
    simp
  have hLS : (L * S)ᴴ * (L * S) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Sᴴ, ← Matrix.mul_assoc Lᴴ, hL, Matrix.one_mul, hS]
  have hX1 : Xᴴ * X = 1 := by
    dsimp only [X]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Tᴴ, ← Matrix.mul_assoc (L * S)ᴴ,
      hLS, Matrix.one_mul, hT]
  have hX : ‖X‖ ≤ 1 := by
    have hn := Matrix.l2_opNorm_conjTranspose_mul_self X
    rw [hX1, norm_one] at hn
    nlinarith [norm_nonneg X]
  have hV : V ∈ Matrix.unitaryGroup _ ℂ := SpectralPadding.extend_unitary L _ hL
    (MaskedAccess.walk_semantics D b he h0 hcover hherm).1
  obtain ⟨hU, herr⟩ := NativeFilter.block_bound V hV
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) gap hg p n u J bits hu hbox hterms
  let R := NativeFilter.block V gap p n u J bits
  let C := SegmentProgram.selectSuccess V ((gap : ℝ) / (2 * Real.pi)) u (registerBits aw slots ticks) J
  change ‖Xᴴ * R * X‖ ≤ 1 ∧ ‖Xᴴ * R * X - Xᴴ * C * X‖ ≤ _
  refine ⟨(compress_le X R hX).trans hU, ?_⟩
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (compress_le X (R - C) hX).trans herr

end QuantumAlgorithmResearch.QlsParallelDepth.NativeSparse
