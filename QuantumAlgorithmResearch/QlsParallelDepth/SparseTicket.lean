module

public import QuantumAlgorithmResearch.QlsParallelDepth.SparseRefinement
public import QuantumAlgorithmResearch.QlsParallelDepth.TicketClock

/-!

The dyadic ticket block acts on the padded sparse walk. Its bound is
transported through the same inverse-solution signal embedding.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator Classical
open scoped QuantumAlgorithmResearch.QlsParallelDepth.RoutedFrames

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.SparseTicket

open SparseRefinement SparsePointWalk CarrierProjection

/-- The realized ticket weights replace the real-valued LCU weights on the
same original point walk and the same upper-sector signal. -/
noncomputable def successBlock {aw slots ticks vw : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw)
    (h : ℝ) (u J ticketBits : ℕ) : Matrix (BitVec aw) (BitVec aw) ℂ :=
  let L := embedding aw slots ticks
  let V := SpectralPadding.extend L (MaskedAccess.walk D b)
  let T : Matrix (BitVec aw ⊕ BitVec aw) (BitVec aw) ℂ := upper
  let X := L * MaskedFrame.signal aw slots ticks * T
  Xᴴ * TicketClock.scheduledBlock V h u J ticketBits * X

private theorem compress_le {F I : Type*} [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]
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

/-- The ticket approximation changes the actual sparse success block by at
most one ticket per retained branch, and preserves its contraction bound. -/
theorem success_block_bound {aw slots ticks vw : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw)
    (he : D.encode = id) (h0 : ∀ c, D.threshold 0 c = 0)
    (hcover : ∀ i j, decodedMatrix D i j ≠ 0 → D.matched i j = true)
    (hherm : (decodedMatrix D)ᴴ = decodedMatrix D)
    (h : ℝ) (u J ticketBits : ℕ) (hh : 0 < h) (hh1 : h ≤ 1) (hu : 0 < u) :
    let s := Finset.Icc (-((u * J : ℕ) : ℤ)) ((u * J : ℕ) : ℤ)
    let C := successBlock D b h u J ticketBits
    ‖C‖ ≤ 1 ∧ ‖C - idealBlock D b h u J‖ ≤ Fintype.card (↥s) * ((2 : ℝ) ^ ticketBits)⁻¹ := by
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
  have hX : ‖X‖ ≤ 1 := by
    have hx : Xᴴ * X = 1 := by
      dsimp only [X]
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Tᴴ, ← Matrix.mul_assoc (L * S)ᴴ,
        hLS, Matrix.one_mul, hT]
    have hn := Matrix.l2_opNorm_conjTranspose_mul_self X
    rw [hx, norm_one] at hn
    nlinarith [norm_nonneg X]
  have hV : V ∈ Matrix.unitaryGroup _ ℂ := SpectralPadding.extend_unitary L _ hL
    (MaskedAccess.walk_semantics D b he h0 hcover hherm).1
  have hm : 0 < registerBits aw slots ticks := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  obtain ⟨hU, herr⟩ := TicketClock.scheduled_rounded V h u J ticketBits hh hh1 hu hm hV
  let R := TicketClock.scheduledBlock V h u J ticketBits
  let C := SegmentProgram.selectSuccess V h u (registerBits aw slots ticks) J
  change ‖Xᴴ * R * X‖ ≤ 1 ∧ ‖Xᴴ * R * X - Xᴴ * C * X‖ ≤ _
  refine ⟨(compress_le X R hX).trans hU, ?_⟩
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (compress_le X (R - C) hX).trans herr

end QuantumAlgorithmResearch.QlsParallelDepth.SparseTicket
