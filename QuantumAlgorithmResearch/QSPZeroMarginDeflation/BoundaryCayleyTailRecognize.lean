module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyTailModel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.SplitIfs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Actual strict-tail guard exposure and generic source-derived positivity.
No nonconstant-tail condition is added: beta=0 remains a valid case. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Positivity follows from the source guard, not from an unknown tail oracle. -/
theorem boundary_cayley_tail_valid_pos (a : BoundaryCayleyTailPacket)
    (h : boundaryCayleyTailValid a) :
    0 < a.denominator ∧ 0 < a.quadratic ∧ 0 < a.constant ∧
      0 < boundaryCayleyTailSum a ∧ 0 < boundaryCayleyTailDelta a := by
  obtain ⟨hD, hK, hdelta⟩ := h
  have hC : 0 < a.constant := by
    by_contra! hn
    have hm : 4*a.quadratic*a.constant ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
    dsimp [boundaryCayleyTailDelta] at hdelta
    nlinarith only [hdelta, hm, sq_nonneg a.linear]
  exact ⟨hD, hK, hC, add_pos hK hC, hdelta⟩

/-- The positive integer sum is unchanged by the finite producer's toNat. -/
theorem boundary_cayley_tail_sum_toNat (a : BoundaryCayleyTailPacket)
    (h : boundaryCayleyTailValid a) :
    (((boundaryCayleyTailSum a).toNat : ℕ) : ℝ) = (boundaryCayleyTailSum a : ℝ) := by
  exact_mod_cast Int.toNat_of_nonneg (boundary_cayley_tail_valid_pos a h).2.2.2.1.le

/-- The positive integer discriminant is unchanged by toNat. -/
theorem boundary_cayley_tail_delta_toNat (a : BoundaryCayleyTailPacket)
    (h : boundaryCayleyTailValid a) :
    (((boundaryCayleyTailDelta a).toNat : ℕ) : ℝ) = (boundaryCayleyTailDelta a : ℝ) := by
  exact_mod_cast Int.toNat_of_nonneg (boundary_cayley_tail_valid_pos a h).2.2.2.2.le

/-- Complete local tail G1, exposing the entire actual source packet. -/
theorem boundary_cayley_tail_recognize_certificate :
    ∀ (p : BoundaryCayleyInput) (a : BoundaryCayleyTailPacket),
      boundaryCayleyTailRecognize p = some a →
        a = boundaryCayleyTailPacketOf p ∧
        0 < p.denominator ∧
        (boundaryCayleyDefect p).c4 = 0 ∧ (boundaryCayleyDefect p).c3 = 0 ∧
        boundaryCayleyTailValid a ∧ 0 < a.constant ∧ 0 < boundaryCayleyTailSum a := by
  intro p a hs
  unfold boundaryCayleyTailRecognize at hs
  dsimp only at hs
  split_ifs at hs with ht
  have he := (Option.some.inj hs).symm
  subst a
  have hv : boundaryCayleyTailValid (boundaryCayleyTailPacketOf p) :=
    ⟨ht.1, ht.2.2.2.1, ht.2.2.2.2⟩
  have hp := boundary_cayley_tail_valid_pos (boundaryCayleyTailPacketOf p) hv
  exact ⟨rfl, ht.1, ht.2.1, ht.2.2.1, hv, hp.2.2.1, hp.2.2.2.1⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
