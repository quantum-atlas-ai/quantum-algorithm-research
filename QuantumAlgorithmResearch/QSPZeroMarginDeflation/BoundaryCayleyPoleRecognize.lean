module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyPoleModel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.SplitIfs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Exact executable branch exposure for the two nonzero omitted-pole cases.
The quadratic branch includes c1=c0=0; the constant branch rejects zero defect. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Both guards and the entire actual factory packet, not just selected fields. -/
theorem boundary_cayley_pole_recognize_shape (p : BoundaryCayleyInput)
    (a : BoundaryCayleyPolePacket) (hs : boundaryCayleyPoleRecognize p = some a) :
    0 < p.denominator ∧
    (boundaryCayleyDefect p).c4 = 0 ∧
    (boundaryCayleyDefect p).c3 = 0 ∧
    ((0 < (boundaryCayleyDefect p).c2 ∧
      (boundaryCayleyDefect p).c1^2 =
        4*(boundaryCayleyDefect p).c2*(boundaryCayleyDefect p).c0 ∧
      a = boundaryCayleyPoleQuadraticPacket p) ∨
     ((boundaryCayleyDefect p).c2 = 0 ∧
      (boundaryCayleyDefect p).c1 = 0 ∧
      0 < (boundaryCayleyDefect p).c0 ∧
      a = boundaryCayleyPoleConstantPacket p)) := by
  unfold boundaryCayleyPoleRecognize at hs
  dsimp only at hs
  split_ifs at hs with hcommon hquadratic hconstant
  · exact ⟨hcommon.1, hcommon.2.1, hcommon.2.2,
      Or.inl ⟨hquadratic.1, hquadratic.2, (Option.some.inj hs).symm⟩⟩
  · exact ⟨hcommon.1, hcommon.2.1, hcommon.2.2,
      Or.inr ⟨hconstant.1, hconstant.2.1, hconstant.2.2, (Option.some.inj hs).symm⟩⟩

/-- Complete local pole G1. Successful execution supplies a positive new n/d
and a nonzero reverse-Cayley origin even though its leading u is zero. -/
theorem boundary_cayley_pole_recognize_certificate :
    ∀ (p : BoundaryCayleyInput) (a : BoundaryCayleyPolePacket),
      boundaryCayleyPoleRecognize p = some a →
        0 < p.denominator ∧
        (boundaryCayleyDefect p).c4 = 0 ∧
        (boundaryCayleyDefect p).c3 = 0 ∧
        ((0 < (boundaryCayleyDefect p).c2 ∧
          (boundaryCayleyDefect p).c1^2 =
            4*(boundaryCayleyDefect p).c2*(boundaryCayleyDefect p).c0 ∧
          a = boundaryCayleyPoleQuadraticPacket p) ∨
         ((boundaryCayleyDefect p).c2 = 0 ∧
          (boundaryCayleyDefect p).c1 = 0 ∧
          0 < (boundaryCayleyDefect p).c0 ∧
          a = boundaryCayleyPoleConstantPacket p)) ∧
        a.block.u = 0 ∧
        0 < boundaryCayleyOriginSq a.block ∧
        0 < a.numerator ∧ 0 < a.denominator := by
  intro p a hs
  obtain ⟨hD, h4, h3, hbranch⟩ := boundary_cayley_pole_recognize_shape p a hs
  refine ⟨hD, h4, h3, hbranch, ?_⟩
  rcases hbranch with ⟨hB, _, rfl⟩ | ⟨_, _, hC, rfl⟩
  · have hS : 0 < boundaryCayleyOriginSq
        (⟨0, 2*(boundaryCayleyDefect p).c2, (boundaryCayleyDefect p).c1⟩ : BoundaryCayleyBlock) := by
      change 0 < ((boundaryCayleyDefect p).c1-0)^2 + (2*(boundaryCayleyDefect p).c2)^2
      have hpos : 0 < 2*(boundaryCayleyDefect p).c2 := by positivity
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hpos)
    have hBn : 0 < (boundaryCayleyDefect p).c2.toNat := by omega
    have hSn : 0 < (boundaryCayleyOriginSq
        (⟨0, 2*(boundaryCayleyDefect p).c2, (boundaryCayleyDefect p).c1⟩ : BoundaryCayleyBlock)).toNat := by
      omega
    change 0 = 0 ∧ 0 < boundaryCayleyOriginSq
        (⟨0, 2*(boundaryCayleyDefect p).c2, (boundaryCayleyDefect p).c1⟩ : BoundaryCayleyBlock) ∧
      0 < (1:ℕ) ∧
      0 < 64*(boundaryCayleyDefect p).c2.toNat*p.denominator^2*
        (boundaryCayleyOriginSq
          (⟨0, 2*(boundaryCayleyDefect p).c2, (boundaryCayleyDefect p).c1⟩ : BoundaryCayleyBlock)).toNat
    exact ⟨rfl, hS, by decide, by positivity⟩
  · have hCn : 0 < (boundaryCayleyDefect p).c0.toNat := by omega
    change 0 = 0 ∧ 0 < (1:ℤ) ∧ 0 < (boundaryCayleyDefect p).c0.toNat ∧
      0 < 16*p.denominator^2
    exact ⟨rfl, by decide, hCn, by positivity⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
