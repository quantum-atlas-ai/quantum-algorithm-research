module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith

/-! Elementary common-scale error accounting. It is later instantiated with
the actual gamma, actual array decode, and unchanged original P; it is not an
independent runtime error certificate or a fee observer. -/

@[expose] public section

set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Reserve a quarter of the target for the old actual producer and a
sixteenth for the near-one common scale. No relative-margin premise appears. -/
theorem boundary_cayley_rotation_scalar_error (ε x y γ : ℝ)
    (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hg0 : 0 ≤ γ) (hg1 : γ ≤ 1)
    (herr : |x+y-1| ≤ ε/4) (hgap : 1-γ ≤ ε/16) :
    |x+γ^2*y-1| ≤ ε := by
  obtain ⟨hl,hu⟩ := abs_le.mp herr
  have hy2 : y ≤ 2 := by linarith
  have hg2 : γ^2 ≤ 1 := by nlinarith
  have hloss0 : 0 ≤ (1-γ^2)*y := mul_nonneg (sub_nonneg.mpr hg2) hy
  have hloss : (1-γ^2)*y ≤ 4*(1-γ) := by
    have h := mul_le_mul_of_nonneg_left hy2 (sub_nonneg.mpr hg2)
    nlinarith [sq_nonneg (1-γ)]
  apply abs_le.mpr
  constructor
  · nlinarith
  · nlinarith

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
