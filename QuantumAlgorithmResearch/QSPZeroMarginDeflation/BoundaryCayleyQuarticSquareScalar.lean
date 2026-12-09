module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! Scalar identities for the zero-discriminant quartic quotient. This is a
proof-side algebraic certificate; no executable definitions are introduced. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem boundary_cayley_quartic_square_scalar_certificate :
    ∀ (A B C D E r : ℝ), 0 < A →
      A*r^4+B*r^3+C*r^2+D*r+E = 0 →
      4*A*r^3+3*B*r^2+2*C*r+D = 0 →
      (B+2*A*r)^2-4*A*(C+2*B*r+3*A*r^2) = 0 →
      8*A^2*D = B*(4*A*C-B^2) ∧
      64*A^3*E = (4*A*C-B^2)^2 ∧
      3*B^2-8*A*C = (B+4*A*r)^2 := by
  intro A B C D E r hA heval hderiv hdisc
  have hAn : A ≠ 0 := ne_of_gt hA
  have hC : C = (B^2-4*A*B*r-8*A^2*r^2)/(4*A) := by
    apply (eq_div_iff (by positivity : (4:ℝ)*A ≠ 0)).2
    nlinarith only [hdisc]
  have hD : D = -4*A*r^3-3*B*r^2-2*C*r := by
    linarith only [hderiv]
  have hE : E = 3*A*r^4+2*B*r^3+C*r^2 := by
    linear_combination heval - r*hderiv
  rw [hD, hE, hC]
  constructor
  · field_simp [hAn]
    ring
  constructor
  · field_simp [hAn]
    ring
  · field_simp [hAn]
    ring

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
end
