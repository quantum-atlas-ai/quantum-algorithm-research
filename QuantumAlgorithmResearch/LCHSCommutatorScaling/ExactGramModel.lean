module

public import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGramDefs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs

@[expose] public section

/-!
# Exact operator norms of the anticommuting propagator and its inverse

The target operators and radii are the existing `rescaledStep` and
`sharpGramRadius`. The inverse is Mathlib's actual matrix inverse. Nonempty
registers are required for these norm equalities; no spectral multiplicities
or additional state-normalization promises are included.
-/

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open Matrix
open scoped Matrix.Norms.L2Operator

/-- Exact forward and inverse L2 operator norms, first on the original generic
scalar curve and then directly at the original physical trigonometric parameters. -/
def ExactGramSpecification : Prop :=
  (∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (P Q : Matrix I I ℂ) (c h d : ℝ),
    P.IsHermitian → Q.IsHermitian →
    P * P = 1 → Q * Q = 1 → P * Q = -(Q * P) →
    c ^ 2 + h ^ 2 - d ^ 2 = 1 →
    let F := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q d h c 1
    let R := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d
    ‖F‖ = R ∧ ‖F⁻¹‖ = R) ∧
  (∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (P Q : Matrix I I ℂ) (a ω ν t : ℝ),
    P.IsHermitian → Q.IsHermitian →
    P * P = 1 → Q * Q = 1 → P * Q = -(Q * P) →
    0 < a → a < ω → 0 < ν → ν ^ 2 = ω ^ 2 - a ^ 2 →
    let F := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν)
    let R := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius (a * (Real.sin (ν * t) / ν))
    ‖F‖ = R ∧ ‖F⁻¹‖ = R)

end QuantumAlgorithmResearch.LCHSCommutatorScaling
