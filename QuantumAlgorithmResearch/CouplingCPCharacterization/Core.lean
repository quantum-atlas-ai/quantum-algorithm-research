import Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel
import Mathlib.LinearAlgebra.Matrix.Notation
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath

/-!
# Literal three-state coupling and its stationary-ratio lift

The matrix convention is `C a b x y = Pr[(x,y) ↦ (a,b)]`.
The stationary law is uniform, so Definition 6's stationary ratios cancel.
No positivity, grandness or convergence conclusion is a field of these objects.
The parameter is unrestricted in the definitions; different parameter ranges
will be proved to characterize legality, positivity and grandness.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

set_option autoImplicit false

open scoped BigOperators ComplexOrder

abbrev Point := Fin 3
abbrev Coupling := Point → Point → Point → Point → ℝ

/-- Three-type correlation before any positivity assumption. -/
noncomputable def correlation (t : ℝ) (x y : Point) : ℝ :=
  if x = y then 1 else t

/-- A literal transition array, including the region where its lift is not positive. -/
noncomputable def coupling (t : ℝ) (a b x y : Point) : ℝ :=
  if a = 2 ∧ b = 2 then 1 / 3
  else if a = 2 ∨ b = 2 then 0
  else (1 + (if a = b then 1 else -1) * correlation t x y) / 6

/-- The fixed uniform marginal transition matrix. -/
noncomputable def kernel (_a _x : Point) : ℝ := 1 / 3

/-- Classical shared randomness must reproduce the same four-index array. -/
def IsGrand (C : Coupling) : Prop :=
  ∃ (r : ℕ) (p : Fin r → ℝ) (f : Fin r → Point → Point),
    (∀ k, 0 ≤ p k) ∧ (∑ k, p k) = 1 ∧
    ∀ a b x y, C a b x y =
      ∑ k, p k * (if f k x = a ∧ f k y = b then 1 else 0)

/-- All source coupling requirements, without a quantum conclusion. -/
def IsLegal (C : Coupling) : Prop :=
  (∀ a b x y, 0 ≤ C a b x y) ∧
  (∀ a x y, ∑ b, C a b x y = kernel a x) ∧
  (∀ b x y, ∑ a, C a b x y = kernel b y) ∧
  (∀ a b x, C a b x x = if a = b then kernel a x else 0) ∧
  (∀ a b x y, C a b x y = C b a y x)

/-- The original source lift, not a replacement channel selected for easy synthesis. -/
noncomputable def sourceLift (t : ℝ) (A : Operator 3) : Operator 3 :=
  fun x y => ∑ a : Point, ∑ b : Point, (coupling t a b x y : ℂ) * A a b

/-- Complex linearity of the literal source sum. -/
noncomputable def sourceMap (t : ℝ) : Operator 3 →ₗ[ℂ] Operator 3 where
  toFun := sourceLift t
  map_add' := by
    intro A B
    ext x y
    simp [sourceLift, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro z A
    ext x y
    simp [sourceLift, Finset.mul_sum, mul_left_comm]

/-- The uniform qsample projector, with no square-root representation hidden in assumptions. -/
noncomputable def target : Operator 3 := fun _ _ => 1 / 3

/-- The antisymmetric binary measurement effect. -/
noncomputable def effect : Operator 3 :=
  !![(1 / 2 : ℂ), -1 / 2, 0; -1 / 2, 1 / 2, 0; 0, 0, 0]

/-- The actual second prepared output. It is not positive for all parameters. -/
noncomputable def prepared (t : ℝ) : Operator 3 :=
  (t : ℂ) • target + (((1 - t) / 3 : ℝ) : ℂ) • (1 : Operator 3)

/-- Born functional of the fixed effect, defined on the whole complex matrix space. -/
noncomputable def outcome (A : Operator 3) : ℂ := Matrix.trace (effect * A)

/-- The claimed equivalent measurement/preparation expression. -/
noncomputable def measurePrepare (t : ℝ) (A : Operator 3) : Operator 3 :=
  Matrix.trace A • target + outcome A • (prepared t - target)

/-- Iterate the actual source map. -/
noncomputable def iterate (t : ℝ) (m : ℕ) (A : Operator 3) : Operator 3 :=
  (sourceLift t)^[m] A

/-- Candidate nontrivial eigenvalue, to be established from the source formula. -/
noncomputable def rate (t : ℝ) : ℝ := (1 - t) / 3

end QuantumAlgorithmResearch.CouplingCPCharacterization
