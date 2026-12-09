import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
/-!
# General coupling source and additive support labels

The convention is `C a b x y = Pr[(x,y) ↦ (a,b)]` and `P a x = Pr[x ↦ a]`.
These objects retain both marginals of the original source. A support label
records the equation in the integer phase quotient; it does not assume a
quantum channel, complete positivity, or a fixed-state conclusion.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- General finite classical source, before stationary weighting or CP. -/
structure CouplingSource (Ω : Type*) [Fintype Ω] [DecidableEq Ω] where
  kernel : Ω → Ω → ℝ
  coupling : Ω → Ω → Ω → Ω → ℝ
  nonneg : ∀ a b x y, 0 ≤ coupling a b x y
  stochastic : ∀ x, ∑ a, kernel a x = 1
  marginal_left : ∀ a x y, ∑ b, coupling a b x y = kernel a x
  marginal_right : ∀ b x y, ∑ a, coupling a b x y = kernel b y
  absorbing : ∀ a b x, coupling a b x x = if a = b then kernel a x else 0
  symmetric : ∀ a b x y, coupling a b x y = coupling b a y x

/-- Every positive source edge has the same additive increment on both copies.
For the canonical root-lattice quotient, take `label x = [e_x-e_base]`.
-/
def SupportRespects {B : Type*} [AddCommGroup B]
    (S : CouplingSource Ω) (label : Ω → B) : Prop :=
  ∀ a b x y, 0 < S.coupling a b x y → label a - label x = label b - label y

/-- The actual one-copy law of a prescribed label increment. -/
noncomputable def incrementMass {B : Type*} [AddCommGroup B]
    (S : CouplingSource Ω) (label : Ω → B) (x : Ω) (d : B) : ℝ := by
  classical
  exact ∑ a, if label a - label x = d then S.kernel a x else 0

/-- Frozen first general-source bridge: both original marginals must imply
that the increment law is independent of the starting state. This is a
support theorem, not the general CP or unique-pure-state endpoint.
-/
def IncrementLawEndpoint : Prop :=
  ∀ (Ω : Type*) [Fintype Ω] [DecidableEq Ω]
    (B : Type*) [AddCommGroup B] (S : CouplingSource Ω) (label : Ω → B),
    SupportRespects S label →
    ∀ x y d, incrementMass S label x d = incrementMass S label y d

end QuantumAlgorithmResearch.CouplingCPCharacterization.General
