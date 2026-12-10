import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSource
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
/-!
# A source-derived common increment law

Both marginals of the same nonnegative coupling transport every additive
support label with one common increment law. No CP, stationarity,
irreducibility, or finite-group assumption is used in this first bridge.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open scoped BigOperators

variable {Ω B : Type*} [Fintype Ω] [DecidableEq Ω] [AddCommGroup B]

theorem incrementMass_eq (S : CouplingSource Ω) (label : Ω → B)
    (h : SupportRespects S label) (x y : Ω) (d : B) :
    incrementMass S label x d = incrementMass S label y d := by
  classical
  have term (a b : Ω) :
      (if label a - label x = d then S.coupling a b x y else 0) =
        if label b - label y = d then S.coupling a b x y else 0 := by
    by_cases hc : S.coupling a b x y = 0
    · simp [hc]
    · have hs := h a b x y (lt_of_le_of_ne (S.nonneg a b x y) (Ne.symm hc))
      rw [hs]
  calc
    incrementMass S label x d =
        ∑ a, ∑ b, if label a - label x = d then S.coupling a b x y else 0 := by
      simp only [incrementMass]
      apply Finset.sum_congr rfl
      intro a _
      split_ifs <;> simp [S.marginal_left]
    _ = ∑ a, ∑ b, if label b - label y = d then S.coupling a b x y else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_congr rfl (fun b _ => term a b)
    _ = ∑ b, ∑ a, if label b - label y = d then S.coupling a b x y else 0 :=
      Finset.sum_comm
    _ = incrementMass S label y d := by
      simp only [incrementMass]
      apply Finset.sum_congr rfl
      intro b _
      split_ifs <;> simp [S.marginal_right]

theorem increment_law_endpoint : IncrementLawEndpoint := by
  intro Ω _ _ B _ S label h x y d
  exact incrementMass_eq S label h x y d

end QuantumAlgorithmResearch.CouplingCPCharacterization.General
