module

public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.ConnectedIsingOrderedRaw
public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.SourceIntegralRecursion
public import Qatlib.Concepts.TrotterFormula.GeneralOrder.TrotterPrefixCounting
public import Mathlib.Tactic

@[expose] public section
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! General matrix/word/finite-sum endpoints extracted from a mixed research
file with complete original hypotheses, constants and signed/empty cases. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNearOppositeResearch

open Matrix TrotterIntegralResearch

open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem budget_ordered_prefix_le_raw {I : Type} [Fintype I] [DecidableEq I]
    (xs : List (Matrix I I ℂ)) (p : ℕ) :
    orderedPrefixBudget xs p ≤ pfCommAlphaSelf xs (p+1) := by
  unfold orderedPrefixBudget
  -- The source budget fixes classical equality internally. Transport that
  -- dictionary before specializing to concrete matrices.
  have hd : (fun a b : I => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq I) := Subsingleton.elim _ _
  rw [hd]
  exact (Finset.sum_le_sum (fun j _ =>
    TrotterConnectedIsingResearch.orderedAdBudget_le_raw
      (xs.take j.val) (xs.getD j.val 0) p)).trans
    (pf_prefix_commutator_budget_le xs p)

end TrotterNearOppositeResearch
