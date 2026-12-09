import QuantumAlgorithmResearch.Concepts.GraphDecomposition.BagDPBound
import QuantumAlgorithmResearch.Concepts.GraphDecomposition.JoinCostBound
import QuantumAlgorithmResearch.Concepts.GraphDecomposition.SignatureBound
import QuantumAlgorithmResearch.Concepts.GraphDecomposition.UpperBoundLaw

/-!
# Literal consumers of the retained graph-cost contracts

These types preserve the original source's finite-field, disjointness
and bag-size premises. They audit the retained upper bounds; none asserts
a decomposition-construction algorithm, or a lower bound.
-/

set_option autoImplicit false
set_option warningAsError true

open CircuitSimulationCostFrontier

namespace QuantumAlgorithmResearchTests.GraphDecomposition

example {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix ι κ (ZMod 2)) :
    Nat.card (LinearMap.range M.mulVecLin) = 2 ^ M.rank :=
  natCard_range_mulVecLin M

example {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    Nat.card (LinearMap.range (signatureMap G X)) = 2 ^ (cutMatrix G X).rank :=
  signature_card G X

example {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    Nat.card (LinearMap.range (fullSignatureMap G X)) = 2 ^ (fullCutMatrix G X).rank :=
  fullSignature_card G X

example {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    (cutMatrix G X).rank ≤ (fullCutMatrix G X).rank :=
  cutRank_le_fullRank G X

example {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Nat}
    {A : Finset V} {t : DecompTree V} (h : CutRankLe G w t)
    (hdisj : TreeDisjoint t) (hsub : t.leaves ⊆ A) :
    t.tableEntries G ≤ A.card * 2 ^ w :=
  total_table_le h hdisj hsub

example {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Nat}
    {t : DecompTree V} (h : CutRankLe G w t) (hdisj : TreeDisjoint t) :
    JoinCost G t ≤ (t.leaves.card - 1) * 2 ^ (2 * w) :=
  joinCost_le_leaf h hdisj

example {w : Nat} {t : NiceNode} (h : BagBound w t) :
    totalCost t ≤ nodeCount t * 2 ^ (w + 1) :=
  totalCost_le h

end QuantumAlgorithmResearchTests.GraphDecomposition
