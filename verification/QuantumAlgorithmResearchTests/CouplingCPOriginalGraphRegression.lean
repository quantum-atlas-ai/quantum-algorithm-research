import QuantumAlgorithmResearch.CouplingCPCharacterization.OriginalPhysical
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! Consumers of the independent original graph array/law and SAME physical map. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPOriginalGraph
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open LocalRecipe
open scoped BigOperators Classical ComplexOrder

-- The actual array is a legal source on all original legal configurations.
noncomputable example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (site : Fin n) :
    General.CouplingSource (ColouredConfig G) := originalGraphSource G site

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (site : Fin n) (a x y : ColouredConfig G) :
    (∑ b, originalGraphCoupling G site a b x y) = originalGraphKernel G site a x :=
  originalGraphCoupling_left G site a x y

noncomputable example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (site : Fin n) : General.StationaryLaw (originalGraphSource G site) :=
  originalGraphStationaryLaw G site

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : ColouredConfig G) :
    graphGibbs G x = ((3 - 2 * Real.sqrt 2) / 2) ^
      (Finset.univ.filter (fun i : Fin n => x.val i ≠ 2)).card / graphPartition G :=
  graphGibbs_eq_occupation_power G x

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (site : Fin n) (a x : ColouredConfig G) (ha : sameOutside site a.val x.val) :
    Real.sqrt (graphGibbs G x) / Real.sqrt (graphGibbs G a) =
      Real.sqrt (localProbability (x.val site)) / Real.sqrt (localProbability (a.val site)) :=
  graphGibbs_sameOutside_sqrt_ratio G site a x ha

-- Derived original ratios and original Gram columns, in the original index order.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (site : Fin n) (a : ColouredConfig G) (label : Fin q → Bool) (r : Fin 8) :
    (∑ x : ColouredConfig G,
      (General.sourceAmplitude (originalGraphStationaryLaw G site) x /
        General.sourceAmplitude (originalGraphStationaryLaw G site) a *
        (originalGraphGram G site a x r : ℂ)) • Qatlib.Foundations.PureStateMath.Ket (graphEncode n q degree x.val label)) =
      graphSiteColumn G q degree site a label r :=
  originalGraphWeightedKraus_column G q degree site a label r

-- Full SAME original Definition-6 lift on arbitrary complex operators.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (site : Fin n) (ns : List (Fin n)) (hns : ns.Nodup)
    (hmem : ∀ u, u ∈ ns ↔ G.Adj site u) (hdegree : ns.length ≤ degree)
    (label label' : Fin q → Bool) (A : Matrix (ColouredConfig G) (ColouredConfig G) ℂ) :
    let hsite : site ∉ ns := fun h => ((hmem site).mp h).ne rfl
    (compilerSiteChannel n q degree site ns hns hsite hdegree).map
      (graphEncodedOperator G q degree label label' A) =
    graphEncodedOperator G q degree label label'
      (General.weightedLift (originalGraphSource G site) (originalGraphStationaryLaw G site) A) :=
  compiler_graph_site_original_source G q degree site ns hns hmem hdegree label label' A

-- Every raw reference block, with no positivity/product or nonzero-dimension assumption.
example {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (site : Fin n) (ns : List (Fin n)) (hns : ns.Nodup)
    (hmem : ∀ u, u ∈ ns ↔ G.Adj site u) (hdegree : ns.length ≤ degree)
    (label label' : Fin q → Bool)
    (X : Matrix (ColouredConfig G × Fin r) (ColouredConfig G × Fin r) ℂ) :
    let hsite : site ∉ ns := fun h => ((hmem site).mp h).ne rfl
    tensorLeft (compilerSiteChannel n q degree site ns hns hsite hdegree).map
      (graphRawFrame G q degree label label' X) = graphOriginalSourceFrame G q degree site label label' X :=
  compiler_graph_site_original_reference G q degree site ns hns hmem hdegree label label' X

-- Same actual site program, all paths, now with the source identity above.
example (n q degree : ℕ) (site : Fin n) (ns : List (Fin n))
    (hd : ns.length ≤ degree) (hm : degree ≤ 6) :
    ∀ ψ t, t ∈ observedTraces 1 (compilerSiteProgram n q degree site ns) ψ →
      t.queries = 0 ∧ t.gates ≤ 1720 ∧ t.measurements ≤ 3 :=
  compiler_site_paths n q degree site ns hd hm

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (site : Fin n) :
    (General.reshuffled (originalGraphSource G site)).PosSemidef :=
  originalGraph_reshuffled_posSemidef G site

-- The independently prescribed off-diagonal and cross-context entries.
example : originalLocalCoupling 0 0 0 1 = occupiedMass / 8 := by
  norm_num +decide [originalLocalCoupling]
  ring
example : originalLocalCoupling 0 1 0 1 = 3 * occupiedMass / 8 := by
  norm_num +decide [originalLocalCoupling]
  ring
example : originalLocalCoupling 0 2 0 3 = occupiedMass / 2 := by
  norm_num +decide [originalLocalCoupling, localProbability]
example : originalLocalCoupling 2 2 3 3 = 1 := by
  norm_num +decide [originalLocalCoupling]

#print axioms originalGraphSource
#print axioms originalGraphStationaryLaw
#print axioms originalGraphWeightedKraus_column
#print axioms compiler_graph_site_original_source
#print axioms compiler_graph_site_original_reference
#print axioms originalGraph_reshuffled_posSemidef
end Tests.CouplingCPOriginalGraph
