import QuantumAlgorithmResearch.CouplingCPCharacterization.GraphEncoding
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Actual site execution on the complete legal graph subspace

The original stationary-ratio source identification is a separate obligation.
Here the independent local trine coefficients are connected to the actual graph
register, with legal output configurations and all workspace clean derived.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open LocalRecipe
open scoped BigOperators Classical

/-- Every term is a genuine clean legal graph configuration, with the existing
label preserved. Totalization of zero columns adds no physical branch. -/
noncomputable def graphSiteColumn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (site : Fin n) (x : ColouredConfig G) (label : Fin q → Bool) (r : Fin 8) :
    Qatlib.Foundations.PureStateMath.QState (Reg (compilerQubits n q degree)) :=
  ∑ j : Fin 3, (positiveAmplitude (colourContext G site x.val) j r : ℂ) •
    Qatlib.Foundations.PureStateMath.Ket (graphEncode n q degree (colouredReplace G site x j).val label)

/-- Nonzero physical output terms are the literal single-site replacements;
legality and all clean auxiliary bits follow from the original input. -/
theorem graphEncode_siteKraus {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (site : Fin n) (x : ColouredConfig G) (label : Fin q → Bool) (r : Fin 8) :
    siteKrausColumn (siteWire n q degree site) (graphEncode n q degree x.val label)
        (colourContext G site x.val) r = graphSiteColumn G q degree site x label r := by
  unfold siteKrausColumn graphSiteColumn
  apply Finset.sum_congr rfl
  intro j _
  by_cases ha : positiveAmplitude (colourContext G site x.val) j r = 0
  · simp [ha]
  · rw [graphEncode_replace, colouredReplace_val_of_nonzero G site x j r ha]

/-- The actual same CPTP site channel on every legal graph raw matrix unit.
There are no assumed context, cleanup, isometry or output-legality certificates:
all generic physical premises are discharged from the supplied adjacency row
and literal graph encoding. Ket/bra configurations and existing labels may differ. -/
theorem compiler_graph_site_matrixUnit {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (site : Fin n) (ns : List (Fin n)) (hns : ns.Nodup)
    (hmem : ∀ u, u ∈ ns ↔ G.Adj site u) (hdegree : ns.length ≤ degree)
    (x y : ColouredConfig G) (label label' : Fin q → Bool) :
    let hsite : site ∉ ns := fun h => ((hmem site).mp h).ne rfl
    let e := bitVecEquiv (compilerQubits n q degree)
    (compilerSiteChannel n q degree site ns hns hsite hdegree).map
        (Matrix.single (e (graphEncode n q degree x.val label))
          (e (graphEncode n q degree y.val label')) 1) =
      ∑ r : Fin 8, labelPair (graphSiteColumn G q degree site x label r)
        (graphSiteColumn G q degree site y label' r) := by
  let hsite : site ∉ ns := fun h => ((hmem site).mp h).ne rfl
  have h := compiler_site_matrixUnit n q degree site ns hns hsite hdegree
    (graphEncode n q degree x.val label) (graphEncode n q degree y.val label')
    (graphEncode_siteWork_clean n q degree x.val label)
    (graphEncode_siteWork_clean n q degree y.val label')
    (colourContext G site x.val) (colourContext G site y.val)
    (graphEncode_neighbour_predicate G q degree site ns hmem x.val label)
    (graphEncode_neighbour_predicate G q degree site ns hmem y.val label')
  simpa only [graphEncode_siteEntry, graphEncode_siteKraus] using h

/-- Clean encoded raw graph/reference coefficients. Existing ket/bra labels
may differ; no positivity or product-input premise is imposed. -/
noncomputable def graphRawFrame {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (label label' : Fin q → Bool)
    (X : Matrix (ColouredConfig G × Fin r) (ColouredConfig G × Fin r) ℂ) :
    Matrix (Fin (2 ^ compilerQubits n q degree) × Fin r)
      (Fin (2 ^ compilerQubits n q degree) × Fin r) ℂ := fun a b =>
  (∑ x : ColouredConfig G, ∑ y : ColouredConfig G, X (x, a.2) (y, b.2) •
    Matrix.single (bitVecEquiv _ (graphEncode n q degree x.val label))
      (bitVecEquiv _ (graphEncode n q degree y.val label')) 1) a.1 b.1

/-- The shared-environment Kraus expression in clean legal graph coordinates.
This is not yet an identification with the original stationary-ratio lift. -/
noncomputable def graphSiteKrausFrame {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (site : Fin n) (label label' : Fin q → Bool)
    (X : Matrix (ColouredConfig G × Fin r) (ColouredConfig G × Fin r) ℂ) :
    Matrix (Fin (2 ^ compilerQubits n q degree) × Fin r)
      (Fin (2 ^ compilerQubits n q degree) × Fin r) ℂ := fun a b =>
  (∑ x : ColouredConfig G, ∑ y : ColouredConfig G, X (x, a.2) (y, b.2) •
    (∑ z : Fin 8, labelPair (graphSiteColumn G q degree site x label z)
      (graphSiteColumn G q degree site y label' z))) a.1 b.1

/-- Same actual channel, arbitrary complex input coefficients and every finite
reference, including dimension zero. Every output column is clean and legal. -/
theorem compiler_graph_site_reference {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (site : Fin n) (ns : List (Fin n)) (hns : ns.Nodup)
    (hmem : ∀ u, u ∈ ns ↔ G.Adj site u) (hdegree : ns.length ≤ degree)
    (label label' : Fin q → Bool)
    (X : Matrix (ColouredConfig G × Fin r) (ColouredConfig G × Fin r) ℂ) :
    let hsite : site ∉ ns := fun h => ((hmem site).mp h).ne rfl
    tensorLeft (compilerSiteChannel n q degree site ns hns hsite hdegree).map
      (graphRawFrame G q degree label label' X) =
        graphSiteKrausFrame G q degree site label label' X := by
  let hsite : site ∉ ns := fun h => ((hmem site).mp h).ne rfl
  have hblock (a b : Fin r) :
      (compilerSiteChannel n q degree site ns hns hsite hdegree).map
        (∑ x : ColouredConfig G, ∑ y : ColouredConfig G, X (x, a) (y, b) •
          Matrix.single (bitVecEquiv _ (graphEncode n q degree x.val label))
            (bitVecEquiv _ (graphEncode n q degree y.val label')) 1) =
      ∑ x : ColouredConfig G, ∑ y : ColouredConfig G, X (x, a) (y, b) •
        (∑ z : Fin 8, labelPair (graphSiteColumn G q degree site x label z)
          (graphSiteColumn G q degree site y label' z)) := by
    simp only [map_sum, map_smul]
    simp_rw [compiler_graph_site_matrixUnit G q degree site ns hns hmem hdegree]
  ext a b
  exact congrArg (fun A : Operator (2 ^ compilerQubits n q degree) => A a.1 b.1) (hblock a.2 b.2)

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
