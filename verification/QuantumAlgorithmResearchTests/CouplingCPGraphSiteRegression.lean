import QuantumAlgorithmResearch.CouplingCPCharacterization.GraphSite
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! Full-type consumer starting from the actual legal coloured graph encoding. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPGraphSite
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open LocalRecipe
open scoped BigOperators Classical

-- All generic site context/cleanliness/layout premises have been derived.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (site : Fin n) (ns : List (Fin n)) (hns : ns.Nodup)
    (hmem : ∀ u, u ∈ ns ↔ G.Adj site u) (hdegree : ns.length ≤ degree)
    (x y : ColouredConfig G) (label label' : Fin q → Bool) :
    let hsite : site ∉ ns := fun h => ((hmem site).mp h).ne rfl
    let e := bitVecEquiv (compilerQubits n q degree)
    (compilerSiteChannel n q degree site ns hns hsite hdegree).map
        (Matrix.single (e (graphEncode n q degree x.val label))
          (e (graphEncode n q degree y.val label')) 1) =
      ∑ r : Fin 8, labelPair (graphSiteColumn G q degree site x label r)
        (graphSiteColumn G q degree site y label' r) :=
  compiler_graph_site_matrixUnit G q degree site ns hns hmem hdegree x y label label'

-- The actual same channel on arbitrary complex graph/reference coefficients.
example {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (site : Fin n) (ns : List (Fin n)) (hns : ns.Nodup)
    (hmem : ∀ u, u ∈ ns ↔ G.Adj site u) (hdegree : ns.length ≤ degree)
    (label label' : Fin q → Bool)
    (X : Matrix (ColouredConfig G × Fin r) (ColouredConfig G × Fin r) ℂ) :
    let hsite : site ∉ ns := fun h => ((hmem site).mp h).ne rfl
    tensorLeft (compilerSiteChannel n q degree site ns hns hsite hdegree).map
      (graphRawFrame G q degree label label' X) =
        graphSiteKrausFrame G q degree site label label' X :=
  compiler_graph_site_reference G q degree site ns hns hmem hdegree label label' X

-- The predicate correspondence even holds on illegal strings; legality is
-- needed to show a blocked input is vacancy and every nonzero output is legal.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (site : Fin n) (ns : List (Fin n))
    (hmem : ∀ u, u ∈ ns ↔ G.Adj site u) (x : SpinConfig n) (label : Fin q → Bool) :
    (ns.map (siteHigh n q degree)).all (graphEncode n q degree x label) =
      contextFree (colourContext G site x) :=
  graphEncode_neighbour_predicate G q degree site ns hmem x label

example (n q degree : ℕ) :
    Function.Injective (fun p : SpinConfig n × (Fin q → Bool) => graphEncode n q degree p.1 p.2) :=
  graphEncode_injective n q degree

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (site : Fin n) (x : ColouredConfig G) (j : Fin 3) (r : Fin 8)
    (ha : positiveAmplitude (colourContext G site x.val) j r ≠ 0) :
    (colouredReplace G site x j).val = Function.update x.val site j :=
  colouredReplace_val_of_nonzero G site x j r ha

example (n q degree : ℕ) (x : SpinConfig n) (label : Fin q → Bool) :
    ∀ w ∈ compilerWork n q degree, graphEncode n q degree x label w = false :=
  graphEncode_work_clean n q degree x label

-- Zero sites and no label still have a well-defined clean auxiliary register.
example : graphEncode 0 0 0 Fin.elim0 Fin.elim0 = fun _ => false := by
  funext w
  apply graphEncode_aux
  · omega
  · have h := w.isLt
    simpa only [compilerQubits, compilerWorkCount, graphLabelStart, Nat.add_zero] using h

-- An isolated site is free for either occupied colour as well as vacancy.
example : colourContext (⊥ : SimpleGraph (Fin 1)) 0 (fun _ => 1) = 1 := by decide +kernel
example : colourContext (⊥ : SimpleGraph (Fin 1)) 0 (fun _ => 2) = 2 := by decide +kernel

#print axioms compiler_graph_site_matrixUnit
#print axioms compiler_graph_site_reference
#print axioms graphEncode_injective
#print axioms graphEncode_replace
#print axioms graphEncode_neighbour_predicate
#print axioms colouredReplace_val_of_nonzero
end Tests.CouplingCPGraphSite
