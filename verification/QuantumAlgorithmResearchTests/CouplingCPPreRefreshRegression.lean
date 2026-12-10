import QuantumAlgorithmResearch.CouplingCPCharacterization.PreRefreshPaths
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! Strict consumers of the original augmented source and actual old-label prefix. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPPreRefresh
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open scoped BigOperators Classical

noncomputable example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 0 < n) :
    General.CouplingSource (ColouredConfig G × Fin n) := augmentedGraphSource G hn

noncomputable example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 0 < n) :
    General.StationaryLaw (augmentedGraphSource G hn) := augmentedGraphStationaryLaw G hn

-- Classical output labels are shared. Quantum OLD input labels therefore select
-- the actual site, and all fresh output-label pairs have coefficient 1/n.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 0 < n)
    (A : Matrix (ColouredConfig G × Fin n) (ColouredConfig G × Fin n) ℂ)
    (x y : ColouredConfig G) (l k : Fin n) :
    General.weightedLift (augmentedGraphSource G hn) (augmentedGraphStationaryLaw G hn) A (x,l) (y,k) =
      (∑ site : Fin n, General.weightedLift (originalGraphSource G site)
        (originalGraphStationaryLaw G site) (fun a b => A (a,site) (b,site)) x y) / n :=
  augmented_weightedLift_eq_blocks G hn A (x,l) (y,k)

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 0 < n)
    (a b x y : ColouredConfig G) (i j l k : Fin n) :
    General.weightedLift (augmentedGraphSource G hn) (augmentedGraphStationaryLaw G hn)
      (Matrix.single (a,i) (b,j) 1) (x,l) (y,k) =
    if i = j then General.weightedLift (originalGraphSource G i) (originalGraphStationaryLaw G i)
      (Matrix.single a b 1) x y / n else 0 :=
  augmented_weightedLift_matrixUnit G hn a b x y i j l k

-- Actual successive physical bit measurements, with arbitrary continuation.
example {N : ℕ} (ws : List (Fin N)) (next : List (Fin 2) → ObservedCircuit (Reg N)) (x y : Reg N) :
    labelQuantumMap (oldLabelObserve ws next) (Matrix.single (bitVecEquiv N x) (bitVecEquiv N y) 1) =
      if oldLabelRecord ws x = oldLabelRecord ws y then
        labelQuantumMap (next (oldLabelRecord ws x)) (Matrix.single (bitVecEquiv N x) (bitVecEquiv N y) 1)
      else 0 := oldLabelObserve_matrixUnit ws next x y

-- The empty one-site label, and the actual padded old-label fallback, execute.
example : oldLabelSelect 1 (by decide) [] = 0 := by decide +kernel
example : oldLabelSelect 3 (by decide) [1,1] = 0 := by decide +kernel
example : oldLabelSelect 3 (by decide) [0,1] = 2 := by decide +kernel

-- A CPTP map is constructed on ALL physical inputs, independently of clean-frame
-- hypotheses. Its restriction below reaches the actual fresh-retry input frame.
noncomputable example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) :
    QuantumChannel (2 ^ compilerQubits n q degree) (2 ^ compilerQubits n q degree) :=
  compilerPreRefreshChannel G q degree hn rows hrows hmem hdegree

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (hq : n ≤ 2 ^ q) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree)
    (A : Matrix (ColouredConfig G × Fin n) (ColouredConfig G × Fin n) ℂ) :
    (compilerPreRefreshChannel G q degree hn rows hrows hmem hdegree).map
      (augmentedGraphEncodedOperator G q degree A) =
      graphEncodedOperator G q degree (fun _ => false) (fun _ => false) (preRefreshGraphMap G A) :=
  compiler_preRefresh_operator G q degree hn hq rows hrows hmem hdegree A

-- System×reference ordering is retained for every finite reference, including 0.
example {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (hq : n ≤ 2 ^ q) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree)
    (X : Matrix ((ColouredConfig G × Fin n) × Fin r) ((ColouredConfig G × Fin n) × Fin r) ℂ) :
    tensorLeft (compilerPreRefreshChannel G q degree hn rows hrows hmem hdegree).map
      (augmentedGraphRawFrame G q degree X) =
      graphRawFrame G q degree (fun _ => false) (fun _ => false) (preRefreshGraphReference G X) :=
  compiler_preRefresh_reference G q degree hn hq rows hrows hmem hdegree X

example (n q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hdegree : ∀ site, (rows site).length ≤ degree) (hmax : degree ≤ 6) :
    ∀ ψ t, t ∈ observedTraces 1 (compilerPreRefreshProgram n q degree hn rows) ψ →
      t.queries = 0 ∧ t.gates ≤ 1720 + q ∧ t.measurements ≤ q + 3 :=
  compiler_preRefresh_paths n q degree hn rows hdegree hmax

#print axioms augmentedGraphSource
#print axioms augmentedGraphStationaryLaw
#print axioms augmented_weightedLift_eq_blocks
#print axioms compiler_preRefresh_operator
#print axioms compiler_preRefresh_reference
#print axioms compiler_preRefresh_paths
end Tests.CouplingCPPreRefresh
