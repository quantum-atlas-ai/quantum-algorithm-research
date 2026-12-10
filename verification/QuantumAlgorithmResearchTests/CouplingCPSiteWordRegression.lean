import QuantumAlgorithmResearch.CouplingCPCharacterization.SiteEndpoint
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality

/-! Full-type consumers of the actual neighbour/local/erase site execution. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPSiteWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open LocalRecipe
open scoped BigOperators Classical

-- Actual same channel on coherent free/blocked pairs, with all spectators retained.
example (n q degree : ℕ) (site : Fin n) (ns : List (Fin n))
    (hns : ns.Nodup) (hsite : site ∉ ns) (hdegree : ns.length ≤ degree)
    (outside outside' : Reg (compilerQubits n q degree))
    (hc : ∀ w ∈ siteWork n q degree, outside w = false)
    (hc' : ∀ w ∈ siteWork n q degree, outside' w = false)
    (a b : Fin 4)
    (ha : (ns.map (siteHigh n q degree)).all outside = contextFree a)
    (hb : (ns.map (siteHigh n q degree)).all outside' = contextFree b) :
    let wire := siteWire n q degree site
    let e := bitVecEquiv (compilerQubits n q degree)
    (compilerSiteChannel n q degree site ns hns hsite hdegree).map
        (Matrix.single (e (siteEntry wire outside a)) (e (siteEntry wire outside' b)) 1) =
      ∑ r : Fin 8, labelPair (siteKrausColumn wire outside a r) (siteKrausColumn wire outside' b r) :=
  compiler_site_matrixUnit n q degree site ns hns hsite hdegree outside outside' hc hc' a b ha hb

-- No input restriction, probability filter or nonzero-leaf premise on the ledger.
example (n q degree : ℕ) (site : Fin n) (ns : List (Fin n))
    (hdegree : ns.length ≤ degree) (hmax : degree ≤ 6) :
    ∀ ψ t, t ∈ observedTraces 1 (compilerSiteProgram n q degree site ns) ψ →
      t.queries = 0 ∧ t.gates ≤ 1720 ∧ t.measurements ≤ 3 :=
  compiler_site_paths n q degree site ns hdegree hmax

example {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire)
    (cs ws : List (Fin N)) (hd : (wire 5 :: (cs ++ ws)).Nodup) (hw : cs.length - 1 ≤ ws.length) :
    observedWellFormed (siteErasedProgram wire cs ws) :=
  siteErasedProgram_wellFormed wire hinj cs ws hd hw

-- The whole measured environment, rather than probabilities of individual columns.
example {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire)
    (outside outside' : Reg N) (a b : Fin 4) :
    (labelEraseChannel (siteEnvironment wire)).map
      (labelPair (siteTarget wire outside a) (siteTarget wire outside' b)) =
        ∑ r : Fin 8, labelPair (siteKrausColumn wire outside a r) (siteKrausColumn wire outside' b r) :=
  siteTarget_erasure wire hinj outside outside' a b

-- A label comparator can reserve more work than the actual site word uses.
example : compilerWorkCount 8 0 = 7 ∧ siteWorkCount 0 = 3 ∧
    (siteWork 129 8 0).length = 3 := by
  rw [siteWork_length]
  decide +kernel

example {N : ℕ} (wire : Fin 9 → Fin N) (cs ws : List (Fin N))
    (hw : cs.length - 1 ≤ ws.length) (hcs : cs.length = 6) :
    (siteWord wire cs ws).length = 1717 := by
  rw [siteWord_length _ _ _ hw, hcs]
  decide +kernel

example {N : ℕ} (wire : Fin 9 → Fin N) (cs ws : List (Fin N))
    (hcs : cs.length = 0) : (siteWord wire cs ws).length = 1417 := by
  rw [siteWord_length _ _ _ (by omega), hcs]
  decide +kernel

example {N : ℕ} (wire : Fin 9 → Fin N) (cs ws : List (Fin N))
    (hw : cs.length - 1 ≤ ws.length) (hcs : cs.length = 2) :
    (siteWord wire cs ws).length = 1445 := by
  rw [siteWord_length _ _ _ hw, hcs]
  decide +kernel

#print axioms compiler_site_matrixUnit
#print axioms compiler_site_paths
#print axioms siteErasedProgram_wellFormed
#print axioms siteTarget_erasure
end Tests.CouplingCPSiteWord
