import QuantumAlgorithmResearch.CouplingCPCharacterization.OldLabelLayout
import QuantumAlgorithmResearch.CouplingCPCharacterization.AugmentedLift
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! # Actual old-label dispatch, site execution and paid old-label resets

This is the finite quantum denotation of the compact emitter prefix. It keeps
all bit outcomes and padded-label fallback branches. Its expanded syntax is not
claimed to be a polynomial-size classical controller. Fresh retry is a later
continuation, and is not silently invoked before measuring the old input label.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical

def oldLabelSelect (n : ℕ) (hn : 0 < n) (history : List (Fin 2)) : Fin n :=
  if h : oldLabelDecode history < n then ⟨oldLabelDecode history, h⟩ else ⟨0, hn⟩

theorem oldLabelSelect_site (n q degree : ℕ) (hn : 0 < n) (hq : n ≤ 2 ^ q) (site : Fin n) :
    oldLabelSelect n hn (oldLabelPattern q (graphSiteLabel q site)) = site := by
  unfold oldLabelSelect
  rw [oldLabelDecode_site n q degree site hq, dif_pos site.isLt]

noncomputable def compilerSiteContinue (n q degree : ℕ) (site : Fin n) (ns : List (Fin n))
    (next : ObservedCircuit (Reg (compilerQubits n q degree))) :
    ObservedCircuit (Reg (compilerQubits n q degree)) :=
  labelPrepend (compilerSiteWord n q degree site ns)
    (labelErase (siteEnvironment (siteWire n q degree site)) next)

theorem compilerSiteContinue_map (n q degree : ℕ) (site : Fin n) (ns : List (Fin n))
    (hns : ns.Nodup) (hsite : site ∉ ns) (hdegree : ns.length ≤ degree)
    (next : ObservedCircuit (Reg (compilerQubits n q degree))) (A : Operator (2 ^ compilerQubits n q degree)) :
    labelQuantumMap (compilerSiteContinue n q degree site ns next) A =
      labelQuantumMap next ((compilerSiteChannel n q degree site ns hns hsite hdegree).map A) := by
  change _ = labelQuantumMap next (labelQuantumMap (compilerSiteProgram n q degree site ns) A)
  simp only [compilerSiteContinue, compilerSiteWord, compilerSiteProgram, siteErasedProgram,
    labelQuantumMap_prepend, labelQuantumMap_erase, labelQuantumMap_halt]

theorem compilerSiteContinue_wellFormed (n q degree : ℕ) (site : Fin n) (ns : List (Fin n))
    (hns : ns.Nodup) (hsite : site ∉ ns) (hdegree : ns.length ≤ degree)
    (next : ObservedCircuit (Reg (compilerQubits n q degree))) (hp : observedWellFormed next) :
    observedWellFormed (compilerSiteContinue n q degree site ns next) := by
  have hl := compiler_site_layout n q degree site ns hns hsite hdegree
  exact labelPrepend_wellFormed _ _
    (siteWord_legal _ (siteWire_injective n q degree site) _ _ hl.1 hl.2.1)
    (labelErase_wellFormed _ _ hp)

/-- The exact emitter order: all old-label measurements, selected site word,
three measured/reset environment bits, then paid old-label conditional X gates. -/
noncomputable def compilerPreRefreshProgram (n q degree : ℕ) (hn : 0 < n)
    (rows : Fin n → List (Fin n)) : ObservedCircuit (Reg (compilerQubits n q degree)) :=
  oldLabelObserve (compilerOldLabelWires n q degree) (fun history =>
    let site := oldLabelSelect n hn history
    compilerSiteContinue n q degree site (rows site)
      (oldLabelReset (compilerOldLabelWires n q degree) history (.halt true)))

theorem compilerPreRefreshProgram_wellFormed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) :
    observedWellFormed (compilerPreRefreshProgram n q degree hn rows) := by
  apply oldLabelObserve_wellFormed
  intro history
  exact compilerSiteContinue_wellFormed _ _ _ _ _ (hrows _) (fun h => ((hmem _ _).mp h).ne rfl)
    (hdegree _) _ (oldLabelReset_wellFormed _ _ _ True.intro)

/-- A genuine CPTP channel on all physical inputs, including padded-label
branches; no promise about a clean input is needed to construct the channel. -/
noncomputable def compilerPreRefreshChannel {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) :
    QuantumChannel (2 ^ compilerQubits n q degree) (2 ^ compilerQubits n q degree) :=
  (observedInstrument 1 (by simp) (relabelObserved (bitVecEquiv _) (compilerPreRefreshProgram n q degree hn rows))
    (relabelObserved_wellFormed _ _ (compilerPreRefreshProgram_wellFormed G q degree hn rows hrows hmem hdegree))).forget

/-- Raw original augmented input basis unit; all auxiliaries clean and the
existing site label encoded on the actual little-endian wires. -/
theorem compiler_preRefresh_matrixUnit {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (hq : n ≤ 2 ^ q) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree)
    (a b : ColouredConfig G) (i j : Fin n) :
    (compilerPreRefreshChannel G q degree hn rows hrows hmem hdegree).map
      (Matrix.single (bitVecEquiv _ (graphEncode n q degree a.val (graphSiteLabel q i)))
        (bitVecEquiv _ (graphEncode n q degree b.val (graphSiteLabel q j))) 1) =
    if i = j then
      graphEncodedOperator G q degree (fun _ => false) (fun _ => false)
        (General.weightedLift (originalGraphSource G i) (originalGraphStationaryLaw G i) (Matrix.single a b 1))
    else 0 := by
  change labelQuantumMap (compilerPreRefreshProgram n q degree hn rows) _ = _
  rw [compilerPreRefreshProgram, oldLabelObserve_matrixUnit,
    graphEncode_oldLabelRecord, graphEncode_oldLabelRecord]
  simp only [(oldLabelPattern_site_injective n q degree hq).eq_iff]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, if_pos rfl, oldLabelSelect_site n q degree hn hq i]
    rw [compilerSiteContinue_map n q degree i (rows i) (hrows i)
      (fun h => ((hmem i i).mp h).ne rfl) (hdegree i)]
    rw [compiler_graph_site_original_source_matrixUnit G q degree i (rows i) (hrows i) (hmem i) (hdegree i)]
    rw [oldLabelReset_graph_operator, labelQuantumMap_halt]
  · rw [if_neg hij, if_neg hij]

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
