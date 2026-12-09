import QuantumAlgorithmResearch.CouplingCPCharacterization.SiteLayout
import QuantumAlgorithmResearch.CouplingCPCharacterization.SiteErase
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Complete actual site update at the emitter's addresses -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open LocalRecipe
open scoped BigOperators Classical

noncomputable def compilerSiteProgram (n q degree : ℕ) (site : Fin n) (ns : List (Fin n)) :
    ObservedCircuit (Reg (compilerQubits n q degree)) :=
  siteErasedProgram (siteWire n q degree site) (ns.map (siteHigh n q degree)) (siteWork n q degree)

noncomputable def compilerSiteChannel (n q degree : ℕ) (site : Fin n) (ns : List (Fin n))
    (hns : ns.Nodup) (hsite : site ∉ ns) (hdegree : ns.length ≤ degree) :
    QuantumChannel (2 ^ compilerQubits n q degree) (2 ^ compilerQubits n q degree) :=
  siteErasedChannel (siteWire n q degree site) (siteWire_injective n q degree site)
    (ns.map (siteHigh n q degree)) (siteWork n q degree)
    (compiler_site_layout n q degree site ns hns hsite hdegree).1
    (compiler_site_layout n q degree site ns hns hsite hdegree).2.1

/-- Raw ket/bra may have different neighbours and free/blocked contexts. Only
initial work cleanliness and the actual neighbour predicate are input premises.
The actual word computes/uncomputes the flag and measures/resets all environment
bits; the result retains shared environment Kraus labels and all spectators. -/
theorem compiler_site_matrixUnit (n q degree : ℕ) (site : Fin n) (ns : List (Fin n))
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
      ∑ r : Fin 8, labelPair (siteKrausColumn wire outside a r) (siteKrausColumn wire outside' b r) := by
  have hl := compiler_site_layout n q degree site ns hns hsite hdegree
  exact siteErasedChannel_matrixUnit _ (siteWire_injective n q degree site) _ _ hl.1 hl.2.1
    hl.2.2.1 hl.2.2.2 outside outside' hc hc' a b ha hb

/-- Full actual site execution, including environment measurements and paid
resets. Degree six is a local bound; old/fresh labels and iteration are separate. -/
theorem compiler_site_paths (n q degree : ℕ) (site : Fin n) (ns : List (Fin n))
    (hdegree : ns.length ≤ degree) (hmax : degree ≤ 6) :
    ∀ ψ t, t ∈ observedTraces 1 (compilerSiteProgram n q degree site ns) ψ →
      t.queries = 0 ∧ t.gates ≤ 1720 ∧ t.measurements ≤ 3 := by
  have hb := compiler_site_gate_bound n q degree site ns hdegree hmax
  rw [(finiteCodeCircuit_counts _ _).2] at hb
  intro ψ t ht
  obtain ⟨hq, hg, hm⟩ := labelPrependErase_paths (compilerSiteWord n q degree site ns)
    (siteEnvironment (siteWire n q degree site)) true ψ t ht
  simp only [siteEnvironment, List.length_cons, List.length_nil] at hg hm
  exact ⟨hq, by omega, hm⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
