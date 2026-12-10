import Qatlib.Concepts.MpsAdaptation.MpsTransfer.UnitaryMoments
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeVisitLabels
import Qatlib.Foundations.OperatorErrors.OperatorError

/-! Finite local words are concatenated in the exact original visit order.
The whole-word bound consumes only per-visit full operator error and local
product unitarity; repeated source positions retain their multiplicity. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {S I : Type} [Fintype I] [DecidableEq I]

def providedVisitWord (labels : List S) (k r : ℕ)
    (q : SuzukiVisit labels.length → ℚ)
    (provider : S → ℚ → List (Matrix I I ℂ)) : List (Matrix I I ℂ) :=
  (originalVisits labels.length k r).flatMap (fun v => provider (labels.get v.origin) (q v))

theorem providedVisitWord_prod (labels : List S) (k r : ℕ)
    (q : SuzukiVisit labels.length → ℚ)
    (provider : S → ℚ → List (Matrix I I ℂ)) :
    (providedVisitWord labels k r q provider).prod=
      ((originalVisits labels.length k r).map
        (fun v => (provider (labels.get v.origin) (q v)).prod)).prod := by
  have h (xs : List (SuzukiVisit labels.length)) :
      (xs.flatMap (fun v => provider (labels.get v.origin) (q v))).prod=
        (xs.map (fun v => (provider (labels.get v.origin) (q v)).prod)).prod := by
    induction xs with
    | nil => rfl
    | cons v xs ih =>
      simp only [List.flatMap_cons,List.prod_append,List.map_cons,List.prod_cons,ih]
  exact h _

omit [Fintype I] [DecidableEq I] in
theorem providedVisitWord_length (labels : List S) (k r : ℕ)
    (q : SuzukiVisit labels.length → ℚ)
    (provider : S → ℚ → List (Matrix I I ℂ)) :
    (providedVisitWord labels k r q provider).length=
      ((originalVisits labels.length k r).map
        (fun v => (provider (labels.get v.origin) (q v)).length)).sum := by
  exact List.length_flatMap

theorem providedVisitWord_unitary (labels : List S) (k r : ℕ)
    (q : SuzukiVisit labels.length → ℚ)
    (provider : S → ℚ → List (Matrix I I ℂ))
    (hprovider : ∀ v ∈ originalVisits labels.length k r,
      (provider (labels.get v.origin) (q v)).prod ∈ Matrix.unitaryGroup I ℂ) :
    (providedVisitWord labels k r q provider).prod ∈ Matrix.unitaryGroup I ℂ := by
  rw [providedVisitWord_prod]
  apply (Matrix.unitaryGroup I ℂ).list_prod_mem
  intro U hU
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hU
  exact hprovider v hv

/-- Uniform local accuracy telescopes through the actual concatenated word.
The statement remains valid for empty registers and empty execution lists. -/
theorem providedVisitWord_error (labels : List S) (k : ℕ) (t : ℝ) (r : ℕ)
    (q : SuzukiVisit labels.length → ℚ)
    (provider : S → ℚ → List (Matrix I I ℂ)) (generator : S → Matrix I I ℂ) (e : ℝ)
    (hprovider : ∀ v ∈ originalVisits labels.length k r,
      (provider (labels.get v.origin) (q v)).prod ∈ Matrix.unitaryGroup I ℂ)
    (hexact : ∀ v ∈ originalVisits labels.length k r,
      NormedSpace.exp ((visitTime t r v) • generator (labels.get v.origin)) ∈ Matrix.unitaryGroup I ℂ)
    (herr : ∀ v ∈ originalVisits labels.length k r,
      ‖(provider (labels.get v.origin) (q v)).prod-
        NormedSpace.exp ((visitTime t r v) • generator (labels.get v.origin))‖ ≤ e) :
    ‖(providedVisitWord labels k r q provider).prod-
      ((originalVisits labels.length k r).map
        (fun v => NormedSpace.exp ((visitTime t r v) • generator (labels.get v.origin)))).prod‖ ≤
      ((originalVisits labels.length k r).length : ℝ)*e := by
  rw [providedVisitWord_prod]
  exact l2_norm_list_map_prod_sub_prod_le_of_le (originalVisits labels.length k r)
    (fun v => (provider (labels.get v.origin) (q v)).prod)
    (fun v => NormedSpace.exp ((visitTime t r v) • generator (labels.get v.origin))) e
    (fun v hv => l2_norm_unitary_le_one (hprovider v hv))
    (fun v hv => l2_norm_unitary_le_one (hexact v hv)) herr

theorem providedVisitWord_error_count (labels : List S) (k : ℕ) (t : ℝ) (r : ℕ)
    (q : SuzukiVisit labels.length → ℚ)
    (provider : S → ℚ → List (Matrix I I ℂ)) (generator : S → Matrix I I ℂ) (e : ℝ)
    (hprovider : ∀ v ∈ originalVisits labels.length k r,
      (provider (labels.get v.origin) (q v)).prod ∈ Matrix.unitaryGroup I ℂ)
    (hexact : ∀ v ∈ originalVisits labels.length k r,
      NormedSpace.exp ((visitTime t r v) • generator (labels.get v.origin)) ∈ Matrix.unitaryGroup I ℂ)
    (herr : ∀ v ∈ originalVisits labels.length k r,
      ‖(provider (labels.get v.origin) (q v)).prod-
        NormedSpace.exp ((visitTime t r v) • generator (labels.get v.origin))‖ ≤ e) :
    ‖(providedVisitWord labels k r q provider).prod-
      ((originalVisits labels.length k r).map
        (fun v => NormedSpace.exp ((visitTime t r v) • generator (labels.get v.origin)))).prod‖ ≤
      (r*(2*labels.length*5^k) : ℕ)*e := by
  have h := providedVisitWord_error labels k t r q provider generator e hprovider hexact herr
  rw [originalVisits_length] at h
  exact h

#print axioms providedVisitWord
#print axioms providedVisitWord_prod
#print axioms providedVisitWord_length
#print axioms providedVisitWord_unitary
#print axioms providedVisitWord_error
#print axioms providedVisitWord_error_count
end TrotterLongRangeResearch
