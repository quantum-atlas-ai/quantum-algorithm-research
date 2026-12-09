import Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.RecursiveSuzukiConsumers
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeVisitLabels

/-! Original-position visits over an arbitrary source-label list. Only the
index type is transported when labels are mapped to physical generators. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical BigOperators Matrix.Norms.L2Operator

private def castVisit {m n : ℕ} (h : m=n) (v : SuzukiVisit m) : SuzukiVisit n :=
  ⟨v.path,v.backwardHalf,Fin.cast h v.origin⟩

private theorem originalVisits_cast {m n : ℕ} (h : m=n) (k r : ℕ) :
    (originalVisits m k r).map (castVisit h) = originalVisits n k r := by
  cases h
  change (originalVisits m k r).map id = originalVisits m k r
  exact List.map_id _

/-- Labels keep their original positions, including repeated matrix values. -/
theorem originalVisits_mapped_word {S I : Type} [Fintype I] [DecidableEq I]
    (labels : List S) (generator : S → Matrix I I ℂ) (k r : ℕ) (t : ℝ) :
    ((originalVisits labels.length k r).map (fun v =>
      NormedSpace.exp (visitTime t r v • generator (labels.get v.origin)))) =
      recursiveSuzukiWord (labels.map generator) k t r := by
  have hlen : (labels.map generator).length = labels.length := List.length_map _
  have hget (i : Fin (labels.map generator).length) :
      (labels.map generator).get i = generator (labels.get (Fin.cast hlen i)) := by
    simp only [List.get_eq_getElem,List.getElem_map,Fin.val_cast]
  calc
    _ = (originalVisits (labels.map generator).length k r).map (fun v =>
        NormedSpace.exp (visitTime t r v • (labels.map generator).get v.origin)) := by
      rw [← originalVisits_cast hlen k r,List.map_map]
      apply List.map_congr_left
      intro v _
      simp only [Function.comp_def,castVisit,visitTime,hget]
    _ = _ := originalVisits_word (labels.map generator) k t r

#print axioms originalVisits_mapped_word
end TrotterLongRangeResearch
