import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeProvider
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeProviderWordBound
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeVisitCharges

/-! One actual chronological native instruction list realizes the original
provider-visit word. Its charge includes every retained route, even at zero
time, in addition to the local finite-provider instruction lengths. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {d L : ℕ}

def nativeProvidedVisitWord (labels : List (PhysicalLabel (LatticeSite d L))) (k r : ℕ)
    (q : SuzukiVisit labels.length → ℚ)
    (one : LatticeSite d L → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite d L × LatticeSite d L → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) :
    List (RoutedNativeGate (LatticeSite d L)) :=
  (chronologicalVisits labels.length k r).flatMap
    (fun v => nativePhysicalProviderWord one pair (labels.get v.origin) (q v))

theorem nativeProvidedVisitWord_operation
    (labels : List (PhysicalLabel (LatticeSite d L))) (k r : ℕ)
    (q : SuzukiVisit labels.length → ℚ)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : LatticeSite d L → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite d L × LatticeSite d L → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (eta : ℝ) (h : ∀ lab ∈ labels, PhysicalProviderContract A B one pair lab eta) :
    operation nativeMatrix (nativeProvidedVisitWord labels k r q one pair)=
      (providedVisitWord labels k r q (physicalProviderWord one pair)).prod := by
  rw [nativeProvidedVisitWord,chronological_operation_flatMap,operation_eq_prod,
    chronologicalVisits,List.reverse_reverse,providedVisitWord_prod]
  apply congrArg List.prod
  apply List.map_congr_left
  intro v _
  exact nativePhysicalProviderWord_operation A B one pair _ eta
    (h _ (List.get_mem labels v.origin)) (q v)

theorem nativeProvidedVisitWord_factors_unitary
    (labels : List (PhysicalLabel (LatticeSite d L))) (k r : ℕ)
    (q : SuzukiVisit labels.length → ℚ)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : LatticeSite d L → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite d L × LatticeSite d L → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (eta : ℝ) (h : ∀ lab ∈ labels, PhysicalProviderContract A B one pair lab eta) :
    ∀ g ∈ nativeProvidedVisitWord labels k r q one pair,
      nativeMatrix g ∈ Matrix.unitaryGroup (LatticeSite d L → Fin 2) ℂ := by
  intro g hg
  obtain ⟨v,_,hgv⟩ := List.mem_flatMap.mp hg
  exact nativePhysicalProviderWord_factors_unitary A B one pair _ eta
    (h _ (List.get_mem labels v.origin)) (q v) g hgv

theorem nativeProvidedVisitWord_adjacent
    (labels : List (PhysicalLabel (LatticeSite d L))) (k r : ℕ)
    (q : SuzukiVisit labels.length → ℚ)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : LatticeSite d L → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite d L × LatticeSite d L → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (eta : ℝ) (h : ∀ lab ∈ labels, PhysicalProviderContract A B one pair lab eta) :
    ∀ g ∈ nativeProvidedVisitWord labels k r q one pair, nativeAdjacent g := by
  intro g hg
  obtain ⟨v,_,hgv⟩ := List.mem_flatMap.mp hg
  exact nativePhysicalProviderWord_adjacent A B one pair _ eta
    (h _ (List.get_mem labels v.origin)) (q v) g hgv

theorem nativeProvidedVisitWord_unitary
    (labels : List (PhysicalLabel (LatticeSite d L))) (k r : ℕ)
    (q : SuzukiVisit labels.length → ℚ)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : LatticeSite d L → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite d L × LatticeSite d L → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (eta : ℝ) (h : ∀ lab ∈ labels, PhysicalProviderContract A B one pair lab eta) :
    operation nativeMatrix (nativeProvidedVisitWord labels k r q one pair) ∈
      Matrix.unitaryGroup (LatticeSite d L → Fin 2) ℂ :=
  operation_unitary nativeMatrix _ (nativeProvidedVisitWord_factors_unitary labels k r q A B one pair eta h)

theorem nativeProvidedVisitWord_length
    (labels : List (PhysicalLabel (LatticeSite d L))) (k r : ℕ)
    (q : SuzukiVisit labels.length → ℚ)
    (one : LatticeSite d L → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite d L × LatticeSite d L → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) :
    (nativeProvidedVisitWord labels k r q one pair).length=
      (providedVisitWord labels k r q (physicalProviderWord one pair)).length+
        ((originalVisits labels.length k r).map
          (fun v => nativeRoutingCharge (labels.get v.origin))).sum := by
  have hadd (xs : List (SuzukiVisit labels.length)) :
      (xs.map (fun v => (physicalProviderWord one pair (labels.get v.origin) (q v)).length+
        nativeRoutingCharge (labels.get v.origin))).sum=
      (xs.map (fun v => (physicalProviderWord one pair (labels.get v.origin) (q v)).length)).sum+
        (xs.map (fun v => nativeRoutingCharge (labels.get v.origin))).sum := by
    induction xs with
    | nil => rfl
    | cons v xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  rw [nativeProvidedVisitWord,List.length_flatMap]
  simp_rw [nativePhysicalProviderWord_length]
  rw [hadd]
  simp only [chronologicalVisits,List.map_reverse,List.sum_reverse,providedVisitWord_length]

theorem nativeRoutingCharge_eq_visitCost (lab : PhysicalLabel (LatticeSite d L)) :
    nativeRoutingCharge lab=6*latticeLabelRouteCost lab := by cases lab <;> rfl

theorem nativeRoutingCharge_lattice_sum (d L R k r : ℕ) :
    ((originalVisits (latticeSourceSeq d L R).length k r).map
      (fun v => nativeRoutingCharge ((latticeSourceSeq d L R).get v.origin))).sum=
        latticeCXVisitCharge d L R k r := by
  simp only [nativeRoutingCharge_eq_visitCost,latticeCXVisitCharge]

theorem nativeProvidedVisitWord_lattice_length (d L R k r : ℕ)
    (q : SuzukiVisit (latticeSourceSeq d L R).length → ℚ)
    (one : LatticeSite d L → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite d L × LatticeSite d L → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) :
    (nativeProvidedVisitWord (latticeSourceSeq d L R) k r q one pair).length=
      (providedVisitWord (latticeSourceSeq d L R) k r q (physicalProviderWord one pair)).length+
        12*pairRoutingSum d L R*5^k*r := by
  rw [nativeProvidedVisitWord_length,nativeRoutingCharge_lattice_sum,latticeCXVisitCharge_eq]

#print axioms nativeProvidedVisitWord
#print axioms nativeProvidedVisitWord_operation
#print axioms nativeProvidedVisitWord_factors_unitary
#print axioms nativeProvidedVisitWord_adjacent
#print axioms nativeProvidedVisitWord_unitary
#print axioms nativeProvidedVisitWord_length
#print axioms nativeRoutingCharge_eq_visitCost
#print axioms nativeRoutingCharge_lattice_sum
#print axioms nativeProvidedVisitWord_lattice_length
end TrotterLongRangeResearch
