import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeVisitLabels
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeRoutingCounts
import Qatlib.Concepts.FiniteLattice.ManhattanPaths.LongRangeManhattanPath

/-! Charges are read from the retained source-position metadata, independently
of matrix values. Zero matrices and repeated recursive visits remain charged.
Local finite-provider word lengths are a separate paid contribution. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeL1Distance)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical BigOperators

private theorem stageVisits_weight_sum (m k : ℕ) (weight : Fin m → ℕ) :
    ((stageVisits m k).map (fun v => weight v.origin)).sum=2*5^k*(∑ i, weight i) := by
  induction k with
  | zero =>
    have hs : ((List.finRange m).map weight).sum=∑ i, weight i := by
      rw [← List.ofFn_eq_map,List.sum_ofFn]
    simp only [stageVisits,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      List.map_reverse,List.sum_reverse,pow_zero,mul_one]
    rw [hs]
    ring
  | succ k ih =>
    have hfive : List.finRange 5=[0,1,2,3,4] := by decide
    simp only [stageVisits,hfive,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.map_append,List.sum_append,List.map_map,Function.comp_def,prependVisit,ih,pow_succ]
    ring

/-- Every original source position is visited twice in each of the 5^k blocks
of every segment. This is a metadata identity, with no matrix assumptions. -/
theorem originalVisits_weight_sum (m k r : ℕ) (weight : Fin m → ℕ) :
    ((originalVisits m k r).map (fun v => weight v.origin)).sum=
      r*(2*5^k)*(∑ i, weight i) := by
  rw [originalVisits_eq_raw_repeat,List.map_flatten,List.map_replicate,List.sum_flatten]
  simp only [List.map_replicate,List.sum_replicate,nsmul_eq_mul]
  rw [stageVisits_weight_sum]
  norm_cast
  ring

theorem chronologicalVisits_weight_sum (m k r : ℕ) (weight : Fin m → ℕ) :
    ((chronologicalVisits m k r).map (fun v => weight v.origin)).sum=
      r*(2*5^k)*(∑ i, weight i) := by
  rw [chronologicalVisits,List.map_reverse,List.sum_reverse,originalVisits_weight_sum]

private theorem nat_position_sum {α : Type} (xs : List α) (weight : α → ℕ) :
    (∑ i : Fin xs.length, weight (xs.get i))=(xs.map weight).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn (weight ∘ xs.get)).sum=_
  rw [← List.map_ofFn,List.ofFn_get]

def latticeLabelRouteCost {d L : ℕ} :
    (LatticeSite d L ⊕ (LatticeSite d L × LatticeSite d L)) → ℕ
  | .inl _ => 0
  | .inr e => latticeL1Distance e.1 e.2-1

theorem latticeL1Distance_eq_manhattan {d L : ℕ} (x y : LatticeSite d L) :
    latticeL1Distance x y=latticeManhattan x y := rfl

theorem latticeSourceSeq_route_sum (d L R : ℕ) :
    ((latticeSourceSeq d L R).map latticeLabelRouteCost).sum=pairRoutingSum d L R := by
  simp only [latticeSourceSeq,List.map_append,List.sum_append,List.map_map,Function.comp_def,
    latticeLabelRouteCost,List.sum_map_zero,zero_add,latticeL1Distance_eq_manhattan,pairRoutingSum]

def latticeRouteVisitCharge (d L R k r : ℕ) : ℕ :=
  ((originalVisits (latticeSourceSeq d L R).length k r).map
    (fun v => latticeLabelRouteCost ((latticeSourceSeq d L R).get v.origin))).sum

theorem latticeRouteVisitCharge_eq (d L R k r : ℕ) :
    latticeRouteVisitCharge d L R k r=2*5^k*r*pairRoutingSum d L R := by
  rw [latticeRouteVisitCharge,originalVisits_weight_sum _ k r
    (fun i => latticeLabelRouteCost ((latticeSourceSeq d L R).get i)),
    nat_position_sum,latticeSourceSeq_route_sum]
  ring

def latticeCXVisitCharge (d L R k r : ℕ) : ℕ :=
  ((originalVisits (latticeSourceSeq d L R).length k r).map
    (fun v => 6*latticeLabelRouteCost ((latticeSourceSeq d L R).get v.origin))).sum

theorem latticeCXVisitCharge_eq (d L R k r : ℕ) :
    latticeCXVisitCharge d L R k r=12*pairRoutingSum d L R*5^k*r := by
  rw [latticeCXVisitCharge,originalVisits_weight_sum _ k r
    (fun i => 6*latticeLabelRouteCost ((latticeSourceSeq d L R).get i)),
    ← Finset.mul_sum,nat_position_sum,latticeSourceSeq_route_sum]
  ring

theorem latticeCXVisitCharge_matches_original_charge (d L R k r : ℕ)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    latticeCXVisitCharge d L R k r=actualRoutingCXCharge d L R A B k r := by
  rw [latticeCXVisitCharge_eq,actualRoutingCXCharge_eq]

theorem latticeCXVisitCharge_closed (d L R k r : ℕ) (hR : R ≤ L-1) :
    latticeCXVisitCharge d L R k r=
      12*(d*routingAxisMoment L R*(L*(2*R+1)-R*(R+1))^(d-1)-
        ((L*(2*R+1)-R*(R+1))^d-L^d)/2)*5^k*r := by
  rw [latticeCXVisitCharge_eq,pairRoutingSum_formula d L R hR]

#print axioms originalVisits_weight_sum
#print axioms chronologicalVisits_weight_sum
#print axioms latticeLabelRouteCost
#print axioms latticeL1Distance_eq_manhattan
#print axioms latticeSourceSeq_route_sum
#print axioms latticeRouteVisitCharge
#print axioms latticeRouteVisitCharge_eq
#print axioms latticeCXVisitCharge
#print axioms latticeCXVisitCharge_eq
#print axioms latticeCXVisitCharge_matches_original_charge
#print axioms latticeCXVisitCharge_closed
end TrotterLongRangeResearch
