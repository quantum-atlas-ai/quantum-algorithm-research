import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeMappedVisits
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeTimedProviderStep
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeProviderWordBound

/-! The same original-position Suzuki visits determine the rational requests
and the actual flattened finite physical provider word. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical BigOperators Matrix.Norms.L2Operator

def finiteProviderTime {m : ℕ} (k r : ℕ) (c t eta : ℚ) (v : SuzukiVisit m) : ℚ :=
  let P := requestTimeBits c eta
  roundedSuzukiTime v.path (requestTimeWorkBits k P r t) t r P

def finitePhysicalWord {V : Type} [Fintype V] [DecidableEq V]
    (labels : List (PhysicalLabel V)) (k r : ℕ) (c t eta : ℚ)
    (one : V → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : V × V → ℚ → List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) :
    List (Matrix (V → Fin 2) (V → Fin 2) ℂ) :=
  providedVisitWord labels k r (finiteProviderTime k r c t eta)
    (physicalProviderWord one pair)

theorem finiteProviderTime_neg {m : ℕ} (k r : ℕ) (c t eta : ℚ) (v : SuzukiVisit m) :
    finiteProviderTime k r c (-t) eta v = -finiteProviderTime k r c t eta v := by
  dsimp only [finiteProviderTime]
  have hw : requestTimeWorkBits k (requestTimeBits c eta) r (-t) =
      requestTimeWorkBits k (requestTimeBits c eta) r t := by
    simp only [requestTimeWorkBits,abs_neg]
  rw [hw,roundedSuzukiTime_neg]

theorem finiteProviderTime_zero {m : ℕ} (k r : ℕ) (c eta : ℚ) (v : SuzukiVisit m) :
    finiteProviderTime k r c 0 eta v = 0 := by
  exact roundedSuzukiTime_zero _ _ _ _

theorem finitePhysicalWord_empty {V : Type} [Fintype V] [DecidableEq V]
    (labels : List (PhysicalLabel V)) (k r : ℕ) (c t eta : ℚ)
    (one : V → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : V × V → ℚ → List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (h : labels.length=0 ∨ r=0) : finitePhysicalWord labels k r c t eta one pair=[] := by
  simp only [finitePhysicalWord,providedVisitWord,originalVisits_empty _ _ _ h,List.flatMap_nil]

theorem finitePhysicalWord_time_zero {V : Type} [Fintype V] [DecidableEq V]
    (labels : List (PhysicalLabel V)) (k r : ℕ) (c eta : ℚ)
    (one : V → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : V × V → ℚ → List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) :
    finitePhysicalWord labels k r c 0 eta one pair=[] := by
  simp only [finitePhysicalWord,providedVisitWord,finiteProviderTime_zero,
    physicalProviderWord_zero,List.flatMap_eq_nil_iff]
  intro v hv
  trivial

/-- All rounding and local approximation errors telescope through the same
retained original positions, without a whole-word error input. -/
theorem finitePhysicalWord_spec {V : Type} [Fintype V] [DecidableEq V]
    (labels : List (PhysicalLabel V)) (k r : ℕ) (c t eta : ℚ) (hc : 0 ≤ c) (heta : 0 < eta)
    (A : V → Matrix (Fin 2) (Fin 2) ℂ)
    (B : V × V → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : V → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : V × V → ℚ → List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (hprovider : ∀ lab ∈ labels, PhysicalProviderContract A B one pair lab ((eta : ℝ)/2))
    (hnorm : ∀ lab ∈ labels, ‖physicalLabelGenerator A B lab‖ ≤ (c : ℝ)) :
    (finitePhysicalWord labels k r c t eta one pair).prod ∈ Matrix.unitaryGroup (V → Fin 2) ℂ ∧
      ‖(finitePhysicalWord labels k r c t eta one pair).prod-
        (recursiveSuzukiWord (labels.map (physicalLabelGenerator A B)) k (t : ℝ) r).prod‖ ≤
          (r*(2*labels.length*5^k) : ℕ)*(13*(eta : ℝ)/16) := by
  have hs (v : SuzukiVisit labels.length) (hv : v ∈ originalVisits labels.length k r) :=
    timed_physicalProviderWord_spec A B one pair (labels.get v.origin) v k
      (originalVisits_path_length _ _ _ v hv) r t c eta heta hc
      (hprovider _ (List.get_mem _ _)) (hnorm _ (List.get_mem _ _))
  refine ⟨providedVisitWord_unitary labels k r (finiteProviderTime k r c t eta)
    (physicalProviderWord one pair) (fun v hv => (hs v hv).1),?_⟩
  have he := providedVisitWord_error_count labels k (t : ℝ) r
    (finiteProviderTime k r c t eta) (physicalProviderWord one pair)
    (physicalLabelGenerator A B) (13*(eta : ℝ)/16)
    (fun v hv => (hs v hv).1)
    (fun v _ => physicalLabel_exp_unitary A B one pair (labels.get v.origin)
      ((eta : ℝ)/2) (hprovider _ (List.get_mem _ _)) (visitTime (t : ℝ) r v))
    (fun v hv => (hs v hv).2)
  rw [originalVisits_mapped_word] at he
  exact he

#print axioms finiteProviderTime
#print axioms finitePhysicalWord
#print axioms finiteProviderTime_neg
#print axioms finiteProviderTime_zero
#print axioms finitePhysicalWord_empty
#print axioms finitePhysicalWord_time_zero
#print axioms finitePhysicalWord_spec
end TrotterLongRangeResearch
