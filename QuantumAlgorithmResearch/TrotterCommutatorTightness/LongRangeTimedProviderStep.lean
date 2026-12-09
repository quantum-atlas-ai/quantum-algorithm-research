import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangePhysicalProviderStep
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeDyadicTimeRounding
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeRequestPrecision
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeVisitLabels
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.NonquadraticExponentialStability

/-! One actual source-position visit consumes the executed time enclosure,
literal odd rounding and the local positive-time provider contract. The only
matrix norm input is the source generator norm; skewness follows from the
local Hermitian matrix stored in that same contract. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {V : Type} [Fintype V] [DecidableEq V]

theorem physicalLabelGenerator_skew
    (A : V → Matrix (Fin 2) (Fin 2) ℂ)
    (B : V × V → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : V → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : V × V → ℚ → List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (lab : PhysicalLabel V) (eta : ℝ) (h : PhysicalProviderContract A B one pair lab eta) :
    (physicalLabelGenerator A B lab)ᴴ = -physicalLabelGenerator A B lab := by
  cases lab with
  | inl v => exact (onsiteHamiltonianSource_spec v (A v) h.1).2.2.1
  | inr e => exact (pairHamiltonianSource_spec e.1 e.2 h.1 (B e) h.2.1).2.2.1

theorem physicalLabel_exp_unitary
    (A : V → Matrix (Fin 2) (Fin 2) ℂ)
    (B : V × V → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : V → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : V × V → ℚ → List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (lab : PhysicalLabel V) (eta : ℝ) (h : PhysicalProviderContract A B one pair lab eta)
    (t : ℝ) : NormedSpace.exp (t • physicalLabelGenerator A B lab) ∈
      Matrix.unitaryGroup (V → Fin 2) ℂ :=
  general_trotter_exp_unitary _ t (physicalLabelGenerator_skew A B one pair lab eta h)

private theorem skew_exp_time_bound {I : Type} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℂ) (hH : Hᴴ = -H) (s t : ℝ) :
    ‖NormedSpace.exp (s • H)-NormedSpace.exp (t • H)‖ ≤ |s-t| * ‖H‖ := by
  have hs : (s • H)ᴴ = -(s • H) := by simp [Matrix.conjTranspose_smul,hH]
  have ht : (t • H)ᴴ = -(t • H) := by simp [Matrix.conjTranspose_smul,hH]
  have h := TrotterNonquadraticResearch.skew_exp_lipschitz (s • H) (t • H) 1 hs ht
  simpa only [one_smul,abs_one,one_mul,← sub_smul,norm_smul,Real.norm_eq_abs] using h

/-- The actual physical provider word is compared at a different real time;
no global exponential identity or skew certificate is a caller assumption. -/
theorem physicalProviderWord_time_perturbation
    (A : V → Matrix (Fin 2) (Fin 2) ℂ)
    (B : V × V → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : V → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : V × V → ℚ → List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (lab : PhysicalLabel V) (eta : ℝ) (heta : 0 ≤ eta)
    (h : PhysicalProviderContract A B one pair lab eta) (q : ℚ) (theta : ℝ) :
    (physicalProviderWord one pair lab q).prod ∈ Matrix.unitaryGroup (V → Fin 2) ℂ ∧
      ‖(physicalProviderWord one pair lab q).prod-
        NormedSpace.exp (theta • physicalLabelGenerator A B lab)‖ ≤
          eta+|(q : ℝ)-theta| * ‖physicalLabelGenerator A B lab‖ := by
  have hs := physicalProviderWord_spec A B one pair lab eta heta h q
  have ht := skew_exp_time_bound (physicalLabelGenerator A B lab)
    (physicalLabelGenerator_skew A B one pair lab eta h) (q : ℝ) theta
  refine ⟨hs.1,?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (NormedSpace.exp ((q : ℝ) • physicalLabelGenerator A B lab)) _).trans
      (add_le_add hs.2 ht)

/-- Automatic request/work bits and a half-eta local provider pay at most
13/16 eta for each original visit, at either sign of time and also at r=0. -/
theorem timed_physicalProviderWord_spec {m : ℕ}
    (A : V → Matrix (Fin 2) (Fin 2) ℂ)
    (B : V × V → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : V → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : V × V → ℚ → List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (lab : PhysicalLabel V) (v : SuzukiVisit m) (k : ℕ) (hlen : v.path.length=k)
    (r : ℕ) (t c eta : ℚ) (heta : 0 < eta) (hc : 0 ≤ c)
    (h : PhysicalProviderContract A B one pair lab ((eta : ℝ)/2))
    (hnorm : ‖physicalLabelGenerator A B lab‖ ≤ (c : ℝ)) :
    let P := requestTimeBits c eta
    let work := requestTimeWorkBits k P r t
    let q := roundedSuzukiTime v.path work t r P
    (physicalProviderWord one pair lab q).prod ∈ Matrix.unitaryGroup (V → Fin 2) ℂ ∧
      ‖(physicalProviderWord one pair lab q).prod-
        NormedSpace.exp ((visitTime (t : ℝ) r v) • physicalLabelGenerator A B lab)‖ ≤
          13*(eta : ℝ)/16 := by
  let P := requestTimeBits c eta
  let work := requestTimeWorkBits k P r t
  let q := roundedSuzukiTime v.path work t r P
  have hetaR : 0 < (eta : ℝ) := by exact_mod_cast heta
  have hprec : (|t/(2*r)| * (v.path.length : ℚ))*
      Qatlib.Foundations.IntervalArith.IntervalOps.unit work ≤
        Qatlib.Foundations.IntervalArith.IntervalOps.unit P/4 := by
    simpa only [hlen] using requestTimeWorkBits_safe k P r t
  have hround := roundedSuzukiTime_error v.path work t r P hprec
  have htime : |(q : ℝ)-visitTime (t : ℝ) r v| ≤
      (5/8 : ℝ)*(Qatlib.Foundations.IntervalArith.IntervalOps.unit P : ℝ) := by
    simpa only [q,visitTime,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast] using hround
  have hallow : (c : ℝ)*(5/8 : ℝ)*(Qatlib.Foundations.IntervalArith.IntervalOps.unit P : ℝ)+
      (eta : ℝ)/2 ≤ 13*(eta : ℝ)/16 := by
    have hQ := request_implementation_allowance c eta heta
    have hR := (Rat.cast_le (K := ℝ)).2 hQ
    push_cast at hR
    exact hR
  have hs := physicalProviderWord_time_perturbation A B one pair lab ((eta : ℝ)/2)
    (by positivity) h q (visitTime (t : ℝ) r v)
  refine ⟨hs.1,hs.2.trans ?_⟩
  have hcR : 0 ≤ (c : ℝ) := by exact_mod_cast hc
  have htimeNorm : |(q : ℝ)-visitTime (t : ℝ) r v| * ‖physicalLabelGenerator A B lab‖ ≤
      ((5/8 : ℝ)*(Qatlib.Foundations.IntervalArith.IntervalOps.unit P : ℝ))*(c : ℝ) :=
    (mul_le_mul_of_nonneg_left hnorm (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right htime hcR)
  linarith

#print axioms physicalLabelGenerator_skew
#print axioms physicalLabel_exp_unitary
#print axioms physicalProviderWord_time_perturbation
#print axioms timed_physicalProviderWord_spec
end TrotterLongRangeResearch
