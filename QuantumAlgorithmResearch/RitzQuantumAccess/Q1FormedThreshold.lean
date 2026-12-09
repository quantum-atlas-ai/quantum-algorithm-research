import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FormedThresholdData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1AllFormedQuotient
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGThreshold
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SignedThreshold
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGBilinearQuotientData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGCoarseBranchData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGThresholdData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# Actual formed Ritz words satisfy the original comparison normalization

The bit equality is proved from the executed forming graph and the established
entry bound. Arithmetic and comparison are charged separately here; a physical
combined global-register circuit is a subsequent obligation.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
set_option autoImplicit false
attribute [local irreducible] q1AngleRetainedAllRitzCorrectionScan q1AngleAllRitzCorrectionScan

theorem q1_formed_threshold_word (n w b d : ℕ) (x : Reg (booleanWordCoarseInputWidth n w))
    (hz : -(18*(2:ℤ)^b) ≤ booleanWordCoarseValue n w b d x ∧
      booleanWordCoarseValue n w b d x ≤ 18*(2:ℤ)^b) :
    booleanWordThresholdResult n w b d x = q1SignedThresholdWord b (booleanWordCoarseValue n w b d x) := by
  have hlo := (q1_signed_threshold_word b (booleanWordCoarseValue n w b d x) hz).1
  rw [q1_signed_threshold_value] at hlo
  apply (bitVecEquiv (b+6)).injective
  apply Fin.ext
  rw [boolean_word_threshold_value]
  simp only [q1SignedThresholdWord,Equiv.apply_symm_apply,Fin.val_mk,q1_signed_threshold_value]
  congr 1
  apply Int.natCast_inj.mp
  rw [Int.natAbs_of_nonneg hlo,Int.toNat_of_nonneg hlo]

theorem q1_all_retained_threshold_word (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    q1AllFormedThresholdWord N j l B d b i k =
      q1SignedThresholdWord b ((q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k) := by
  have hv := (q1_all_retained_formed_quotient_kernel N j l B d b i k).1
  have hz := (q1_angle_retained_pipeline N j l B d b i k).2.1 i k
  have hc : booleanWordCoarseValue N.size (q1AngleFormingWidth N B d) b d
      (q1AllFormedQuotientInput N j l B d i k) =
      (q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k := hv
  have hb : -(18*(2:ℤ)^b) ≤ booleanWordCoarseValue N.size (q1AngleFormingWidth N B d) b d
      (q1AllFormedQuotientInput N j l B d i k) ∧
      booleanWordCoarseValue N.size (q1AngleFormingWidth N B d) b d
      (q1AllFormedQuotientInput N j l B d i k) ≤ 18*(2:ℤ)^b := by rw [hc]; exact hz
  rw [q1AllFormedThresholdWord,q1_formed_threshold_word _ _ _ _ _ hb,hc]

theorem q1_all_retained_threshold_kernel (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    let w := q1AngleFormingWidth N B d
    let V := booleanWordBilinearQuotientWidth w b d
    let C := q1AngleRetainedAllRitzCorrectionScan N j l B d b
    let t := q1AllFormedThresholdWord N j l B d b i k
    let p := booleanWordThresholdProgram N.size w b d
    let gs := booleanDAGSteps p.graph p.output
    q1ComparisonValue (b+6) t = (C.entries i k : ℝ)/(32*(2:ℝ)^b) ∧
      ((q1ComparisonFrame (b+6))ᴴ *
        reflectionProgramMatrix (q1ComparisonMeanSteps (b+6)) *
        q1ComparisonFrame (b+6)) t t = (((C.entries i k : ℝ)/(32*(2:ℝ)^b) : ℝ) : ℂ) ∧
      reflectionLegal gs ∧
      gs.length ≤ 1200*V^2+2040*V+7260*w^2+27000*w+180*N.size+b+22476 ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) = gs.length ∧
      booleanWordCoarseInputWidth N.size w+p.nodes+(b+6) ≤
        40*V^2+68*V+242*w^2+916*w+8*N.size+b+775 ∧
      (q1ComparisonMeanSteps (b+6)).length = 16*(b+6)^2+28*(b+6)+1 ∧
      QueryCount (reflectionCompile (q1ComparisonMeanSteps (b+6))) = 0 := by
  dsimp only
  have hz := (q1_angle_retained_pipeline N j l B d b i k).2.1 i k
  have hm := q1_signed_threshold_mean b ((q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k) hz
  have hr := boolean_word_threshold_resources N.size (q1AngleFormingWidth N B d) b d
  have hmean := q1_comparison_mean_resources (b+6)
  refine ⟨?_,?_,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2,hmean.2.1,hmean.2.2.1⟩
  · rw [q1_all_retained_threshold_word]
    exact hm.1
  · rw [q1_all_retained_threshold_word]
    exact hm.2

end QuantumAlgorithmResearch.RitzQuantumAccess
