import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComputedMean
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FormedThreshold
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGBilinearQuotientData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGCoarseBranchData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGThreshold
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGThresholdData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# The real all-frequency Ritz entries in the shared physical mean circuit

This is a raw-initial-word diagonal signal. Initial coefficient production and
row/column access for the full correction matrix remain separate obligations.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false
attribute [local irreducible] q1AngleRetainedAllRitzCorrectionScan q1AngleAllRitzCorrectionScan

theorem q1_all_retained_computed_mean (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    let p := booleanWordThresholdProgram N.size (q1AngleFormingWidth N B d) b d
    let x := q1AllFormedQuotientInput N j l B d i k
    ((q1ComputedMeanFrame p)ᴴ * reflectionProgramMatrix (q1ComputedMeanSteps p) * q1ComputedMeanFrame p) x x =
      ((((q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k : ℝ)/(32*(2:ℝ)^b) : ℝ) : ℂ) := by
  dsimp only
  rw [q1_computed_mean_corner,Matrix.diagonal_apply,if_pos rfl]
  have hv := (q1_all_retained_threshold_kernel N j l B d b i k).1
  change (q1ComparisonValue (b+6) (q1AllFormedThresholdWord N j l B d b i k) : ℂ) = _
  rw [hv]

theorem q1_all_retained_computed_mean_resources (N B d b : ℕ) :
    let w := q1AngleFormingWidth N B d
    let V := booleanWordBilinearQuotientWidth w b d
    let p := booleanWordThresholdProgram N.size w b d
    let gs := q1ComputedMeanSteps p
    reflectionLegal gs ∧
      gs.length ≤ 2400*V^2+4080*V+14520*w^2+54000*w+360*N.size+16*(b+6)^2+30*b+45121 ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) = gs.length ∧
      q1ComputedMeanWires p ≤ 40*V^2+68*V+242*w^2+916*w+8*N.size+4*b+794 ∧
      reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1ComputedMeanWires p)) ℂ ∧
      Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1ComputedMeanFrame p) := by
  let w := q1AngleFormingWidth N B d
  let V := booleanWordBilinearQuotientWidth w b d
  let p := booleanWordThresholdProgram N.size w b d
  have ht := boolean_word_threshold_resources N.size w b d
  have hg := q1_computed_mean_resources _ _ p
  refine ⟨hg.1,?_,hg.2.2.2.1,hg.2.2.2.2.1,?_,hg.2.2.2.2.2,q1_computed_mean_frame_isometry _ _ p⟩
  · change (q1ComputedMeanSteps p).length ≤
      2400*V^2+4080*V+14520*w^2+54000*w+360*N.size+16*(b+6)^2+30*b+45121
    have hf := ht.2.2.1
    change (booleanDAGSteps p.graph p.output).length ≤
      1200*V^2+2040*V+7260*w^2+27000*w+180*N.size+b+22476 at hf
    rw [hg.2.1]
    omega
  · have hw := ht.2.2.2.2.2
    change booleanWordCoarseInputWidth N.size w+p.nodes+(b+6) ≤
      40*V^2+68*V+242*w^2+916*w+8*N.size+b+775 at hw
    change booleanWordCoarseInputWidth N.size w+p.nodes+(4*(b+6)+1) ≤
      40*V^2+68*V+242*w^2+916*w+8*N.size+4*b+794
    omega

end QuantumAlgorithmResearch.RitzQuantumAccess
