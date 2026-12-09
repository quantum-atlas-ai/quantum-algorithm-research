import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComparisonPhase
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

open Matrix
open QuantumAlgorithmResearch.RitzQuantumAccess

-- G24 resource leaf only: no claim here that costs prove the comparison corner.
example (b : ℕ) :
    reflectionLegal (q1ComparisonPhaseSteps b) ∧
    (q1ComparisonPhaseSteps b).length = 16*b^2+26*b+1 ∧
    QueryCount (reflectionCompile (q1ComparisonPhaseSteps b)) = 0 ∧
    GateCount (reflectionCompile (q1ComparisonPhaseSteps b)) = 16*b^2+26*b+1 :=
  q1_comparison_phase_resources b

example (b : ℕ) :
    reflectionLegal (q1ComparisonMeanSteps b) ∧
    (q1ComparisonMeanSteps b).length = 16*b^2+28*b+1 ∧
    QueryCount (reflectionCompile (q1ComparisonMeanSteps b)) = 0 ∧
    GateCount (reflectionCompile (q1ComparisonMeanSteps b)) = 16*b^2+28*b+1 :=
  q1_comparison_mean_resources b

example (b : ℕ) : reflectionProgramMatrix (q1ComparisonPhaseSteps b) ∈
    Matrix.unitaryGroup (Reg (4*b+1)) ℂ :=
  reflectionProgramMatrix_unitary _ (q1_comparison_phase_resources b).1

example (b : ℕ) : reflectionProgramMatrix (q1ComparisonMeanSteps b) ∈
    Matrix.unitaryGroup (Reg (4*b+1)) ℂ :=
  reflectionProgramMatrix_unitary _ (q1_comparison_mean_resources b).1

-- Zero-width and nonzero-width actual gate lists, not supplied cost promises.
example : GateCount (reflectionCompile (q1ComparisonPhaseSteps 0)) = 1 := by
  simpa using (q1_comparison_phase_resources 0).2.2.2
example : GateCount (reflectionCompile (q1ComparisonMeanSteps 0)) = 1 := by
  simpa using (q1_comparison_mean_resources 0).2.2.2
example : GateCount (reflectionCompile (q1ComparisonPhaseSteps 3)) = 223 :=
  (q1_comparison_phase_resources 3).2.2.2
example : GateCount (reflectionCompile (q1ComparisonMeanSteps 3)) = 229 :=
  (q1_comparison_mean_resources 3).2.2.2

#print axioms q1_comparison_phase_resources
#print axioms q1_comparison_mean_resources
