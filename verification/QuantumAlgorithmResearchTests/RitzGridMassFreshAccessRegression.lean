import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassOriginalComplexity
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassFreshDAccess
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassFreshJAccess
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1MassAmplitudeProgram q1NodalDirectEntryProgram
  q1NodalNewNodeEntryProgram q1NodalGreenEntryPrefix q1CosWordProgram
  q1MassFreshDSteps q1MassFreshJSteps

private theorem check_q1_mass_fresh_D_access :
∀ n p : ℕ,
  let r := p+6
  let m := q1MassAmplitudeThresholdBits r
  let C := q1MassAmplitudeNodeBound (2^n) r
  let gs := q1MassFreshDSteps n p
  Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassFreshDTarget n) (reflectionProgramMatrix gs)
    (q1MassFreshDFrame n p) (q1MassFreshDFrame n p) 128 (1/(2:ℝ)^p) ∧
  reflectionLegal gs ∧
  reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1MassFreshDWidth n p)) ℂ ∧
  QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
  gs.length = 2*(q1MassAmplitudeAccessSteps (2^n) r).length+
    (q1NodalDirectAccessFrequencySteps n (p+1)).length ∧
  gs.length ≤ (q1NodalDirectAccessFrequencySteps n (p+1)).length+
    2*(60*C+16*m^2+30*m+1) ∧
  q1MassFreshDWidth n p = q1NodalDirectAccessWidth n (p+1)+
    2*((q1MassAmplitudeProgram (2^n) r).nodes+(4*m+1)) :=
  q1_mass_fresh_D_access

private theorem check_q1_mass_fresh_J_access :
∀ n p : ℕ,
  let r := p+4
  let m := q1MassAmplitudeThresholdBits r
  let C := q1MassAmplitudeNodeBound (2^n) r
  let gs := q1MassFreshJSteps n p
  Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassFreshJTarget n) (reflectionProgramMatrix gs)
    (q1MassFreshJFamilyFrame n p) (q1MassFreshJRightFrame n p) 128 (1/(2:ℝ)^p) ∧
  reflectionLegal gs ∧
  reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1MassFreshJWidth n p)) ℂ ∧
  QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
  gs.length = (q1NodalNewNodeAccessCoarseAdjointSteps n (p+1)).length+
    (q1NodalNewNodeAccessPhaseSteps n (p+1)).length+
    (q1NodalNewNodeAccessFrequencySteps n (p+1)).length+
    (q1MassAmplitudeAccessSteps (2^n) r).length ∧
  gs.length ≤ (q1MassFreshJOldSteps n p).length+60*C+16*m^2+30*m+1 ∧
  q1MassFreshJWidth n p = q1NodalNewNodeAccessWidth n (p+1)+
    ((q1MassAmplitudeProgram (2^n) r).nodes+(4*m+1)) :=
  q1_mass_fresh_J_access

-- Boundary precisions still use the original targets and the paid complete words.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassFreshDTarget 0)
    (reflectionProgramMatrix (q1MassFreshDSteps 0 0))
    (q1MassFreshDFrame 0 0) (q1MassFreshDFrame 0 0) 128 1 := by
  simpa using (q1_mass_fresh_D_access 0 0).1
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassFreshJTarget 1)
    (reflectionProgramMatrix (q1MassFreshJSteps 1 0))
    (q1MassFreshJFamilyFrame 1 0) (q1MassFreshJRightFrame 1 0) 128 1 := by
  simpa using (q1_mass_fresh_J_access 1 0).1

-- The two actual error budgets are strictly smaller than their common promise.
example (p : ℕ) :
    1/(2:ℝ)^(p+1)+24/(2:ℝ)^(p+6)=(7/8:ℝ)/(2:ℝ)^p ∧
    1/(2:ℝ)^(p+1)+7/(2:ℝ)^(p+4)=(15/16:ℝ)/(2:ℝ)^p := by
  have hp : (2:ℝ)^p≠0 := ne_of_gt (by positivity)
  constructor <;> rw [pow_add,pow_add] <;> norm_num <;> field_simp <;> ring

private theorem check_q1_mass_original_access_resources :
∀ n p : ℕ,
  let u := n+p+129
  let gd := q1MassFreshDSteps n p
  let gj := q1MassFreshJSteps n p
  reflectionLegal gd ∧ reflectionLegal gj ∧
  QueryCount (reflectionCompile gd)=0 ∧ QueryCount (reflectionCompile gj)=0 ∧
  GateCount (reflectionCompile gd)=gd.length ∧
  GateCount (reflectionCompile gj)=gj.length ∧
  GateCount (reflectionCompile gd)≤2^72*u^7 ∧
  GateCount (reflectionCompile gj)≤2^71*u^7 ∧
  q1MassFreshDWidth n p≤2^67*u^7 ∧
  q1MassFreshJWidth n p≤2^66*u^7 :=
  q1_mass_original_access_resources

#print axioms q1_mass_original_access_resources
#print axioms q1_mass_fresh_D_access
#print axioms q1_mass_fresh_J_access
end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
