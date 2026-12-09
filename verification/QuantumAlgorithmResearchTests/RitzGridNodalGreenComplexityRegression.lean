import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalGreenComplexity
import Mathlib.Tactic.NormNum
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped Classical Matrix.Norms.L2Operator
set_option autoImplicit false
private theorem check_q1_nodal_green_access_polynomial_resources :
  ∀ n p : ℕ,
  let u := n+p+128
  q1NodalGreenEntryNodeBound (2^n) p ≤ 2^64*u^7 ∧
    GateCount (reflectionCompile (q1NodalGreenAccessSteps n p)) ≤
      2^70*u^7 ∧
    q1NodalGreenAccessWidth n p ≤ 2^65*u^7 :=
  q1_nodal_green_access_polynomial_resources

private theorem check_q1_nodal_green_access_absolute_precision :
  ∀ n b : ℕ,
  let p := b
  Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicReducedGreen2D (2*2^n))
    (reflectionProgramMatrix (q1NodalGreenAccessSteps n p))
    (q1NodalGreenAccessNodeFrame n p) (q1NodalGreenAccessNodeFrame n p)
    1 (1/(2 : ℝ)^b) ∧
    GateCount (reflectionCompile (q1NodalGreenAccessSteps n p)) ≤
      2^70*(n+b+128)^7 ∧
    q1NodalGreenAccessWidth n p ≤ 2^65*(n+b+128)^7 :=
  q1_nodal_green_access_absolute_precision

-- Absolute precision and resources refer to the same original Green word.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicReducedGreen2D (2*2^0))
    (reflectionProgramMatrix (q1NodalGreenAccessSteps 0 0))
    (q1NodalGreenAccessNodeFrame 0 0) (q1NodalGreenAccessNodeFrame 0 0)
    1 (1:ℝ) := by
  have h := (q1_nodal_green_access_absolute_precision 0 0).1
  norm_num at h ⊢
  exact h

example : GateCount (reflectionCompile (q1NodalGreenAccessSteps 0 0))≤
    2^70*(0+0+128)^7 := (q1_nodal_green_access_absolute_precision 0 0).2.1

-- Absolute precision and resources refer to the same original Green word.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicReducedGreen2D (2*2^1))
    (reflectionProgramMatrix (q1NodalGreenAccessSteps 1 8))
    (q1NodalGreenAccessNodeFrame 1 8) (q1NodalGreenAccessNodeFrame 1 8)
    1 (1/256:ℝ) := by
  have h := (q1_nodal_green_access_absolute_precision 1 8).1
  norm_num at h ⊢
  exact h

example : GateCount (reflectionCompile (q1NodalGreenAccessSteps 1 8))≤
    2^70*(1+8+128)^7 := (q1_nodal_green_access_absolute_precision 1 8).2.1

-- Absolute precision and resources refer to the same original Green word.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicReducedGreen2D (2*2^2))
    (reflectionProgramMatrix (q1NodalGreenAccessSteps 2 12))
    (q1NodalGreenAccessNodeFrame 2 12) (q1NodalGreenAccessNodeFrame 2 12)
    1 (1/4096:ℝ) := by
  have h := (q1_nodal_green_access_absolute_precision 2 12).1
  norm_num at h ⊢
  exact h

example : GateCount (reflectionCompile (q1NodalGreenAccessSteps 2 12))≤
    2^70*(2+12+128)^7 := (q1_nodal_green_access_absolute_precision 2 12).2.1

-- Absolute precision and resources refer to the same original Green word.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicReducedGreen2D (2*2^3))
    (reflectionProgramMatrix (q1NodalGreenAccessSteps 3 0))
    (q1NodalGreenAccessNodeFrame 3 0) (q1NodalGreenAccessNodeFrame 3 0)
    1 (1:ℝ) := by
  have h := (q1_nodal_green_access_absolute_precision 3 0).1
  norm_num at h ⊢
  exact h

example : GateCount (reflectionCompile (q1NodalGreenAccessSteps 3 0))≤
    2^70*(3+0+128)^7 := (q1_nodal_green_access_absolute_precision 3 0).2.1

example : q1NodalGreenEntryNodeBound (2^0) 0≤2^64*(0+0+128)^7 :=
  (q1_nodal_green_access_polynomial_resources 0 0).1

#print axioms q1_nodal_green_access_polynomial_resources
#print axioms q1_nodal_green_access_absolute_precision
end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
