import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectComplexity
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
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false
private theorem check_q1_nodal_direct_access_polynomial_resources :
  ∀ n p : ℕ,
  let u := n+p+128
  q1NodalDirectEntryNodeBound (2^n) p ≤ 2^64*u^7 ∧
    GateCount (reflectionCompile (q1NodalDirectAccessSteps n p)) ≤
      2^70*u^7 ∧
    q1NodalDirectAccessWidth n p ≤ 2^65*u^7 :=
  q1_nodal_direct_access_polynomial_resources

private theorem check_q1_nodal_direct_access_absolute_precision :
  ∀ n b : ℕ,
  let p := b-(2*n+2)
  Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicReducedRitz2D (2^n))
    (reflectionProgramMatrix (q1NodalDirectAccessSteps n p))
    (q1NodalDirectAccessNodeFrame n p) (q1NodalDirectAccessNodeFrame n p)
    (128*q1RitzMeshScale (2^n)) (1/(2 : ℝ)^b) ∧
    GateCount (reflectionCompile (q1NodalDirectAccessSteps n p)) ≤
      2^70*(n+b+128)^7 ∧
    q1NodalDirectAccessWidth n p ≤ 2^65*(n+b+128)^7 :=
  q1_nodal_direct_access_absolute_precision

-- The precision choice saturates at zero below the original mesh exponent.
example : 0-(2*0+2 : ℕ)=0 := rfl
example : 8-(2*3+2 : ℕ)=0 := rfl
example : 8-(2*1+2 : ℕ)=4 := rfl
example : 12-(2*2+2 : ℕ)=6 := rfl

-- Same actual original-D circuit, with the requested absolute accuracy.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicReducedRitz2D (2^0))
    (reflectionProgramMatrix (q1NodalDirectAccessSteps 0 0))
    (q1NodalDirectAccessNodeFrame 0 0) (q1NodalDirectAccessNodeFrame 0 0)
    32 (1/1 : ℝ) := by
  convert (q1_nodal_direct_access_absolute_precision 0 0).1 using 1 <;>
    norm_num [q1RitzMeshScale]

-- Same actual original-D circuit, with the requested absolute accuracy.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicReducedRitz2D (2^1))
    (reflectionProgramMatrix (q1NodalDirectAccessSteps 1 4))
    (q1NodalDirectAccessNodeFrame 1 4) (q1NodalDirectAccessNodeFrame 1 4)
    8 (1/256 : ℝ) := by
  convert (q1_nodal_direct_access_absolute_precision 1 8).1 using 1 <;>
    norm_num [q1RitzMeshScale]

-- Same actual original-D circuit, with the requested absolute accuracy.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicReducedRitz2D (2^2))
    (reflectionProgramMatrix (q1NodalDirectAccessSteps 2 6))
    (q1NodalDirectAccessNodeFrame 2 6) (q1NodalDirectAccessNodeFrame 2 6)
    2 (1/4096 : ℝ) := by
  convert (q1_nodal_direct_access_absolute_precision 2 12).1 using 1 <;>
    norm_num [q1RitzMeshScale]

-- Same actual original-D circuit, with the requested absolute accuracy.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicReducedRitz2D (2^3))
    (reflectionProgramMatrix (q1NodalDirectAccessSteps 3 0))
    (q1NodalDirectAccessNodeFrame 3 0) (q1NodalDirectAccessNodeFrame 3 0)
    (1/2 : ℝ) (1/256 : ℝ) := by
  convert (q1_nodal_direct_access_absolute_precision 3 8).1 using 1 <;>
    norm_num [q1RitzMeshScale]

#print axioms q1_nodal_direct_access_polynomial_resources
#print axioms q1_nodal_direct_access_absolute_precision
end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
