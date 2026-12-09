import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassOriginalAbsolutePrecision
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
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1MassAmplitudeProgram q1NodalDirectEntryProgram
  q1NodalNewNodeEntryProgram q1NodalGreenEntryPrefix q1CosWordProgram
  q1MassFreshDSteps q1MassFreshJSteps

private theorem check_q1_mass_original_access_absolute_precision :
∀ n b : ℕ,
  let pD := b-(2*n+2)
  let pJ := b-(n+1)
  let u := n+b+129
  Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicRitz2D (2^n))
    (reflectionProgramMatrix (q1MassFreshDSteps n pD))
    (q1MassOriginalDFrame n pD) (q1MassOriginalDFrame n pD)
    (128*q1RitzMeshScale (2^n)) (1/(2:ℝ)^b) ∧
  Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassNewNodeRitzLift (2^n))
    (reflectionProgramMatrix (q1MassFreshJSteps n pJ))
    (q1MassOriginalJLeftFrame n pJ) (q1MassFreshJRightFrame n pJ)
    (128*q1NodalNewNodeMesh (2^n)) (1/(2:ℝ)^b) ∧
  GateCount (reflectionCompile (q1MassFreshDSteps n pD))≤2^72*u^7 ∧
  GateCount (reflectionCompile (q1MassFreshJSteps n pJ))≤2^71*u^7 ∧
  q1MassFreshDWidth n pD≤2^67*u^7 ∧
  q1MassFreshJWidth n pJ≤2^66*u^7 :=
  q1_mass_original_access_absolute_precision

-- Below a mesh threshold the actual word is still used at p=0.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicRitz2D 1)
    (reflectionProgramMatrix (q1MassFreshDSteps 0 0))
    (q1MassOriginalDFrame 0 0) (q1MassOriginalDFrame 0 0) 32 1 := by
  convert (q1_mass_original_access_absolute_precision 0 0).1 using 1 <;>
    norm_num [q1RitzMeshScale]
-- On either side of the threshold, the public BE carries the matching real word.
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicRitz2D 1)
    (reflectionProgramMatrix (q1MassFreshDSteps 0 1))
    (q1MassOriginalDFrame 0 1) (q1MassOriginalDFrame 0 1) 32 (1/8) := by
  convert (q1_mass_original_access_absolute_precision 0 3).1 using 1 <;>
    norm_num [q1RitzMeshScale]
example : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassNewNodeRitzLift 2)
    (reflectionProgramMatrix (q1MassFreshJSteps 1 1))
    (q1MassOriginalJLeftFrame 1 1) (q1MassFreshJRightFrame 1 1) 32 (1/8) := by
  convert (q1_mass_original_access_absolute_precision 1 3).2.1 using 1 <;>
    norm_num [q1NodalNewNodeMesh]

#print axioms q1_mass_original_access_absolute_precision
end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
