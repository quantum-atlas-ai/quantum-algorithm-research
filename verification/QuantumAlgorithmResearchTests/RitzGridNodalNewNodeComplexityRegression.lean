import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeComplexity
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding

/-! Complete resource and absolute-accuracy consumers of the same actual J word. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped Classical Matrix.Norms.L2Operator
set_option autoImplicit false

attribute [local irreducible] q1NodalNewNodeAccessSteps q1NodalNewNodeEntryNodeBound
  q1NodalNewNodeAccessWidth q1NodalNewNodeAccessLeftFrame q1NodalNewNodeAccessRightFrame
  q1NodalNewNodeMesh q1NodalNewNodeRitzLift

-- Both complete types are independently written, without abbreviating the public theorem type.
private theorem check_q1_nodal_new_node_access_polynomial_resources :
  ∀ n p : ℕ,
  let u := n+p+128
  q1NodalNewNodeEntryNodeBound (2^n) p ≤ 2^64*u^7 ∧
    GateCount (reflectionCompile (q1NodalNewNodeAccessSteps n p)) ≤
      2^70*u^7 ∧
    q1NodalNewNodeAccessWidth n p ≤ 2^65*u^7 :=
  q1_nodal_new_node_access_polynomial_resources

private theorem check_q1_nodal_new_node_access_absolute_precision :
  ∀ n b : ℕ,
  let p := b-(n+1)
  Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeRitzLift (2^n))
    (reflectionProgramMatrix (q1NodalNewNodeAccessSteps n p))
    (q1NodalNewNodeAccessLeftFrame n p) (q1NodalNewNodeAccessRightFrame n p)
    (128*q1NodalNewNodeMesh (2^n)) (1/(2 : ℝ)^b) ∧
    GateCount (reflectionCompile (q1NodalNewNodeAccessSteps n p)) ≤
      2^70*(n+b+128)^7 ∧
    q1NodalNewNodeAccessWidth n p ≤ 2^65*(n+b+128)^7 :=
  q1_nodal_new_node_access_absolute_precision

-- Static precision arithmetic includes true Nat subtraction truncation and increasing requests.
example : (0 : ℕ)-(0+1)=0 ∧ (0+1 : ℕ)-(0+1)=0 ∧
    (0+2 : ℕ)-(0+1)=1 ∧ (8 : ℕ)-(0+1)=7 ∧
    (12 : ℕ)-(0+1)=11 := by decide

example : (0 : ℕ)-(1+1)=0 ∧ (1+1 : ℕ)-(1+1)=0 ∧
    (1+2 : ℕ)-(1+1)=1 ∧ (8 : ℕ)-(1+1)=6 ∧
    (12 : ℕ)-(1+1)=10 := by decide

example : (0 : ℕ)-(2+1)=0 ∧ (2+1 : ℕ)-(2+1)=0 ∧
    (2+2 : ℕ)-(2+1)=1 ∧ (8 : ℕ)-(2+1)=5 ∧
    (12 : ℕ)-(2+1)=9 := by decide

example : (0 : ℕ)-(3+1)=0 ∧ (3+1 : ℕ)-(3+1)=0 ∧
    (3+2 : ℕ)-(3+1)=1 ∧ (8 : ℕ)-(3+1)=4 ∧
    (12 : ℕ)-(3+1)=8 := by decide

-- Each case names the original J, the actual paid word, its two literal frames,
-- the unchanged normalization 128h, and the requested absolute error.
private theorem absolute_n0_b0 :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeRitzLift (2^0))
      (reflectionProgramMatrix (q1NodalNewNodeAccessSteps 0 0))
      (q1NodalNewNodeAccessLeftFrame 0 0) (q1NodalNewNodeAccessRightFrame 0 0)
      (128*q1NodalNewNodeMesh (2^0)) (1/(2 : ℝ)^0) ∧
    GateCount (reflectionCompile (q1NodalNewNodeAccessSteps 0 0)) ≤
      2^70*(0+0+128)^7 ∧
    q1NodalNewNodeAccessWidth 0 0 ≤ 2^65*(0+0+128)^7 :=
  q1_nodal_new_node_access_absolute_precision 0 0

private theorem absolute_n0_b8 :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeRitzLift (2^0))
      (reflectionProgramMatrix (q1NodalNewNodeAccessSteps 0 7))
      (q1NodalNewNodeAccessLeftFrame 0 7) (q1NodalNewNodeAccessRightFrame 0 7)
      (128*q1NodalNewNodeMesh (2^0)) (1/(2 : ℝ)^8) ∧
    GateCount (reflectionCompile (q1NodalNewNodeAccessSteps 0 7)) ≤
      2^70*(0+8+128)^7 ∧
    q1NodalNewNodeAccessWidth 0 7 ≤ 2^65*(0+8+128)^7 :=
  q1_nodal_new_node_access_absolute_precision 0 8

private theorem absolute_n0_b12 :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeRitzLift (2^0))
      (reflectionProgramMatrix (q1NodalNewNodeAccessSteps 0 11))
      (q1NodalNewNodeAccessLeftFrame 0 11) (q1NodalNewNodeAccessRightFrame 0 11)
      (128*q1NodalNewNodeMesh (2^0)) (1/(2 : ℝ)^12) ∧
    GateCount (reflectionCompile (q1NodalNewNodeAccessSteps 0 11)) ≤
      2^70*(0+12+128)^7 ∧
    q1NodalNewNodeAccessWidth 0 11 ≤ 2^65*(0+12+128)^7 :=
  q1_nodal_new_node_access_absolute_precision 0 12

private theorem absolute_n1_b0 :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeRitzLift (2^1))
      (reflectionProgramMatrix (q1NodalNewNodeAccessSteps 1 0))
      (q1NodalNewNodeAccessLeftFrame 1 0) (q1NodalNewNodeAccessRightFrame 1 0)
      (128*q1NodalNewNodeMesh (2^1)) (1/(2 : ℝ)^0) ∧
    GateCount (reflectionCompile (q1NodalNewNodeAccessSteps 1 0)) ≤
      2^70*(1+0+128)^7 ∧
    q1NodalNewNodeAccessWidth 1 0 ≤ 2^65*(1+0+128)^7 :=
  q1_nodal_new_node_access_absolute_precision 1 0

private theorem absolute_n1_b8 :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeRitzLift (2^1))
      (reflectionProgramMatrix (q1NodalNewNodeAccessSteps 1 6))
      (q1NodalNewNodeAccessLeftFrame 1 6) (q1NodalNewNodeAccessRightFrame 1 6)
      (128*q1NodalNewNodeMesh (2^1)) (1/(2 : ℝ)^8) ∧
    GateCount (reflectionCompile (q1NodalNewNodeAccessSteps 1 6)) ≤
      2^70*(1+8+128)^7 ∧
    q1NodalNewNodeAccessWidth 1 6 ≤ 2^65*(1+8+128)^7 :=
  q1_nodal_new_node_access_absolute_precision 1 8

private theorem absolute_n1_b12 :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeRitzLift (2^1))
      (reflectionProgramMatrix (q1NodalNewNodeAccessSteps 1 10))
      (q1NodalNewNodeAccessLeftFrame 1 10) (q1NodalNewNodeAccessRightFrame 1 10)
      (128*q1NodalNewNodeMesh (2^1)) (1/(2 : ℝ)^12) ∧
    GateCount (reflectionCompile (q1NodalNewNodeAccessSteps 1 10)) ≤
      2^70*(1+12+128)^7 ∧
    q1NodalNewNodeAccessWidth 1 10 ≤ 2^65*(1+12+128)^7 :=
  q1_nodal_new_node_access_absolute_precision 1 12

private theorem absolute_n2_b0 :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeRitzLift (2^2))
      (reflectionProgramMatrix (q1NodalNewNodeAccessSteps 2 0))
      (q1NodalNewNodeAccessLeftFrame 2 0) (q1NodalNewNodeAccessRightFrame 2 0)
      (128*q1NodalNewNodeMesh (2^2)) (1/(2 : ℝ)^0) ∧
    GateCount (reflectionCompile (q1NodalNewNodeAccessSteps 2 0)) ≤
      2^70*(2+0+128)^7 ∧
    q1NodalNewNodeAccessWidth 2 0 ≤ 2^65*(2+0+128)^7 :=
  q1_nodal_new_node_access_absolute_precision 2 0

private theorem absolute_n2_b8 :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeRitzLift (2^2))
      (reflectionProgramMatrix (q1NodalNewNodeAccessSteps 2 5))
      (q1NodalNewNodeAccessLeftFrame 2 5) (q1NodalNewNodeAccessRightFrame 2 5)
      (128*q1NodalNewNodeMesh (2^2)) (1/(2 : ℝ)^8) ∧
    GateCount (reflectionCompile (q1NodalNewNodeAccessSteps 2 5)) ≤
      2^70*(2+8+128)^7 ∧
    q1NodalNewNodeAccessWidth 2 5 ≤ 2^65*(2+8+128)^7 :=
  q1_nodal_new_node_access_absolute_precision 2 8

private theorem absolute_n2_b12 :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeRitzLift (2^2))
      (reflectionProgramMatrix (q1NodalNewNodeAccessSteps 2 9))
      (q1NodalNewNodeAccessLeftFrame 2 9) (q1NodalNewNodeAccessRightFrame 2 9)
      (128*q1NodalNewNodeMesh (2^2)) (1/(2 : ℝ)^12) ∧
    GateCount (reflectionCompile (q1NodalNewNodeAccessSteps 2 9)) ≤
      2^70*(2+12+128)^7 ∧
    q1NodalNewNodeAccessWidth 2 9 ≤ 2^65*(2+12+128)^7 :=
  q1_nodal_new_node_access_absolute_precision 2 12

private theorem absolute_n3_b0 :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeRitzLift (2^3))
      (reflectionProgramMatrix (q1NodalNewNodeAccessSteps 3 0))
      (q1NodalNewNodeAccessLeftFrame 3 0) (q1NodalNewNodeAccessRightFrame 3 0)
      (128*q1NodalNewNodeMesh (2^3)) (1/(2 : ℝ)^0) ∧
    GateCount (reflectionCompile (q1NodalNewNodeAccessSteps 3 0)) ≤
      2^70*(3+0+128)^7 ∧
    q1NodalNewNodeAccessWidth 3 0 ≤ 2^65*(3+0+128)^7 :=
  q1_nodal_new_node_access_absolute_precision 3 0

private theorem absolute_n3_b8 :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeRitzLift (2^3))
      (reflectionProgramMatrix (q1NodalNewNodeAccessSteps 3 4))
      (q1NodalNewNodeAccessLeftFrame 3 4) (q1NodalNewNodeAccessRightFrame 3 4)
      (128*q1NodalNewNodeMesh (2^3)) (1/(2 : ℝ)^8) ∧
    GateCount (reflectionCompile (q1NodalNewNodeAccessSteps 3 4)) ≤
      2^70*(3+8+128)^7 ∧
    q1NodalNewNodeAccessWidth 3 4 ≤ 2^65*(3+8+128)^7 :=
  q1_nodal_new_node_access_absolute_precision 3 8

private theorem absolute_n3_b12 :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalNewNodeRitzLift (2^3))
      (reflectionProgramMatrix (q1NodalNewNodeAccessSteps 3 8))
      (q1NodalNewNodeAccessLeftFrame 3 8) (q1NodalNewNodeAccessRightFrame 3 8)
      (128*q1NodalNewNodeMesh (2^3)) (1/(2 : ℝ)^12) ∧
    GateCount (reflectionCompile (q1NodalNewNodeAccessSteps 3 8)) ≤
      2^70*(3+12+128)^7 ∧
    q1NodalNewNodeAccessWidth 3 8 ≤ 2^65*(3+12+128)^7 :=
  q1_nodal_new_node_access_absolute_precision 3 12

-- Actual C, whole GateCount, and physical width at p=0,8,12 for all four grids.
-- These consumers rely only on the public resource theorem.
private theorem resources_n0_p0 :
    q1NodalNewNodeEntryNodeBound (2^0) 0 ≤ 2^64*(0+0+128)^7 ∧
    GateCount (reflectionCompile (q1NodalNewNodeAccessSteps 0 0)) ≤
      2^70*(0+0+128)^7 ∧
    q1NodalNewNodeAccessWidth 0 0 ≤ 2^65*(0+0+128)^7 :=
  q1_nodal_new_node_access_polynomial_resources 0 0

private theorem resources_n0_p8 :
    q1NodalNewNodeEntryNodeBound (2^0) 8 ≤ 2^64*(0+8+128)^7 ∧
    GateCount (reflectionCompile (q1NodalNewNodeAccessSteps 0 8)) ≤
      2^70*(0+8+128)^7 ∧
    q1NodalNewNodeAccessWidth 0 8 ≤ 2^65*(0+8+128)^7 :=
  q1_nodal_new_node_access_polynomial_resources 0 8

private theorem resources_n0_p12 :
    q1NodalNewNodeEntryNodeBound (2^0) 12 ≤ 2^64*(0+12+128)^7 ∧
    GateCount (reflectionCompile (q1NodalNewNodeAccessSteps 0 12)) ≤
      2^70*(0+12+128)^7 ∧
    q1NodalNewNodeAccessWidth 0 12 ≤ 2^65*(0+12+128)^7 :=
  q1_nodal_new_node_access_polynomial_resources 0 12

private theorem resources_n1_p0 :
    q1NodalNewNodeEntryNodeBound (2^1) 0 ≤ 2^64*(1+0+128)^7 ∧
    GateCount (reflectionCompile (q1NodalNewNodeAccessSteps 1 0)) ≤
      2^70*(1+0+128)^7 ∧
    q1NodalNewNodeAccessWidth 1 0 ≤ 2^65*(1+0+128)^7 :=
  q1_nodal_new_node_access_polynomial_resources 1 0

private theorem resources_n1_p8 :
    q1NodalNewNodeEntryNodeBound (2^1) 8 ≤ 2^64*(1+8+128)^7 ∧
    GateCount (reflectionCompile (q1NodalNewNodeAccessSteps 1 8)) ≤
      2^70*(1+8+128)^7 ∧
    q1NodalNewNodeAccessWidth 1 8 ≤ 2^65*(1+8+128)^7 :=
  q1_nodal_new_node_access_polynomial_resources 1 8

private theorem resources_n1_p12 :
    q1NodalNewNodeEntryNodeBound (2^1) 12 ≤ 2^64*(1+12+128)^7 ∧
    GateCount (reflectionCompile (q1NodalNewNodeAccessSteps 1 12)) ≤
      2^70*(1+12+128)^7 ∧
    q1NodalNewNodeAccessWidth 1 12 ≤ 2^65*(1+12+128)^7 :=
  q1_nodal_new_node_access_polynomial_resources 1 12

private theorem resources_n2_p0 :
    q1NodalNewNodeEntryNodeBound (2^2) 0 ≤ 2^64*(2+0+128)^7 ∧
    GateCount (reflectionCompile (q1NodalNewNodeAccessSteps 2 0)) ≤
      2^70*(2+0+128)^7 ∧
    q1NodalNewNodeAccessWidth 2 0 ≤ 2^65*(2+0+128)^7 :=
  q1_nodal_new_node_access_polynomial_resources 2 0

private theorem resources_n2_p8 :
    q1NodalNewNodeEntryNodeBound (2^2) 8 ≤ 2^64*(2+8+128)^7 ∧
    GateCount (reflectionCompile (q1NodalNewNodeAccessSteps 2 8)) ≤
      2^70*(2+8+128)^7 ∧
    q1NodalNewNodeAccessWidth 2 8 ≤ 2^65*(2+8+128)^7 :=
  q1_nodal_new_node_access_polynomial_resources 2 8

private theorem resources_n2_p12 :
    q1NodalNewNodeEntryNodeBound (2^2) 12 ≤ 2^64*(2+12+128)^7 ∧
    GateCount (reflectionCompile (q1NodalNewNodeAccessSteps 2 12)) ≤
      2^70*(2+12+128)^7 ∧
    q1NodalNewNodeAccessWidth 2 12 ≤ 2^65*(2+12+128)^7 :=
  q1_nodal_new_node_access_polynomial_resources 2 12

private theorem resources_n3_p0 :
    q1NodalNewNodeEntryNodeBound (2^3) 0 ≤ 2^64*(3+0+128)^7 ∧
    GateCount (reflectionCompile (q1NodalNewNodeAccessSteps 3 0)) ≤
      2^70*(3+0+128)^7 ∧
    q1NodalNewNodeAccessWidth 3 0 ≤ 2^65*(3+0+128)^7 :=
  q1_nodal_new_node_access_polynomial_resources 3 0

private theorem resources_n3_p8 :
    q1NodalNewNodeEntryNodeBound (2^3) 8 ≤ 2^64*(3+8+128)^7 ∧
    GateCount (reflectionCompile (q1NodalNewNodeAccessSteps 3 8)) ≤
      2^70*(3+8+128)^7 ∧
    q1NodalNewNodeAccessWidth 3 8 ≤ 2^65*(3+8+128)^7 :=
  q1_nodal_new_node_access_polynomial_resources 3 8

private theorem resources_n3_p12 :
    q1NodalNewNodeEntryNodeBound (2^3) 12 ≤ 2^64*(3+12+128)^7 ∧
    GateCount (reflectionCompile (q1NodalNewNodeAccessSteps 3 12)) ≤
      2^70*(3+12+128)^7 ∧
    q1NodalNewNodeAccessWidth 3 12 ≤ 2^65*(3+12+128)^7 :=
  q1_nodal_new_node_access_polynomial_resources 3 12

#print axioms q1_nodal_new_node_access_polynomial_resources
#print axioms q1_nodal_new_node_access_absolute_precision

end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
