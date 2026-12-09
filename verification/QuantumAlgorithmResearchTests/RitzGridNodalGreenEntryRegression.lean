import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalGreenEntry
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false

private theorem check_q1_nodal_green_entry_word :
  ∀ (N : ℕ) [NeZero N] (p : ℕ),
    (∀ x : Reg (q1NodalGreenInputWidth N.size),
      q1NodalGreenEntryFullValue N p x =
        q1NodalGreenEntryIntegerRaw N p x+(2:ℤ)^(q1NodalGreenEntryScaleBits p)) ∧
    (∀ (j l : Fin N) (e : Fin 2 × Fin 2),
      q1NodalGreenEntryResult N p (q1NodalGreenInput N j l e) =
        q1NodalGreenThresholdWord (q1NodalGreenEntryScaleBits p)
          (q1NodalGreenEntryInteger N p j l e)) :=
  q1_nodal_green_entry_word

private theorem check_q1_nodal_green_entry_signal_error :
  ∀ (N : ℕ) [NeZero N] (p : ℕ) (j l : Fin N) (e : Fin 2 × Fin 2),
    let y := q1ComparisonValue (q1NodalGreenEntryThresholdBits p)
      (q1NodalGreenEntryResult N p (q1NodalGreenInput N j l e))
    |y-q1NodalGreenScalar N j l e| ≤ 1/(2:ℝ)^p ∧
    0≤q1NodalGreenScalar N j l e ∧ q1NodalGreenScalar N j l e≤1/4 ∧
    0≤y ∧ y≤1/2 ∧
    ((j,l)=(0,0) ∧ e=(0,0) → y=0) :=
  q1_nodal_green_entry_signal_error

private theorem check_q1_nodal_green_entry_resources :
  ∀ (N p : ℕ),
  let P := q1NodalGreenEntryProgram N p
  let C := q1NodalGreenEntryNodeBound N p
  let m := q1NodalGreenEntryThresholdBits p
  let q := q1NodalGreenEntryPrecision N p
  let s := q1NodalGreenEntryScaleBits p
  let E := q1NodalGreenEntryExpr q s
  let gs := booleanDAGSteps P.graph P.output
  booleanSignedExprSize E≤512 ∧
  booleanSignedExprWidth (q+1) E≤1024*(q+s+N.size+1) ∧
  booleanSignedExprBudget (q+1) E≤
    64*booleanSignedExprSize E*(booleanSignedExprWidth (q+1) E+1)^2 ∧
  P.nodes≤C ∧ reflectionLegal gs ∧ gs.length≤30*C+m ∧
  QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
  q1NodalGreenInputWidth N.size+P.nodes+m≤q1NodalGreenInputWidth N.size+C+m :=
  q1_nodal_green_entry_resources

example : booleanSignedExprEval ![(1:ℤ),1,1,0,0,1] (q1NodalGreenEntryQuotientExpr 0 8) = 16 := by decide

example : booleanSignedExprEval ![(1:ℤ),1,1,1,0,1] (q1NodalGreenEntryQuotientExpr 0 8) = 24 := by decide

example : booleanSignedExprEval ![(1:ℤ),1,0,0,1,1] (q1NodalGreenEntryQuotientExpr 0 8) = 0 := by decide

example : booleanSignedExprEval ![(-1:ℤ),1,0,0,0,9] (q1NodalGreenEntryQuotientExpr 1 8) = 2 := by decide

example : booleanSignedExprEval ![(-1:ℤ),1,1,0,0,9] (q1NodalGreenEntryQuotientExpr 1 8) = 4 := by decide

example (q s : ℕ) : booleanSignedExprSize (q1NodalGreenEntryExpr q s)=59 := rfl
example : q1NodalGreenEntryPrecision 1 0=10 := rfl
example : q1NodalGreenEntryScaleBits 0=2 := rfl
example : q1NodalGreenEntryThresholdBits 0=3 := rfl
example : q1NodalGreenInput 1 0 0 (0,0) = fun _ => false := by decide
example : q1NodalGreenInput 1 0 0 (1,0) ⟨2,by decide⟩ = true := rfl
example : q1NodalGreenInput 1 0 0 (1,1) ⟨3,by decide⟩ = true := rfl
example : q1NodalGreenScalar 1 0 0 (0,0)=0 := by norm_num [q1NodalGreenScalar]
example : q1NodalGreenScalar 1 0 0 (1,0)=(1/16:ℝ) := by
  norm_num [q1NodalGreenScalar,q1RitzMeshScale,q1AliasCos,q1NodalAliasMu,q1NodalSignedCos]
example : q1NodalGreenScalar 1 0 0 (0,1)=(1/16:ℝ) := by
  norm_num [q1NodalGreenScalar,q1RitzMeshScale,q1AliasCos,q1NodalAliasMu,q1NodalSignedCos]
example : q1NodalGreenScalar 1 0 0 (1,1)=(3/32:ℝ) := by
  norm_num [q1NodalGreenScalar,q1RitzMeshScale,q1AliasCos,q1NodalAliasMu,q1NodalSignedCos]
private theorem green_cos3_neg : q1AliasCos 3 (2 : Fin 3) = -(1/2 : ℝ) := by
  change Real.cos (Real.pi*2/3) = -(1/2 : ℝ)
  rw [show Real.pi*2/3 = Real.pi-Real.pi/3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]
private theorem green_cos3_pos : q1AliasCos 3 (1 : Fin 3) = (1/2 : ℝ) := by
  norm_num [q1AliasCos, Real.cos_pi_div_three]
private theorem green_scalar3_low : q1NodalGreenScalar 3 2 1 (0,0)=(1/108:ℝ) := by
  norm_num [q1NodalGreenScalar,q1RitzMeshScale,q1NodalAliasMu,q1NodalSignedCos,green_cos3_neg,green_cos3_pos]
private theorem green_scalar3_high : q1NodalGreenScalar 3 2 1 (1,0)=(1/60:ℝ) := by
  norm_num [q1NodalGreenScalar,q1RitzMeshScale,q1NodalAliasMu,q1NodalSignedCos,green_cos3_neg,green_cos3_pos]

-- Actual graph result is consumed through its full word theorem.
example : q1ComparisonValue (q1NodalGreenEntryThresholdBits 3)
    (q1NodalGreenEntryResult 1 3 (q1NodalGreenInput 1 0 0 (0,0)))=(0:ℝ) := by
  rw [(q1_nodal_green_entry_word 1 3).2 0 0 (0,0)]
  have hi : q1NodalGreenEntryInteger 1 3 0 0 (0,0)=0 := by decide
  rw [hi]
  change 2*(32:ℝ)/64-1=0
  norm_num

-- Actual graph result is consumed through its full word theorem.
example : q1ComparisonValue (q1NodalGreenEntryThresholdBits 3)
    (q1NodalGreenEntryResult 1 3 (q1NodalGreenInput 1 0 0 (1,0)))=(1/16:ℝ) := by
  rw [(q1_nodal_green_entry_word 1 3).2 0 0 (1,0)]
  have hi : q1NodalGreenEntryInteger 1 3 0 0 (1,0)=2 := by decide
  rw [hi]
  change 2*(34:ℝ)/64-1=1/16
  norm_num

-- Actual graph result is consumed through its full word theorem.
example : q1ComparisonValue (q1NodalGreenEntryThresholdBits 3)
    (q1NodalGreenEntryResult 1 3 (q1NodalGreenInput 1 0 0 (0,1)))=(1/16:ℝ) := by
  rw [(q1_nodal_green_entry_word 1 3).2 0 0 (0,1)]
  have hi : q1NodalGreenEntryInteger 1 3 0 0 (0,1)=2 := by decide
  rw [hi]
  change 2*(34:ℝ)/64-1=1/16
  norm_num

-- Actual graph result is consumed through its full word theorem.
example : q1ComparisonValue (q1NodalGreenEntryThresholdBits 3)
    (q1NodalGreenEntryResult 1 3 (q1NodalGreenInput 1 0 0 (1,1)))=(3/32:ℝ) := by
  rw [(q1_nodal_green_entry_word 1 3).2 0 0 (1,1)]
  have hi : q1NodalGreenEntryInteger 1 3 0 0 (1,1)=3 := by decide
  rw [hi]
  change 2*(35:ℝ)/64-1=3/32
  norm_num

-- At precision zero the same nonconstant branch rounds down safely.
example : q1ComparisonValue (q1NodalGreenEntryThresholdBits 0)
    (q1NodalGreenEntryResult 1 0 (q1NodalGreenInput 1 0 0 (1,1)))=0 := by
  rw [(q1_nodal_green_entry_word 1 0).2 0 0 (1,1)]
  have hi : q1NodalGreenEntryInteger 1 0 0 0 (1,1)=0 := by decide
  rw [hi]
  change 2*(4:ℝ)/8-1=0
  norm_num

-- Error bounds for actual producers at two negative-cosine aliases.
example : |q1ComparisonValue (q1NodalGreenEntryThresholdBits 0)
    (q1NodalGreenEntryResult 3 0 (q1NodalGreenInput 3 2 1 (0,0)))-(1/108:ℝ)|≤1 := by
  simpa only [green_scalar3_low, pow_zero, div_one] using
    (q1_nodal_green_entry_signal_error 3 0 (2:Fin 3) 1 (0,0)).1
example : |q1ComparisonValue (q1NodalGreenEntryThresholdBits 8)
    (q1NodalGreenEntryResult 3 8 (q1NodalGreenInput 3 2 1 (1,0)))-(1/60:ℝ)|≤1/(2:ℝ)^8 := by
  simpa only [green_scalar3_high] using
    (q1_nodal_green_entry_signal_error 3 8 (2:Fin 3) 1 (1,0)).1

#print axioms q1_nodal_green_entry_word
#print axioms q1_nodal_green_entry_signal_error
#print axioms q1_nodal_green_entry_resources
end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
