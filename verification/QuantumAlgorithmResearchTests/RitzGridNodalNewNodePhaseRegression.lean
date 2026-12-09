import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodePhase
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

/-! Consumers of the complete actual negative-column-phase word. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped Classical BigOperators
set_option autoImplicit false

private theorem check_q1_nodal_new_node_phase_matrix :
  ∀ n : ℕ,
    reflectionProgramMatrix (q1NodalNewNodePhaseSteps n)=q1NodalNewNodePhaseTarget n ∧
    (∀ x : Reg (q1NodalNewNodePhaseWidth n),
      q1NodalNewNodePhaseParity n x 0=false →
      q1NodalNewNodePhaseParity n x 1=false →
      Run (1 : Matrix (Reg (q1NodalNewNodePhaseWidth n))
          (Reg (q1NodalNewNodePhaseWidth n)) ℂ)
        (reflectionCompile (q1NodalNewNodePhaseSteps n)) (Qatlib.Foundations.PureStateMath.Ket x)=Qatlib.Foundations.PureStateMath.Ket x) :=
  q1_nodal_new_node_phase_matrix

private theorem check_q1_nodal_new_node_phase_resources :
  (∀ n : ℕ,
    let gs := q1NodalNewNodePhaseSteps n
    reflectionLegal gs ∧
      reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1NodalNewNodePhaseWidth n)) ℂ ∧
      QueryCount (reflectionCompile gs)=0 ∧
      GateCount (reflectionCompile gs)=gs.length ∧
      gs.length=10*n ∧ q1NodalNewNodePhaseWidth n=2*n+2) ∧
  q1NodalNewNodePhaseSteps 0=[] ∧
  q1NodalNewNodePhaseTarget 0=1 :=
  q1_nodal_new_node_phase_resources

private theorem check_q1_nodal_new_node_phase_original_column :
  ∀ (n : ℕ) (k : Fin (2^n) × Fin (2^n)) (d : Fin 3),
    let x := q1NodalNewNodePhaseInput n k d
    q1NodalNewNodePhaseRawValue n x=q1NodalNewNodeColumnPhase (2^n) k d ∧
    Run (1 : Matrix (Reg (q1NodalNewNodePhaseWidth n))
        (Reg (q1NodalNewNodePhaseWidth n)) ℂ)
      (reflectionCompile (q1NodalNewNodePhaseSteps n)) (Qatlib.Foundations.PureStateMath.Ket x)=
      q1NodalNewNodeColumnPhase (2^n) k d • Qatlib.Foundations.PureStateMath.Ket x :=
  q1_nodal_new_node_phase_original_column

-- Empty actual word fixes every two-bit state, including all four parities.
example (x : Reg (q1NodalNewNodePhaseWidth 0)) :
    Run (1 : Matrix (Reg (q1NodalNewNodePhaseWidth 0))
        (Reg (q1NodalNewNodePhaseWidth 0)) ℂ)
      (reflectionCompile (q1NodalNewNodePhaseSteps 0)) (Qatlib.Foundations.PureStateMath.Ket x)=Qatlib.Foundations.PureStateMath.Ket x := by
  rw [run_reflectionCompile,(q1_nodal_new_node_phase_matrix 0).1,
    q1_nodal_new_node_phase_resources.2.2]
  simp [ApplyGate]

-- The p00 identity applies to arbitrary raw frequency bits, including off any
-- separate arithmetic-register padding convention.
private def phaseRaw00 (n : ℕ) (a b : Reg n) : Reg (q1NodalNewNodePhaseWidth n) :=
  fun i => if hi : i.val<n then a ⟨i.val,hi⟩
    else if hi : i.val<2*n then b ⟨i.val-n,by omega⟩ else false

example (n : ℕ) (a b : Reg n) :
    Run (1 : Matrix (Reg (q1NodalNewNodePhaseWidth n))
        (Reg (q1NodalNewNodePhaseWidth n)) ℂ)
      (reflectionCompile (q1NodalNewNodePhaseSteps n)) (Qatlib.Foundations.PureStateMath.Ket (phaseRaw00 n a b))=
      Qatlib.Foundations.PureStateMath.Ket (phaseRaw00 n a b) := by
  apply (q1_nodal_new_node_phase_matrix n).2
  · have h : ¬2*n<n := by omega
    simp [q1NodalNewNodePhaseParity,q1NodalNewNodePhaseParityWire,phaseRaw00,h]
  · have h0 : ¬2*n+1<n := by omega
    have h1 : ¬2*n+1<2*n := by omega
    simp [q1NodalNewNodePhaseParity,q1NodalNewNodePhaseParityWire,phaseRaw00,h0,h1]

private theorem phaseN1NegI :
    q1NodalNewNodeColumnPhase (2^1) (0,1) 0 = -Complex.I := by
  have ha : (q1NodalNewNodeColumnAngle (2^1) (0,1) 0 : ℂ)=-(Real.pi:ℂ)/2 := by
    norm_num [q1NodalNewNodeColumnAngle,q1DetailIndex]
  unfold q1NodalNewNodeColumnPhase
  rw [ha,Complex.exp_neg_pi_div_two_mul_I]

-- p01, k=(0,1), N2 gives negative i in the actual execution.
example :
    Run (1 : Matrix (Reg (q1NodalNewNodePhaseWidth 1))
        (Reg (q1NodalNewNodePhaseWidth 1)) ℂ)
      (reflectionCompile (q1NodalNewNodePhaseSteps 1))
      (Qatlib.Foundations.PureStateMath.Ket (q1NodalNewNodePhaseInput 1 (0,1) 0))=
      (-Complex.I) • Qatlib.Foundations.PureStateMath.Ket (q1NodalNewNodePhaseInput 1 (0,1) 0) := by
  have h := (q1_nodal_new_node_phase_original_column 1 (0,1) 0).2
  simpa only [phaseN1NegI] using h

-- The positive-sign replacement is observably a different diagonal entry.
example : reflectionProgramMatrix (q1NodalNewNodePhaseSteps 1)
      (q1NodalNewNodePhaseInput 1 (0,1) 0) (q1NodalNewNodePhaseInput 1 (0,1) 0) ≠
      Complex.I := by
  rw [(q1_nodal_new_node_phase_matrix 1).1,q1NodalNewNodePhaseTarget,
    Matrix.diagonal_apply,ite_eq_left rfl,
    (q1_nodal_new_node_phase_original_column 1 (0,1) 0).1,phaseN1NegI]
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi

private theorem phaseN2Quarter :
    q1NodalNewNodeColumnPhase (2^2) (1,0) 1=
      Complex.exp (((-Real.pi/4:ℝ):ℂ)*Complex.I) := by
  have ha : q1NodalNewNodeColumnAngle (2^2) (1,0) 1=-Real.pi/4 := by
    norm_num [q1NodalNewNodeColumnAngle,q1DetailIndex]
  simp only [q1NodalNewNodeColumnPhase,ha]

private theorem phaseN2OtherColumn : q1NodalNewNodeColumnPhase (2^2) (1,0) 0=1 := by
  norm_num [q1NodalNewNodeColumnPhase,q1NodalNewNodeColumnAngle,q1DetailIndex]

-- Same N4 and k, two different original parity columns (01 versus 10).
example :
    Run (1 : Matrix (Reg (q1NodalNewNodePhaseWidth 2))
        (Reg (q1NodalNewNodePhaseWidth 2)) ℂ)
      (reflectionCompile (q1NodalNewNodePhaseSteps 2))
      (Qatlib.Foundations.PureStateMath.Ket (q1NodalNewNodePhaseInput 2 (1,0) 0))=
      Qatlib.Foundations.PureStateMath.Ket (q1NodalNewNodePhaseInput 2 (1,0) 0) := by
  have h := (q1_nodal_new_node_phase_original_column 2 (1,0) 0).2
  simpa only [phaseN2OtherColumn,one_smul] using h

example :
    Run (1 : Matrix (Reg (q1NodalNewNodePhaseWidth 2))
        (Reg (q1NodalNewNodePhaseWidth 2)) ℂ)
      (reflectionCompile (q1NodalNewNodePhaseSteps 2))
      (Qatlib.Foundations.PureStateMath.Ket (q1NodalNewNodePhaseInput 2 (1,0) 1))=
      Complex.exp (((-Real.pi/4:ℝ):ℂ)*Complex.I) •
        Qatlib.Foundations.PureStateMath.Ket (q1NodalNewNodePhaseInput 2 (1,0) 1) := by
  have h := (q1_nodal_new_node_phase_original_column 2 (1,0) 1).2
  simpa only [phaseN2Quarter] using h

-- The physical N4 diagonal has a nonzero imaginary part, so retaining only
-- real signs would fail the original column target.
example : (reflectionProgramMatrix (q1NodalNewNodePhaseSteps 2)
      (q1NodalNewNodePhaseInput 2 (1,0) 1) (q1NodalNewNodePhaseInput 2 (1,0) 1)).im ≠ 0 := by
  rw [(q1_nodal_new_node_phase_matrix 2).1,q1NodalNewNodePhaseTarget,
    Matrix.diagonal_apply,ite_eq_left rfl,
    (q1_nodal_new_node_phase_original_column 2 (1,0) 1).1,phaseN2Quarter,
    Complex.exp_ofReal_mul_I_im,neg_div,Real.sin_neg,Real.sin_pi_div_four]
  have hs : 0<Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

-- Full raw-register diagonality, independently of the canonical input-word map.
example (n : ℕ) (x y : Reg (q1NodalNewNodePhaseWidth n)) (hxy : x≠y) :
    reflectionProgramMatrix (q1NodalNewNodePhaseSteps n) x y=0 := by
  rw [(q1_nodal_new_node_phase_matrix n).1,q1NodalNewNodePhaseTarget]
  simp only [Matrix.diagonal_apply,ite_eq_right hxy]

-- Resource use reads the same complete physical word, including the n0 boundary.
example : GateCount (reflectionCompile (q1NodalNewNodePhaseSteps 0))=0 ∧
    q1NodalNewNodePhaseWidth 0=2 := by
  have h := q1_nodal_new_node_phase_resources.1 0
  constructor
  · rw [h.2.2.2.1,h.2.2.2.2.1]
  · rfl

example : GateCount (reflectionCompile (q1NodalNewNodePhaseSteps 2))=20 ∧
    q1NodalNewNodePhaseWidth 2=6 := by
  have h := q1_nodal_new_node_phase_resources.1 2
  constructor
  · rw [h.2.2.2.1,h.2.2.2.2.1]
  · rfl

#print axioms q1_nodal_new_node_phase_matrix
#print axioms q1_nodal_new_node_phase_resources
#print axioms q1_nodal_new_node_phase_original_column

end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
