import QuantumAlgorithmResearch.QuantumMaxCutConstructive.UPMMacroPreparation
import Qatlib.Foundations.OperatorErrors.OperatorError

/-! The actual two-CNOT controlled-RY macro, preserving full phase. The
chronological order is A, CX, A-adjoint, CX; negative execution must adjoint
the entire word, not merely replace A by A-adjoint. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.UPMMacroPreparation
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- Standard sign convention RY: [[cos(t/2), -sin(t/2)], [sin(t/2), cos(t/2)]]. -/
def rotationY (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  relabelGate boolEquivFin2 (qubitEulerRotation (-t))

theorem rotationY_eq_trig (t : ℝ) :
    rotationY t = !![(Real.cos (t/2) : ℂ), -(Real.sin (t/2) : ℂ);
      (Real.sin (t/2) : ℂ), (Real.cos (t/2) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationY, relabelGate, boolEquivFin2, qubitEulerRotation,
      neg_div, Real.cos_neg, Real.sin_neg]

theorem rotationY_unitary (t : ℝ) : rotationY t ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  (relabelGate_mem_unitaryGroup _ _).mpr (qubitEulerRotation_unitary (-t))

private theorem relabel_star {I J : Type*} (e : I ≃ J) (A : Matrix I I ℂ) :
    (relabelGate e A)ᴴ = relabelGate e Aᴴ := by
  ext i j
  rfl

private theorem rotationY_star (t : ℝ) : (rotationY t)ᴴ = rotationY (-t) := by
  simp only [rotationY, relabel_star, qubitEulerRotation_conjTranspose]

private theorem rotationY_mul (s t : ℝ) : rotationY s * rotationY t = rotationY (s+t) := by
  simp only [rotationY, ← CircuitRelabel.relabelGate_mul, qubitEulerRotation_mul, neg_add]

private def targetX : Matrix (Fin 2) (Fin 2) ℂ := relabelGate boolEquivFin2 PauliX

private theorem targetX_rotationY (t : ℝ) :
    targetX * rotationY t * targetX = rotationY (-t) := by
  simp only [targetX, rotationY, ← CircuitRelabel.relabelGate_mul,
    pauliX_mul_qubitEulerRotation]

/-- Target-wire lift in the existing tensor product, with the first wire as control. -/
def targetRotationLift (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := TensorGate 1 A

theorem targetRotationLift_one :
    targetRotationLift 1 = (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := tensorGate_one

theorem targetRotationLift_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    targetRotationLift (A*B) = targetRotationLift A * targetRotationLift B := by
  simpa only [targetRotationLift, Matrix.one_mul] using
    (tensorGate_mul (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 A B).symm

theorem targetRotationLift_adjoint (A : Matrix (Fin 2) (Fin 2) ℂ) :
    targetRotationLift Aᴴ = (targetRotationLift A)ᴴ := by
  simpa only [targetRotationLift, Matrix.conjTranspose_one] using
    (tensorGate_conjTranspose (1 : Matrix (Fin 2) (Fin 2) ℂ) A).symm

theorem targetRotationLift_entry (A : Matrix (Fin 2) (Fin 2) ℂ)
    (p q : Fin 2 × Fin 2) :
    targetRotationLift A p q = if p.1 = q.1 then A p.2 q.2 else 0 := by
  by_cases h : p.1 = q.1 <;> simp [targetRotationLift, TensorGate, Matrix.one_apply, h]

theorem targetRotationLift_unitary (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    targetRotationLift A ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
  tensorGate_unitary (Submonoid.one_mem _) hA

theorem targetRotationLift_error (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖targetRotationLift A - targetRotationLift B‖ = ‖A-B‖ :=
  (l2_tensor_ancilla_error (J := Fin 2) A B).2

theorem pairCnot_adjoint : pairCnotᴴ = pairCnot := by
  ext ⟨c,i⟩ ⟨d,j⟩
  fin_cases c <;> fin_cases i <;> fin_cases d <;> fin_cases j <;>
    norm_num [pairCnot, relabelGate, CNOT, permMatrix, cnotFlip, boolEquivFin2,
      Matrix.conjTranspose_apply]

private def controlBlocks (B C : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q => if p.1 = q.1 then (if p.1 = 0 then B else C) p.2 q.2 else 0

def controlledRY (t : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  controlBlocks 1 (rotationY t)

theorem controlledRY_entry (t : ℝ) (p q : Fin 2 × Fin 2) :
    controlledRY t p q = if p.1 = q.1 then
      (if p.1 = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else rotationY t) p.2 q.2 else 0 := rfl

def controlledRotationMacro (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  pairCnot * targetRotationLift Aᴴ * pairCnot * targetRotationLift A

theorem controlledRotationMacro_chronological (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ([targetRotationLift A, pairCnot, targetRotationLift Aᴴ, pairCnot].reverse).prod =
      controlledRotationMacro A := by
  simp [controlledRotationMacro, Matrix.mul_assoc]

private theorem macro_blocks (A : Matrix (Fin 2) (Fin 2) ℂ) :
    controlledRotationMacro A = controlBlocks (Aᴴ*A) (targetX*Aᴴ*targetX*A) := by
  ext ⟨c,i⟩ ⟨d,j⟩
  fin_cases c <;> fin_cases i <;> fin_cases d <;> fin_cases j <;>
    simp [controlledRotationMacro, targetRotationLift, controlBlocks, targetX,
      TensorGate, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      pairCnot, relabelGate, CNOT, permMatrix, cnotFlip, boolEquivFin2, PauliX]

theorem controlledRotationMacro_control_zero (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (i j : Fin 2) :
    controlledRotationMacro A (0,i) (0,j) = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  have hu : Aᴴ*A = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using hA.1
  rw [macro_blocks, hu]
  simp [controlBlocks]

theorem controlledRotationMacro_ideal (t : ℝ) :
    controlledRotationMacro (rotationY (t/2)) = controlledRY t := by
  have hu : (rotationY (t/2))ᴴ * rotationY (t/2) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (rotationY_unitary (t/2)).1
  have ht : targetX * (rotationY (t/2))ᴴ * targetX * rotationY (t/2) = rotationY t := by
    rw [rotationY_star, targetX_rotationY, neg_neg, rotationY_mul]
    congr 1
    ring
  rw [macro_blocks, hu, ht]
  rfl

private theorem star_unitary (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) : Aᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose]
  simpa only [Matrix.star_eq_conjTranspose] using hA.1

theorem controlledRotationMacro_unitary (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    controlledRotationMacro A ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
  mul_mem (mul_mem (mul_mem pairCnot_unitary (targetRotationLift_unitary _ (star_unitary A hA)))
    pairCnot_unitary) (targetRotationLift_unitary A hA)

theorem controlledRotationMacro_error (A : Matrix (Fin 2) (Fin 2) ℂ) (t e : ℝ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (he : ‖A-rotationY (t/2)‖ ≤ e) :
    ‖controlledRotationMacro A-controlledRY t‖ ≤ 2*e := by
  let V := rotationY (t/2)
  have hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ := rotationY_unitary _
  have hcx : ‖pairCnot‖ ≤ 1 := l2_norm_unitary_le_one pairCnot_unitary
  have hleft : ‖pairCnot * targetRotationLift Aᴴ * pairCnot -
      pairCnot * targetRotationLift Vᴴ * pairCnot‖ ≤ ‖A-V‖ := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    have hs := l2_norm_sandwich_le pairCnot
      (targetRotationLift Aᴴ-targetRotationLift Vᴴ) pairCnot hcx hcx
    rw [targetRotationLift_error, ← Matrix.conjTranspose_sub,
      Matrix.l2_opNorm_conjTranspose] at hs
    exact hs
  have hLA : ‖pairCnot * targetRotationLift Aᴴ * pairCnot‖ ≤ 1 :=
    l2_norm_unitary_le_one (mul_mem (mul_mem pairCnot_unitary
      (targetRotationLift_unitary _ (star_unitary A hA))) pairCnot_unitary)
  have hTV : ‖targetRotationLift V‖ ≤ 1 :=
    l2_norm_unitary_le_one (targetRotationLift_unitary V hV)
  have hprod := Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing.contractive_product_error
    (pairCnot * targetRotationLift Aᴴ * pairCnot) (targetRotationLift A)
    (pairCnot * targetRotationLift Vᴴ * pairCnot) (targetRotationLift V) hLA hTV
  rw [targetRotationLift_error] at hprod
  rw [← controlledRotationMacro_ideal t]
  change ‖controlledRotationMacro A-controlledRotationMacro V‖ ≤ _
  change ‖controlledRotationMacro A-controlledRotationMacro V‖ ≤ _ at hprod
  linarith

#print axioms rotationY
#print axioms rotationY_eq_trig
#print axioms rotationY_unitary
#print axioms targetRotationLift
#print axioms targetRotationLift_one
#print axioms targetRotationLift_mul
#print axioms targetRotationLift_adjoint
#print axioms targetRotationLift_entry
#print axioms targetRotationLift_unitary
#print axioms targetRotationLift_error
#print axioms pairCnot_adjoint
#print axioms controlledRY
#print axioms controlledRY_entry
#print axioms controlledRotationMacro
#print axioms controlledRotationMacro_chronological
#print axioms controlledRotationMacro_control_zero
#print axioms controlledRotationMacro_ideal
#print axioms controlledRotationMacro_unitary
#print axioms controlledRotationMacro_error
end TrotterLongRangeResearch
