import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeControlledWord

/-! Standard full-phase RZ and its actual two-CNOT Gaussian-word consumer.
This is a rotation companion, not a general U(4)/U(8) synthesis backend. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.UPMMacroPreparation
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- Standard RZ, retaining the global phase omitted by `Qatlib.Foundations.PureStateMath.Rz`. -/
def rotationZ (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  relabelGate boolEquivFin2 (qubitEulerPhase (-t))

theorem rotationZ_eq_exp (t : ℝ) :
    rotationZ t = !![Complex.exp ((-(t/2 : ℝ) : ℂ)*Complex.I), 0;
      0, Complex.exp (((t/2 : ℝ) : ℂ)*Complex.I)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationZ, relabelGate, boolEquivFin2, qubitEulerPhase_ff,
      qubitEulerPhase_ft, qubitEulerPhase_tf, qubitEulerPhase_tt, neg_div]

theorem rotationZ_unitary (t : ℝ) : rotationZ t ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  (relabelGate_mem_unitaryGroup _ _).mpr (qubitEulerPhase_unitary (-t))

private theorem relabel_star_z {I J : Type*} (e : I ≃ J) (A : Matrix I I ℂ) :
    (relabelGate e A)ᴴ = relabelGate e Aᴴ := by ext i j; rfl

theorem rotationZ_adjoint (t : ℝ) : (rotationZ t)ᴴ = rotationZ (-t) := by
  simp only [rotationZ, relabel_star_z, qubitEulerPhase_conjTranspose]

private theorem rotationZ_mul (s t : ℝ) : rotationZ s * rotationZ t = rotationZ (s+t) := by
  simp only [rotationZ, ← CircuitRelabel.relabelGate_mul, qubitEulerPhase_mul, neg_add]

private def rzTargetX : Matrix (Fin 2) (Fin 2) ℂ := relabelGate boolEquivFin2 PauliX

private theorem targetX_rotationZ (t : ℝ) :
    rzTargetX * rotationZ t * rzTargetX = rotationZ (-t) := by
  simp only [rzTargetX, rotationZ, ← CircuitRelabel.relabelGate_mul,
    pauliX_mul_qubitEulerPhase]

def controlledRZ (t : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q => if p.1 = q.1 then
    (if p.1 = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else rotationZ t) p.2 q.2 else 0

theorem controlledRZ_entry (t : ℝ) (p q : Fin 2 × Fin 2) :
    controlledRZ t p q = if p.1 = q.1 then
      (if p.1 = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else rotationZ t) p.2 q.2 else 0 := rfl

private def zControlBlocks (B C : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q => if p.1 = q.1 then (if p.1 = 0 then B else C) p.2 q.2 else 0

private theorem z_macro_blocks (A : Matrix (Fin 2) (Fin 2) ℂ) :
    controlledRotationMacro A = zControlBlocks (Aᴴ*A) (rzTargetX*Aᴴ*rzTargetX*A) := by
  ext ⟨c,i⟩ ⟨d,j⟩
  fin_cases c <;> fin_cases i <;> fin_cases d <;> fin_cases j <;>
    simp [controlledRotationMacro, targetRotationLift, zControlBlocks, rzTargetX,
      TensorGate, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      pairCnot, relabelGate, CNOT, permMatrix, cnotFlip, boolEquivFin2, PauliX]

theorem controlledRotationMacro_z_ideal (t : ℝ) :
    controlledRotationMacro (rotationZ (t/2)) = controlledRZ t := by
  have hu : (rotationZ (t/2))ᴴ * rotationZ (t/2) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (rotationZ_unitary (t/2)).1
  have ht : rzTargetX * (rotationZ (t/2))ᴴ * rzTargetX * rotationZ (t/2) = rotationZ t := by
    rw [rotationZ_adjoint, targetX_rotationZ, neg_neg, rotationZ_mul]
    congr 1
    ring
  rw [z_macro_blocks, hu, ht]
  rfl

/-- The actual macro is Lipschitz in its single-qubit implementation, with
the same letter used in forward and adjoint positions. -/
theorem controlledRotationMacro_perturbation (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖controlledRotationMacro A-controlledRotationMacro B‖ ≤ 2*‖A-B‖ := by
  have hstar : Aᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    simpa only [Matrix.star_eq_conjTranspose] using hA.1
  have hcx : ‖pairCnot‖ ≤ 1 := l2_norm_unitary_le_one pairCnot_unitary
  have hleft : ‖pairCnot*targetRotationLift Aᴴ*pairCnot-
      pairCnot*targetRotationLift Bᴴ*pairCnot‖ ≤ ‖A-B‖ := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    have h := l2_norm_sandwich_le pairCnot
      (targetRotationLift Aᴴ-targetRotationLift Bᴴ) pairCnot hcx hcx
    rw [targetRotationLift_error, ← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose] at h
    exact h
  have hLA : ‖pairCnot*targetRotationLift Aᴴ*pairCnot‖ ≤ 1 :=
    l2_norm_unitary_le_one (mul_mem (mul_mem pairCnot_unitary
      (targetRotationLift_unitary _ hstar)) pairCnot_unitary)
  have hTB : ‖targetRotationLift B‖ ≤ 1 :=
    l2_norm_unitary_le_one (targetRotationLift_unitary B hB)
  have h := Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing.contractive_product_error
    (pairCnot*targetRotationLift Aᴴ*pairCnot) (targetRotationLift A)
    (pairCnot*targetRotationLift Bᴴ*pairCnot) (targetRotationLift B) hLA hTB
  rw [targetRotationLift_error] at h
  change ‖controlledRotationMacro A-controlledRotationMacro B‖ ≤ _ at h
  linarith

theorem controlledRotationMacro_z_error (A : Matrix (Fin 2) (Fin 2) ℂ) (t e : ℝ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (he : ‖A-rotationZ (t/2)‖ ≤ e) :
    ‖controlledRotationMacro A-controlledRZ t‖ ≤ 2*e := by
  rw [← controlledRotationMacro_z_ideal]
  exact (controlledRotationMacro_perturbation A (rotationZ (t/2)) hA
    (rotationZ_unitary _)).trans (mul_le_mul_of_nonneg_left he (by norm_num))

theorem controlledRZ_adjoint (t : ℝ) : (controlledRZ t)ᴴ = controlledRZ (-t) := by
  ext ⟨c,i⟩ ⟨d,j⟩
  fin_cases c <;> fin_cases d <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, controlledRZ_entry, rotationZ_eq_exp,
      ← Complex.exp_conj, neg_div, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]

theorem controlledGaussianWord_z_error (word : List (Fin 4)) (t e : ℝ)
    (he : ‖gaussianWordMatrix word-rotationZ (t/2)‖ ≤ e) :
    ‖gaussianPairWordMatrix (controlledGaussianWord word)-controlledRZ t‖ ≤ 2*e := by
  rw [controlledGaussianWord_matrix]
  exact controlledRotationMacro_z_error _ t e (gaussianWordMatrix_unitary word) he

theorem controlledGaussianWord_z_inverse_error (word : List (Fin 4)) (t e : ℝ)
    (he : ‖gaussianWordMatrix word-rotationZ (t/2)‖ ≤ e) :
    ‖gaussianPairWordMatrix (gaussianPairInverseWord (controlledGaussianWord word))-
      controlledRZ (-t)‖ ≤ 2*e := by
  rw [gaussianPairWordMatrix_inverse, ← controlledRZ_adjoint,
    ← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
  exact controlledGaussianWord_z_error word t e he

theorem gaussianUZ_adjoint_rotationZ :
    gaussianUZᴴ = rotationZ (gaussianExactAngle/2) := by
  have hs : Real.sqrt (1+(4/3 : ℝ)^2) = 5/3 := by
    rw [show 1+(4/3 : ℝ)^2=(5/3 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp : Complex.exp ((Real.arctan (4/3) : ℂ)*Complex.I) = (3+4*Complex.I)/5 := by
    rw [Complex.exp_ofReal_mul_I]
    norm_num [Real.sin_arctan, Real.cos_arctan, hs]
    ring
  have hn : Complex.exp (-(Real.arctan (4/3) : ℂ)*Complex.I) = (3-4*Complex.I)/5 := by
    rw [← Complex.ofReal_neg, Complex.exp_ofReal_mul_I]
    norm_num [Real.cos_neg, Real.sin_neg, Real.sin_arctan, Real.cos_arctan, hs]
    ring
  rw [rotationZ_eq_exp, show (gaussianExactAngle/2)/2 = Real.arctan (4/3) by
    unfold gaussianExactAngle; ring]
  ext i j
  fin_cases i <;> fin_cases j
  · change star ((3+4*Complex.I)/5) =
      Complex.exp (-(Real.arctan (4/3) : ℂ)*Complex.I)
    rw [hn]
    norm_num
    ring
  · change star (0 : ℂ) = 0
    simp
  · change star (0 : ℂ) = 0
    simp
  · change star ((3-4*Complex.I)/5) =
      Complex.exp ((Real.arctan (4/3) : ℂ)*Complex.I)
    rw [hp]
    norm_num

/-- The existing Gaussian word constructor and its existing count theorems
give a nonzero exact full-phase controlled-RZ witness. -/
theorem controlledGaussianWord_exact_UZAdjoint :
    gaussianPairWordMatrix (controlledGaussianWord [2]) = controlledRZ gaussianExactAngle ∧
      gaussianPairWordMatrix (gaussianPairInverseWord (controlledGaussianWord [2])) =
        controlledRZ (-gaussianExactAngle) ∧
      (controlledGaussianWord [2]).length = 4 ∧
      gaussianPairCXCount (controlledGaussianWord [2]) = 2 ∧ 0 < gaussianExactAngle := by
  have hm : gaussianPairWordMatrix (controlledGaussianWord [2]) = controlledRZ gaussianExactAngle := by
    rw [controlledGaussianWord_matrix, gaussianWordMatrix_cons, gaussianWordMatrix_nil, one_mul]
    change controlledRotationMacro gaussianUZᴴ = _
    rw [gaussianUZ_adjoint_rotationZ]
    exact controlledRotationMacro_z_ideal _
  refine ⟨hm, ?_, ?_, controlledGaussianWord_cx_count _, gaussianExactAngle_pos⟩
  · rw [gaussianPairWordMatrix_inverse, hm, controlledRZ_adjoint]
  · norm_num [controlledGaussianWord_length]

#print axioms rotationZ
#print axioms rotationZ_eq_exp
#print axioms rotationZ_unitary
#print axioms rotationZ_adjoint
#print axioms controlledRZ
#print axioms controlledRZ_entry
#print axioms controlledRotationMacro_z_ideal
#print axioms controlledRotationMacro_perturbation
#print axioms controlledRotationMacro_z_error
#print axioms controlledRZ_adjoint
#print axioms controlledGaussianWord_z_error
#print axioms controlledGaussianWord_z_inverse_error
#print axioms gaussianUZ_adjoint_rotationZ
#print axioms controlledGaussianWord_exact_UZAdjoint
end TrotterLongRangeResearch
