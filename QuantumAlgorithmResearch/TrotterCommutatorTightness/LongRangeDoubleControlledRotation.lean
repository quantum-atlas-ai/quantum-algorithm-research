import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeControlledZRotation

/-! The actual three-wire Gray-code macro, preserving the complete phase.
The coordinates are ((control zero, control one), target). -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical BigOperators Matrix.Norms.L2Operator

abbrev TripleWire := (Fin 2 × Fin 2) × Fin 2

private def ccFamily (F : (Fin 2 × Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix TripleWire TripleWire ℂ :=
  fun p q => if p.1 = q.1 then F p.1 p.2 q.2 else 0

private theorem ccFamily_mul (F G : (Fin 2 × Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    ccFamily F * ccFamily G = ccFamily (fun c => F c * G c) := by
  ext ⟨c,i⟩ ⟨d,j⟩
  by_cases h : c=d
  · subst d
    simp [ccFamily, Matrix.mul_apply, Fintype.sum_prod_type]
  · simp [ccFamily, Matrix.mul_apply, Fintype.sum_prod_type, h]

private theorem ccFamily_one : ccFamily (fun _ => 1) = (1 : Matrix TripleWire TripleWire ℂ) := by
  ext ⟨c,i⟩ ⟨d,j⟩
  by_cases h : c=d <;> simp [ccFamily, Matrix.one_apply, h]

private theorem ccFamily_adjoint (F : (Fin 2 × Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    (ccFamily F)ᴴ = ccFamily (fun c => (F c)ᴴ) := by
  ext ⟨c,i⟩ ⟨d,j⟩
  by_cases h : c=d
  · subst d; simp [ccFamily, Matrix.conjTranspose_apply]
  · simp [ccFamily, Matrix.conjTranspose_apply, h, Ne.symm h]

private theorem ccFamily_unitary (F : (Fin 2 × Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (hF : ∀ c, F c ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ccFamily F ∈ Matrix.unitaryGroup TripleWire ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ccFamily_adjoint, ccFamily_mul]
  have he : (fun c => F c * (F c)ᴴ) = fun _ => 1 := by
    funext c
    simpa only [Matrix.star_eq_conjTranspose] using (hF c).2
  rw [he, ccFamily_one]

def tripleTargetLift (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix TripleWire TripleWire ℂ := TensorGate 1 A

private theorem tripleTargetLift_family (A : Matrix (Fin 2) (Fin 2) ℂ) :
    tripleTargetLift A = ccFamily (fun _ => A) := by
  ext ⟨c,i⟩ ⟨d,j⟩
  by_cases h : c=d <;> simp [tripleTargetLift, ccFamily, TensorGate, h]

theorem tripleTargetLift_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    tripleTargetLift (A*B) = tripleTargetLift A * tripleTargetLift B := by
  simp only [tripleTargetLift_family, ccFamily_mul]

theorem tripleTargetLift_one : tripleTargetLift 1 = 1 := by
  rw [tripleTargetLift_family, ccFamily_one]

theorem tripleTargetLift_adjoint (A : Matrix (Fin 2) (Fin 2) ℂ) :
    tripleTargetLift Aᴴ = (tripleTargetLift A)ᴴ := by
  simp only [tripleTargetLift_family, ccFamily_adjoint]

theorem tripleTargetLift_unitary (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    tripleTargetLift A ∈ Matrix.unitaryGroup TripleWire ℂ :=
  tensorGate_unitary (Submonoid.one_mem _) hA

theorem tripleTargetLift_error (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖tripleTargetLift A-tripleTargetLift B‖ = ‖A-B‖ :=
  (l2_tensor_ancilla_error (J := Fin 2 × Fin 2) A B).2

private def ccX : Matrix (Fin 2) (Fin 2) ℂ := relabelGate boolEquivFin2 PauliX

private theorem ccX_unitary : ccX ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  (relabelGate_mem_unitaryGroup _ _).mpr pauliX_unitary

private theorem ccX_sq : ccX*ccX=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ccX, relabelGate, boolEquivFin2, PauliX, permMatrix,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- Directed CX from the first control coordinate to the target. -/
def tripleCnot0 : Matrix TripleWire TripleWire ℂ :=
  ccFamily (fun c => if c.1=0 then 1 else ccX)

/-- Directed CX from the second control coordinate to the target. -/
def tripleCnot1 : Matrix TripleWire TripleWire ℂ :=
  ccFamily (fun c => if c.2=0 then 1 else ccX)

/-- The second-control CX is the existing physical pair-CX with a spectator. -/
theorem tripleCnot1_pair :
    tripleCnot1 = relabelGate (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin 2)).symm
      (TensorGate (1 : Matrix (Fin 2) (Fin 2) ℂ)
        QuantumAlgorithmResearch.QuantumMaxCutConstructive.UPMMacroPreparation.pairCnot) := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
  fin_cases a <;> fin_cases b <;> fin_cases i <;>
    fin_cases c <;> fin_cases d <;> fin_cases j <;>
    norm_num [tripleCnot1, ccFamily, ccX, relabelGate, TensorGate,
      QuantumAlgorithmResearch.QuantumMaxCutConstructive.UPMMacroPreparation.pairCnot,
      CNOT, PauliX, permMatrix, cnotFlip, boolEquivFin2]

/-- Exchanging the two control coordinates gives the first-control CX. -/
theorem tripleCnot0_swap :
    tripleCnot0 = relabelGate
      (Equiv.prodCongr (Equiv.prodComm (Fin 2) (Fin 2)) (Equiv.refl (Fin 2))) tripleCnot1 := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
  by_cases h0 : a=c <;> by_cases h1 : b=d <;>
    simp [tripleCnot0, tripleCnot1, ccFamily, relabelGate, h0, h1]

theorem tripleCnot0_unitary : tripleCnot0 ∈ Matrix.unitaryGroup TripleWire ℂ := by
  apply ccFamily_unitary
  intro c
  split_ifs
  · exact Submonoid.one_mem _
  · exact ccX_unitary

theorem tripleCnot1_unitary : tripleCnot1 ∈ Matrix.unitaryGroup TripleWire ℂ := by
  apply ccFamily_unitary
  intro c
  split_ifs
  · exact Submonoid.one_mem _
  · exact ccX_unitary

private def tripleGrayHalf (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix TripleWire TripleWire ℂ :=
  tripleCnot0 * tripleTargetLift Aᴴ * tripleCnot1 * tripleTargetLift A

/-- Chronological A,CX1,A-adjoint,CX0,A,CX1,A-adjoint,CX0. -/
def doubleControlledRotationMacro (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix TripleWire TripleWire ℂ := tripleGrayHalf A * tripleGrayHalf A

theorem doubleControlledRotationMacro_chronological (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ([tripleTargetLift A,tripleCnot1,tripleTargetLift Aᴴ,tripleCnot0,
      tripleTargetLift A,tripleCnot1,tripleTargetLift Aᴴ,tripleCnot0].reverse).prod =
      doubleControlledRotationMacro A := by
  simp [doubleControlledRotationMacro, tripleGrayHalf, Matrix.mul_assoc]

private theorem cc_star_unitary (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    Aᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose]
  simpa only [Matrix.star_eq_conjTranspose] using hA.1

private theorem tripleGrayHalf_unitary (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    tripleGrayHalf A ∈ Matrix.unitaryGroup TripleWire ℂ :=
  mul_mem (mul_mem (mul_mem tripleCnot0_unitary
    (tripleTargetLift_unitary _ (cc_star_unitary A hA))) tripleCnot1_unitary)
    (tripleTargetLift_unitary A hA)

theorem doubleControlledRotationMacro_unitary (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    doubleControlledRotationMacro A ∈ Matrix.unitaryGroup TripleWire ℂ :=
  mul_mem (tripleGrayHalf_unitary A hA) (tripleGrayHalf_unitary A hA)

private theorem cc_unitary_right (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) : A*Aᴴ=1 := by
  simpa only [Matrix.star_eq_conjTranspose] using hA.2

private theorem cc_unitary_left (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) : Aᴴ*A=1 := by
  simpa only [Matrix.star_eq_conjTranspose] using hA.1

theorem doubleControlledRotationMacro_blocks (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    doubleControlledRotationMacro A = ccFamily (fun c =>
      if c=(1,1) then (ccX*Aᴴ*ccX*A)*(ccX*Aᴴ*ccX*A) else 1) := by
  have hr (B : Matrix (Fin 2) (Fin 2) ℂ) : A*(Aᴴ*B)=B := by
    rw [← Matrix.mul_assoc, cc_unitary_right A hA, Matrix.one_mul]
  have hx (B : Matrix (Fin 2) (Fin 2) ℂ) : ccX*(ccX*B)=B := by
    rw [← Matrix.mul_assoc, ccX_sq, Matrix.one_mul]
  simp only [doubleControlledRotationMacro, tripleGrayHalf, tripleCnot0, tripleCnot1,
    tripleTargetLift_family, ccFamily_mul]
  congr 1
  funext ⟨c,d⟩
  fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_assoc, cc_unitary_left A hA, hr, hx, ccX_sq]

def doubleControlledRY (t : ℝ) : Matrix TripleWire TripleWire ℂ :=
  ccFamily (fun c => if c=(1,1) then rotationY t else 1)

def doubleControlledRZ (t : ℝ) : Matrix TripleWire TripleWire ℂ :=
  ccFamily (fun c => if c=(1,1) then rotationZ t else 1)

private theorem cc_active_block (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    controlledRotationMacro A (1,i) (1,j) = (ccX*Aᴴ*ccX*A) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [controlledRotationMacro, targetRotationLift, ccX, TensorGate,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      QuantumAlgorithmResearch.QuantumMaxCutConstructive.UPMMacroPreparation.pairCnot,
      relabelGate, CNOT, permMatrix, cnotFlip, boolEquivFin2, PauliX]

private theorem cc_rotationY_mul (s t : ℝ) : rotationY s*rotationY t=rotationY (s+t) := by
  simp only [rotationY, ← CircuitRelabel.relabelGate_mul, qubitEulerRotation_mul, neg_add]

private theorem cc_rotationZ_mul (s t : ℝ) : rotationZ s*rotationZ t=rotationZ (s+t) := by
  simp only [rotationZ, ← CircuitRelabel.relabelGate_mul, qubitEulerPhase_mul, neg_add]

theorem doubleControlledRotationMacro_y_ideal (t : ℝ) :
    doubleControlledRotationMacro (rotationY (t/4)) = doubleControlledRY t := by
  have hb : ccX*(rotationY (t/4))ᴴ*ccX*rotationY (t/4) = rotationY (t/2) := by
    ext i j
    rw [← cc_active_block]
    have h := congrArg (fun M => M (1,i) (1,j)) (controlledRotationMacro_ideal (t/2))
    simpa [controlledRY_entry, show (t/2)/2=t/4 by ring] using h
  rw [doubleControlledRotationMacro_blocks _ (rotationY_unitary _), hb]
  simp only [cc_rotationY_mul, show t/2+t/2=t by ring, doubleControlledRY]

theorem doubleControlledRotationMacro_z_ideal (t : ℝ) :
    doubleControlledRotationMacro (rotationZ (t/4)) = doubleControlledRZ t := by
  have hb : ccX*(rotationZ (t/4))ᴴ*ccX*rotationZ (t/4) = rotationZ (t/2) := by
    ext i j
    rw [← cc_active_block]
    have h := congrArg (fun M => M (1,i) (1,j)) (controlledRotationMacro_z_ideal (t/2))
    simpa [controlledRZ_entry, show (t/2)/2=t/4 by ring] using h
  rw [doubleControlledRotationMacro_blocks _ (rotationZ_unitary _), hb]
  simp only [cc_rotationZ_mul, show t/2+t/2=t by ring, doubleControlledRZ]

private theorem tripleGrayHalf_perturbation (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖tripleGrayHalf A-tripleGrayHalf B‖ ≤ 2*‖A-B‖ := by
  have h0 : ‖tripleCnot0‖ ≤ 1 := l2_norm_unitary_le_one tripleCnot0_unitary
  have h1 : ‖tripleCnot1‖ ≤ 1 := l2_norm_unitary_le_one tripleCnot1_unitary
  have hl : ‖tripleCnot0*tripleTargetLift Aᴴ*tripleCnot1-
      tripleCnot0*tripleTargetLift Bᴴ*tripleCnot1‖ ≤ ‖A-B‖ := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    have h := l2_norm_sandwich_le tripleCnot0
      (tripleTargetLift Aᴴ-tripleTargetLift Bᴴ) tripleCnot1 h0 h1
    rw [tripleTargetLift_error, ← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose] at h
    exact h
  have hLA : ‖tripleCnot0*tripleTargetLift Aᴴ*tripleCnot1‖ ≤ 1 :=
    l2_norm_unitary_le_one (mul_mem (mul_mem tripleCnot0_unitary
      (tripleTargetLift_unitary _ (cc_star_unitary A hA))) tripleCnot1_unitary)
  have hTB : ‖tripleTargetLift B‖ ≤ 1 :=
    l2_norm_unitary_le_one (tripleTargetLift_unitary B hB)
  have h := Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing.contractive_product_error
    (tripleCnot0*tripleTargetLift Aᴴ*tripleCnot1) (tripleTargetLift A)
    (tripleCnot0*tripleTargetLift Bᴴ*tripleCnot1) (tripleTargetLift B) hLA hTB
  rw [tripleTargetLift_error] at h
  change ‖tripleGrayHalf A-tripleGrayHalf B‖ ≤ _ at h
  linarith

theorem doubleControlledRotationMacro_perturbation (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖doubleControlledRotationMacro A-doubleControlledRotationMacro B‖ ≤ 4*‖A-B‖ := by
  have ha := l2_norm_unitary_le_one (tripleGrayHalf_unitary A hA)
  have hb := l2_norm_unitary_le_one (tripleGrayHalf_unitary B hB)
  have h := Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing.contractive_product_error
    (tripleGrayHalf A) (tripleGrayHalf A) (tripleGrayHalf B) (tripleGrayHalf B) ha hb
  change ‖doubleControlledRotationMacro A-doubleControlledRotationMacro B‖ ≤ _ at h
  linarith [tripleGrayHalf_perturbation A B hA hB]

theorem doubleControlledRotationMacro_y_error (A : Matrix (Fin 2) (Fin 2) ℂ) (t e : ℝ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (he : ‖A-rotationY (t/4)‖ ≤ e) :
    ‖doubleControlledRotationMacro A-doubleControlledRY t‖ ≤ 4*e := by
  rw [← doubleControlledRotationMacro_y_ideal]
  exact (doubleControlledRotationMacro_perturbation A (rotationY (t/4)) hA
    (rotationY_unitary _)).trans (mul_le_mul_of_nonneg_left he (by norm_num))

theorem doubleControlledRotationMacro_z_error (A : Matrix (Fin 2) (Fin 2) ℂ) (t e : ℝ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (he : ‖A-rotationZ (t/4)‖ ≤ e) :
    ‖doubleControlledRotationMacro A-doubleControlledRZ t‖ ≤ 4*e := by
  rw [← doubleControlledRotationMacro_z_ideal]
  exact (doubleControlledRotationMacro_perturbation A (rotationZ (t/4)) hA
    (rotationZ_unitary _)).trans (mul_le_mul_of_nonneg_left he (by norm_num))

theorem doubleControlledRotationMacro_inactive (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (c : Fin 2 × Fin 2)
    (hc : c ≠ (1,1)) (i j : Fin 2) :
    doubleControlledRotationMacro A (c,i) (c,j) = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  rw [doubleControlledRotationMacro_blocks A hA]
  simp [ccFamily, hc]

theorem doubleControlledRY_entry (t : ℝ) (p q : TripleWire) :
    doubleControlledRY t p q = if p.1=q.1 then
      (if p.1=(1,1) then rotationY t else 1) p.2 q.2 else 0 := rfl

theorem doubleControlledRZ_entry (t : ℝ) (p q : TripleWire) :
    doubleControlledRZ t p q = if p.1=q.1 then
      (if p.1=(1,1) then rotationZ t else 1) p.2 q.2 else 0 := rfl

private theorem ccX_adjoint : ccXᴴ=ccX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ccX, relabelGate, boolEquivFin2, PauliX, permMatrix,
      Matrix.conjTranspose_apply]

theorem tripleCnot0_adjoint : tripleCnot0ᴴ=tripleCnot0 := by
  rw [tripleCnot0, ccFamily_adjoint]
  congr 1
  funext c
  split_ifs <;> simp [ccX_adjoint]

theorem tripleCnot1_adjoint : tripleCnot1ᴴ=tripleCnot1 := by
  rw [tripleCnot1, ccFamily_adjoint]
  congr 1
  funext c
  split_ifs <;> simp [ccX_adjoint]

/-- A Gaussian letter on target two, or a CX from control zero or one. -/
def gaussianTripleGateMatrix : Sum (Fin 4) (Fin 2) → Matrix TripleWire TripleWire ℂ
  | .inl i => tripleTargetLift (gaussianGateMatrix i)
  | .inr c => if c=0 then tripleCnot0 else tripleCnot1

def gaussianTripleWordMatrix (word : List (Sum (Fin 4) (Fin 2))) :
    Matrix TripleWire TripleWire ℂ :=
  (word.reverse.map gaussianTripleGateMatrix).prod

def gaussianTripleAdjointLabel : Sum (Fin 4) (Fin 2) → Sum (Fin 4) (Fin 2)
  | .inl i => .inl (gaussianAdjointLabel i)
  | .inr c => .inr c

def gaussianTripleInverseWord (word : List (Sum (Fin 4) (Fin 2))) :
    List (Sum (Fin 4) (Fin 2)) := word.reverse.map gaussianTripleAdjointLabel

def gaussianTripleCXCount : List (Sum (Fin 4) (Fin 2)) → ℕ
  | [] => 0
  | .inl _ :: word => gaussianTripleCXCount word
  | .inr _ :: word => gaussianTripleCXCount word+1

private def doubleControlledGaussianHalfWord (word : List (Fin 4)) :
    List (Sum (Fin 4) (Fin 2)) :=
  word.map Sum.inl ++ [Sum.inr 1] ++ (gaussianInverseWord word).map Sum.inl ++ [Sum.inr 0]

def doubleControlledGaussianWord (word : List (Fin 4)) : List (Sum (Fin 4) (Fin 2)) :=
  doubleControlledGaussianHalfWord word ++ doubleControlledGaussianHalfWord word

theorem gaussianTripleWordMatrix_cons (g : Sum (Fin 4) (Fin 2))
    (word : List (Sum (Fin 4) (Fin 2))) :
    gaussianTripleWordMatrix (g::word) = gaussianTripleWordMatrix word*gaussianTripleGateMatrix g := by
  simp [gaussianTripleWordMatrix]

theorem gaussianTripleWordMatrix_append (xs ys : List (Sum (Fin 4) (Fin 2))) :
    gaussianTripleWordMatrix (xs++ys) = gaussianTripleWordMatrix ys*gaussianTripleWordMatrix xs := by
  simp [gaussianTripleWordMatrix]

theorem gaussianTripleGateMatrix_adjoint (g : Sum (Fin 4) (Fin 2)) :
    gaussianTripleGateMatrix (gaussianTripleAdjointLabel g) = (gaussianTripleGateMatrix g)ᴴ := by
  cases g with
  | inl i => simp only [gaussianTripleAdjointLabel, gaussianTripleGateMatrix,
      gaussianGateMatrix_adjoint, tripleTargetLift_adjoint]
  | inr c =>
    fin_cases c <;> simp [gaussianTripleAdjointLabel, gaussianTripleGateMatrix,
      tripleCnot0_adjoint, tripleCnot1_adjoint]

theorem gaussianTripleGateMatrix_unitary (g : Sum (Fin 4) (Fin 2)) :
    gaussianTripleGateMatrix g ∈ Matrix.unitaryGroup TripleWire ℂ := by
  cases g with
  | inl i => exact tripleTargetLift_unitary _ (gaussianGateMatrix_unitary i)
  | inr c =>
    fin_cases c <;> simp [gaussianTripleGateMatrix, tripleCnot0_unitary, tripleCnot1_unitary]

theorem gaussianTripleWordMatrix_unitary (word : List (Sum (Fin 4) (Fin 2))) :
    gaussianTripleWordMatrix word ∈ Matrix.unitaryGroup TripleWire ℂ := by
  apply (Matrix.unitaryGroup TripleWire ℂ).list_prod_mem
  intro A hA
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hA
  exact gaussianTripleGateMatrix_unitary g

theorem gaussianTripleWordMatrix_inverse (word : List (Sum (Fin 4) (Fin 2))) :
    gaussianTripleWordMatrix (gaussianTripleInverseWord word) = (gaussianTripleWordMatrix word)ᴴ := by
  simp only [gaussianTripleWordMatrix, gaussianTripleInverseWord, List.map_reverse,
    List.reverse_reverse, List.map_map, Function.comp_def, gaussianTripleGateMatrix_adjoint,
    Matrix.conjTranspose_list_prod]

theorem gaussianTripleInverseWord_length (word : List (Sum (Fin 4) (Fin 2))) :
    (gaussianTripleInverseWord word).length=word.length := by simp [gaussianTripleInverseWord]

theorem gaussianTripleCXCount_append (xs ys : List (Sum (Fin 4) (Fin 2))) :
    gaussianTripleCXCount (xs++ys)=gaussianTripleCXCount xs+gaussianTripleCXCount ys := by
  induction xs with
  | nil => simp [gaussianTripleCXCount]
  | cons g xs ih =>
    cases g with
    | inl i => simpa only [List.cons_append, gaussianTripleCXCount] using ih
    | inr c => simp only [List.cons_append, gaussianTripleCXCount, ih]; omega

private theorem gaussianTripleCXCount_map (word : List (Fin 4)) :
    gaussianTripleCXCount (word.map Sum.inl)=0 := by
  induction word with
  | nil => rfl
  | cons i word ih => simpa [gaussianTripleCXCount] using ih

theorem gaussianTripleWordMatrix_lift_word (word : List (Fin 4)) :
    gaussianTripleWordMatrix (word.map Sum.inl)=tripleTargetLift (gaussianWordMatrix word) := by
  induction word with
  | nil => exact tripleTargetLift_one.symm
  | cons i word ih =>
    rw [List.map_cons, gaussianTripleWordMatrix_cons, ih, gaussianWordMatrix_cons,
      tripleTargetLift_mul]
    rfl

private theorem doubleControlledGaussianHalfWord_matrix (word : List (Fin 4)) :
    gaussianTripleWordMatrix (doubleControlledGaussianHalfWord word)=
      tripleGrayHalf (gaussianWordMatrix word) := by
  simp only [doubleControlledGaussianHalfWord, gaussianTripleWordMatrix_append,
    gaussianTripleWordMatrix_lift_word, gaussianWordMatrix_inverse]
  simp [gaussianTripleWordMatrix, gaussianTripleGateMatrix, tripleGrayHalf, Matrix.mul_assoc]

theorem doubleControlledGaussianWord_matrix (word : List (Fin 4)) :
    gaussianTripleWordMatrix (doubleControlledGaussianWord word)=
      doubleControlledRotationMacro (gaussianWordMatrix word) := by
  simp only [doubleControlledGaussianWord, gaussianTripleWordMatrix_append,
    doubleControlledGaussianHalfWord_matrix, doubleControlledRotationMacro]

theorem doubleControlledGaussianWord_length (word : List (Fin 4)) :
    (doubleControlledGaussianWord word).length=4*word.length+4 := by
  simp [doubleControlledGaussianWord, doubleControlledGaussianHalfWord, gaussianInverseWord_length]
  omega

theorem doubleControlledGaussianWord_cx_count (word : List (Fin 4)) :
    gaussianTripleCXCount (doubleControlledGaussianWord word)=4 := by
  simp [doubleControlledGaussianWord, doubleControlledGaussianHalfWord,
    gaussianTripleCXCount_append, gaussianTripleCXCount_map, gaussianTripleCXCount]

theorem doubleControlledGaussianWord_y_error (word : List (Fin 4)) (t e : ℝ)
    (he : ‖gaussianWordMatrix word-rotationY (t/4)‖ ≤ e) :
    ‖gaussianTripleWordMatrix (doubleControlledGaussianWord word)-doubleControlledRY t‖ ≤ 4*e := by
  rw [doubleControlledGaussianWord_matrix]
  exact doubleControlledRotationMacro_y_error _ t e (gaussianWordMatrix_unitary word) he

theorem doubleControlledGaussianWord_z_error (word : List (Fin 4)) (t e : ℝ)
    (he : ‖gaussianWordMatrix word-rotationZ (t/4)‖ ≤ e) :
    ‖gaussianTripleWordMatrix (doubleControlledGaussianWord word)-doubleControlledRZ t‖ ≤ 4*e := by
  rw [doubleControlledGaussianWord_matrix]
  exact doubleControlledRotationMacro_z_error _ t e (gaussianWordMatrix_unitary word) he

theorem gaussianTripleCXCount_inverse (word : List (Sum (Fin 4) (Fin 2))) :
    gaussianTripleCXCount (gaussianTripleInverseWord word)=gaussianTripleCXCount word := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    simp only [gaussianTripleInverseWord, List.reverse_cons, List.map_append,
      List.map_cons, List.map_nil, gaussianTripleCXCount_append] at *
    cases g <;> simp [gaussianTripleAdjointLabel, gaussianTripleCXCount] at * <;> omega

private theorem cc_relabel_adjoint {I J : Type*} (e : I ≃ J) (A : Matrix I I ℂ) :
    (relabelGate e A)ᴴ = relabelGate e Aᴴ := by ext i j; rfl

private theorem cc_rotationY_adjoint (t : ℝ) : (rotationY t)ᴴ=rotationY (-t) := by
  simp only [rotationY, cc_relabel_adjoint, qubitEulerRotation_conjTranspose]

theorem doubleControlledRY_adjoint (t : ℝ) : (doubleControlledRY t)ᴴ=doubleControlledRY (-t) := by
  rw [doubleControlledRY, ccFamily_adjoint]
  congr 1
  funext c
  split_ifs <;> simp [cc_rotationY_adjoint]

theorem doubleControlledRZ_adjoint (t : ℝ) : (doubleControlledRZ t)ᴴ=doubleControlledRZ (-t) := by
  rw [doubleControlledRZ, ccFamily_adjoint]
  congr 1
  funext c
  split_ifs <;> simp [rotationZ_adjoint]

theorem doubleControlledGaussianWord_y_inverse_error (word : List (Fin 4)) (t e : ℝ)
    (he : ‖gaussianWordMatrix word-rotationY (t/4)‖ ≤ e) :
    ‖gaussianTripleWordMatrix (gaussianTripleInverseWord (doubleControlledGaussianWord word))-
      doubleControlledRY (-t)‖ ≤ 4*e := by
  rw [gaussianTripleWordMatrix_inverse, ← doubleControlledRY_adjoint,
    ← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
  exact doubleControlledGaussianWord_y_error word t e he

theorem doubleControlledGaussianWord_z_inverse_error (word : List (Fin 4)) (t e : ℝ)
    (he : ‖gaussianWordMatrix word-rotationZ (t/4)‖ ≤ e) :
    ‖gaussianTripleWordMatrix (gaussianTripleInverseWord (doubleControlledGaussianWord word))-
      doubleControlledRZ (-t)‖ ≤ 4*e := by
  rw [gaussianTripleWordMatrix_inverse, ← doubleControlledRZ_adjoint,
    ← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
  exact doubleControlledGaussianWord_z_error word t e he

/-- The actual letter UY gives a nonzero eight-instruction, four-CX example. -/
theorem doubleControlledGaussianWord_exact_UY :
    gaussianTripleWordMatrix (doubleControlledGaussianWord [1]) =
        doubleControlledRY (2*gaussianExactAngle) ∧
      gaussianTripleWordMatrix (gaussianTripleInverseWord (doubleControlledGaussianWord [1])) =
        doubleControlledRY (-(2*gaussianExactAngle)) ∧
      (doubleControlledGaussianWord [1]).length=8 ∧
      gaussianTripleCXCount (doubleControlledGaussianWord [1])=4 ∧ 0<2*gaussianExactAngle := by
  have hm : gaussianTripleWordMatrix (doubleControlledGaussianWord [1]) =
      doubleControlledRY (2*gaussianExactAngle) := by
    rw [doubleControlledGaussianWord_matrix, gaussianWordMatrix_singleton_UY,
      show gaussianExactAngle/2=(2*gaussianExactAngle)/4 by ring]
    exact doubleControlledRotationMacro_y_ideal _
  refine ⟨hm, ?_, ?_, doubleControlledGaussianWord_cx_count _, ?_⟩
  · rw [gaussianTripleWordMatrix_inverse, hm, doubleControlledRY_adjoint]
  · norm_num [doubleControlledGaussianWord_length]
  · exact mul_pos (by norm_num) gaussianExactAngle_pos

theorem doubleControlledGaussianWord_exact_UZAdjoint :
    gaussianTripleWordMatrix (doubleControlledGaussianWord [2]) =
        doubleControlledRZ (2*gaussianExactAngle) ∧
      gaussianTripleWordMatrix (gaussianTripleInverseWord (doubleControlledGaussianWord [2])) =
        doubleControlledRZ (-(2*gaussianExactAngle)) ∧
      (doubleControlledGaussianWord [2]).length=8 ∧
      gaussianTripleCXCount (doubleControlledGaussianWord [2])=4 ∧ 0<2*gaussianExactAngle := by
  have hm : gaussianTripleWordMatrix (doubleControlledGaussianWord [2]) =
      doubleControlledRZ (2*gaussianExactAngle) := by
    rw [doubleControlledGaussianWord_matrix, gaussianWordMatrix_cons,
      gaussianWordMatrix_nil, Matrix.one_mul]
    change doubleControlledRotationMacro gaussianUZᴴ = _
    rw [gaussianUZ_adjoint_rotationZ,
      show gaussianExactAngle/2=(2*gaussianExactAngle)/4 by ring]
    exact doubleControlledRotationMacro_z_ideal _
  refine ⟨hm, ?_, ?_, doubleControlledGaussianWord_cx_count _, ?_⟩
  · rw [gaussianTripleWordMatrix_inverse, hm, doubleControlledRZ_adjoint]
  · norm_num [doubleControlledGaussianWord_length]
  · exact mul_pos (by norm_num) gaussianExactAngle_pos

#print axioms tripleTargetLift
#print axioms tripleTargetLift_mul
#print axioms tripleTargetLift_one
#print axioms tripleTargetLift_adjoint
#print axioms tripleTargetLift_unitary
#print axioms tripleTargetLift_error
#print axioms tripleCnot0
#print axioms tripleCnot1
#print axioms tripleCnot1_pair
#print axioms tripleCnot0_swap
#print axioms tripleCnot0_unitary
#print axioms tripleCnot1_unitary
#print axioms doubleControlledRotationMacro
#print axioms doubleControlledRotationMacro_chronological
#print axioms doubleControlledRotationMacro_unitary
#print axioms doubleControlledRotationMacro_blocks
#print axioms doubleControlledRY
#print axioms doubleControlledRZ
#print axioms doubleControlledRotationMacro_y_ideal
#print axioms doubleControlledRotationMacro_z_ideal
#print axioms doubleControlledRotationMacro_perturbation
#print axioms doubleControlledRotationMacro_y_error
#print axioms doubleControlledRotationMacro_z_error
#print axioms doubleControlledRotationMacro_inactive
#print axioms doubleControlledRY_entry
#print axioms doubleControlledRZ_entry
#print axioms tripleCnot0_adjoint
#print axioms tripleCnot1_adjoint
#print axioms gaussianTripleGateMatrix
#print axioms gaussianTripleWordMatrix
#print axioms gaussianTripleAdjointLabel
#print axioms gaussianTripleInverseWord
#print axioms gaussianTripleCXCount
#print axioms doubleControlledGaussianWord
#print axioms gaussianTripleWordMatrix_cons
#print axioms gaussianTripleWordMatrix_append
#print axioms gaussianTripleGateMatrix_adjoint
#print axioms gaussianTripleGateMatrix_unitary
#print axioms gaussianTripleWordMatrix_unitary
#print axioms gaussianTripleWordMatrix_inverse
#print axioms gaussianTripleInverseWord_length
#print axioms gaussianTripleCXCount_append
#print axioms gaussianTripleWordMatrix_lift_word
#print axioms doubleControlledGaussianWord_matrix
#print axioms doubleControlledGaussianWord_length
#print axioms doubleControlledGaussianWord_cx_count
#print axioms doubleControlledGaussianWord_y_error
#print axioms doubleControlledGaussianWord_z_error
#print axioms gaussianTripleCXCount_inverse
#print axioms doubleControlledRY_adjoint
#print axioms doubleControlledRZ_adjoint
#print axioms doubleControlledGaussianWord_y_inverse_error
#print axioms doubleControlledGaussianWord_z_inverse_error
#print axioms doubleControlledGaussianWord_exact_UY
#print axioms doubleControlledGaussianWord_exact_UZAdjoint
end TrotterLongRangeResearch
