import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeGaussianRotationWitness
open Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

/-! Actual finite words for the two-wire controlled-RY macro. A `none` is the
existing directed CX and `some i` is Gaussian letter i on target wire one.
Every list is chronological, including the inverse of the entire macro. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.UPMMacroPreparation
open scoped Classical BigOperators Matrix.Norms.L2Operator

def gaussianPairGateMatrix : Option (Fin 4) →
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  | none => pairCnot
  | some i => targetRotationLift (gaussianGateMatrix i)

def gaussianPairWordMatrix (word : List (Option (Fin 4))) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (word.reverse.map gaussianPairGateMatrix).prod

def gaussianPairAdjointLabel : Option (Fin 4) → Option (Fin 4)
  | none => none
  | some i => some (gaussianAdjointLabel i)

def gaussianPairInverseWord (word : List (Option (Fin 4))) : List (Option (Fin 4)) :=
  word.reverse.map gaussianPairAdjointLabel

def gaussianPairCXCount : List (Option (Fin 4)) → ℕ
  | [] => 0
  | none :: word => gaussianPairCXCount word + 1
  | some _ :: word => gaussianPairCXCount word

def controlledGaussianWord (word : List (Fin 4)) : List (Option (Fin 4)) :=
  word.map some ++ [none] ++ (gaussianInverseWord word).map some ++ [none]

theorem gaussianPairWordMatrix_nil : gaussianPairWordMatrix [] = 1 := rfl

theorem gaussianPairWordMatrix_cons (g : Option (Fin 4)) (word : List (Option (Fin 4))) :
    gaussianPairWordMatrix (g :: word) = gaussianPairWordMatrix word * gaussianPairGateMatrix g := by
  simp [gaussianPairWordMatrix]

theorem gaussianPairWordMatrix_append (xs ys : List (Option (Fin 4))) :
    gaussianPairWordMatrix (xs ++ ys) = gaussianPairWordMatrix ys * gaussianPairWordMatrix xs := by
  simp [gaussianPairWordMatrix]

theorem gaussianPairGateMatrix_adjoint (g : Option (Fin 4)) :
    gaussianPairGateMatrix (gaussianPairAdjointLabel g) = (gaussianPairGateMatrix g)ᴴ := by
  cases g with
  | none => exact pairCnot_adjoint.symm
  | some i =>
    simp only [gaussianPairAdjointLabel, gaussianPairGateMatrix,
      gaussianGateMatrix_adjoint, targetRotationLift_adjoint]

theorem gaussianPairGateMatrix_unitary (g : Option (Fin 4)) :
    gaussianPairGateMatrix g ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  cases g with
  | none => exact pairCnot_unitary
  | some i => exact targetRotationLift_unitary _ (gaussianGateMatrix_unitary i)

theorem gaussianPairWordMatrix_unitary (word : List (Option (Fin 4))) :
    gaussianPairWordMatrix word ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  apply (Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ).list_prod_mem
  intro A hA
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hA
  exact gaussianPairGateMatrix_unitary g

theorem gaussianPairWordMatrix_inverse (word : List (Option (Fin 4))) :
    gaussianPairWordMatrix (gaussianPairInverseWord word) = (gaussianPairWordMatrix word)ᴴ := by
  simp only [gaussianPairWordMatrix, gaussianPairInverseWord, List.map_reverse,
    List.reverse_reverse, List.map_map, Function.comp_def, gaussianPairGateMatrix_adjoint,
    Matrix.conjTranspose_list_prod]

theorem gaussianPairInverseWord_length (word : List (Option (Fin 4))) :
    (gaussianPairInverseWord word).length = word.length := by
  simp [gaussianPairInverseWord]

theorem gaussianPairInverseWord_involutive (word : List (Option (Fin 4))) :
    gaussianPairInverseWord (gaussianPairInverseWord word) = word := by
  have hi : ∀ g, gaussianPairAdjointLabel (gaussianPairAdjointLabel g) = g := by
    intro g
    cases g <;> simp [gaussianPairAdjointLabel, gaussianAdjointLabel_involutive]
  simp [gaussianPairInverseWord, List.map_reverse, List.map_map, Function.comp_def, hi]

theorem gaussianPairCXCount_append (xs ys : List (Option (Fin 4))) :
    gaussianPairCXCount (xs ++ ys) = gaussianPairCXCount xs + gaussianPairCXCount ys := by
  induction xs with
  | nil => simp [gaussianPairCXCount]
  | cons g xs ih =>
    cases g with
    | none => simp only [List.cons_append, gaussianPairCXCount, ih]; omega
    | some i => simpa only [List.cons_append, gaussianPairCXCount] using ih

theorem gaussianPairCXCount_map_some (word : List (Fin 4)) :
    gaussianPairCXCount (word.map some) = 0 := by
  induction word with
  | nil => rfl
  | cons i word ih => simpa [gaussianPairCXCount] using ih

theorem gaussianPairCXCount_inverse (word : List (Option (Fin 4))) :
    gaussianPairCXCount (gaussianPairInverseWord word) = gaussianPairCXCount word := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    simp only [gaussianPairInverseWord, List.reverse_cons, List.map_append,
      List.map_cons, List.map_nil, gaussianPairCXCount_append] at *
    cases g <;> simp [gaussianPairAdjointLabel, gaussianPairCXCount] at * <;> omega

theorem gaussianPairWordMatrix_lift_word (word : List (Fin 4)) :
    gaussianPairWordMatrix (word.map some) = targetRotationLift (gaussianWordMatrix word) := by
  induction word with
  | nil => exact targetRotationLift_one.symm
  | cons i word ih =>
    rw [List.map_cons, gaussianPairWordMatrix_cons, ih, gaussianWordMatrix_cons,
      targetRotationLift_mul]
    rfl

theorem controlledGaussianWord_matrix (word : List (Fin 4)) :
    gaussianPairWordMatrix (controlledGaussianWord word) =
      controlledRotationMacro (gaussianWordMatrix word) := by
  simp only [controlledGaussianWord, gaussianPairWordMatrix_append,
    gaussianPairWordMatrix_lift_word, gaussianWordMatrix_inverse]
  simp [gaussianPairWordMatrix, gaussianPairGateMatrix, controlledRotationMacro, Matrix.mul_assoc]

theorem controlledGaussianWord_length (word : List (Fin 4)) :
    (controlledGaussianWord word).length = 2 * word.length + 2 := by
  simp [controlledGaussianWord, gaussianInverseWord_length]
  omega

theorem controlledGaussianWord_cx_count (word : List (Fin 4)) :
    gaussianPairCXCount (controlledGaussianWord word) = 2 := by
  simp [controlledGaussianWord, gaussianPairCXCount_append,
    gaussianPairCXCount_map_some, gaussianPairCXCount]

theorem controlledGaussianWord_control_zero (word : List (Fin 4)) (i j : Fin 2) :
    gaussianPairWordMatrix (controlledGaussianWord word) (0, i) (0, j) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  rw [controlledGaussianWord_matrix]
  exact controlledRotationMacro_control_zero _ (gaussianWordMatrix_unitary word) i j

theorem controlledGaussianWord_error (word : List (Fin 4)) (t e : ℝ)
    (he : ‖gaussianWordMatrix word - rotationY (t / 2)‖ ≤ e) :
    ‖gaussianPairWordMatrix (controlledGaussianWord word) - controlledRY t‖ ≤ 2 * e := by
  rw [controlledGaussianWord_matrix]
  exact controlledRotationMacro_error _ t e (gaussianWordMatrix_unitary word) he

theorem controlledRY_adjoint (t : ℝ) : (controlledRY t)ᴴ = controlledRY (-t) := by
  ext ⟨c, i⟩ ⟨d, j⟩
  fin_cases c <;> fin_cases d <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, controlledRY_entry, rotationY_eq_trig,
      neg_div, Real.cos_neg, Real.sin_neg, ← Complex.cos_conj, ← Complex.sin_conj, map_ofNat]

/-- Inversion is performed on the entire same emitted macro. -/
theorem controlledGaussianWord_inverse_error (word : List (Fin 4)) (t e : ℝ)
    (he : ‖gaussianWordMatrix word - rotationY (t / 2)‖ ≤ e) :
    ‖gaussianPairWordMatrix (gaussianPairInverseWord (controlledGaussianWord word)) -
      controlledRY (-t)‖ ≤ 2 * e := by
  rw [gaussianPairWordMatrix_inverse, ← controlledRY_adjoint,
    ← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
  exact controlledGaussianWord_error word t e he

/-- A nonzero target with a concrete four-instruction, full-phase exact word. -/
theorem controlledGaussianWord_exact_UY :
    gaussianPairWordMatrix (controlledGaussianWord [1]) = controlledRY gaussianExactAngle ∧
    gaussianPairWordMatrix (gaussianPairInverseWord (controlledGaussianWord [1])) =
      controlledRY (-gaussianExactAngle) ∧
    (controlledGaussianWord [1]).length = 4 ∧
    gaussianPairCXCount (controlledGaussianWord [1]) = 2 ∧ 0 < gaussianExactAngle := by
  have hm : gaussianPairWordMatrix (controlledGaussianWord [1]) = controlledRY gaussianExactAngle := by
    rw [controlledGaussianWord_matrix, gaussianWordMatrix_singleton_UY]
    exact controlledRotationMacro_ideal _
  refine ⟨hm, ?_, ?_, controlledGaussianWord_cx_count _, gaussianExactAngle_pos⟩
  · rw [gaussianPairWordMatrix_inverse, hm, controlledRY_adjoint]
  · norm_num [controlledGaussianWord_length]

#print axioms gaussianPairGateMatrix
#print axioms gaussianPairWordMatrix
#print axioms gaussianPairAdjointLabel
#print axioms gaussianPairInverseWord
#print axioms gaussianPairCXCount
#print axioms controlledGaussianWord
#print axioms gaussianPairWordMatrix_cons
#print axioms gaussianPairWordMatrix_append
#print axioms gaussianPairGateMatrix_adjoint
#print axioms gaussianPairGateMatrix_unitary
#print axioms gaussianPairWordMatrix_unitary
#print axioms gaussianPairWordMatrix_inverse
#print axioms gaussianPairInverseWord_length
#print axioms gaussianPairInverseWord_involutive
#print axioms gaussianPairCXCount_append
#print axioms gaussianPairCXCount_map_some
#print axioms gaussianPairCXCount_inverse
#print axioms gaussianPairWordMatrix_lift_word
#print axioms controlledGaussianWord_matrix
#print axioms controlledGaussianWord_length
#print axioms controlledGaussianWord_cx_count
#print axioms controlledGaussianWord_control_zero
#print axioms controlledGaussianWord_error
#print axioms controlledRY_adjoint
#print axioms controlledGaussianWord_inverse_error
#print axioms controlledGaussianWord_exact_UY
end TrotterLongRangeResearch
