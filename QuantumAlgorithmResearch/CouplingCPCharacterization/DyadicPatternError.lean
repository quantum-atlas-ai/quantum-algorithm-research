import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicPatternFrame
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Complete physical output error through the actual paid pattern tests

Every occurrence of T is the matrix of the same literal test, including on
dirty work. Only its clean-frame right restriction is used in the norm proof.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped Classical BigOperators Matrix.Norms.L2Operator Kronecker

def patternControlledCode {q N : ℕ} (p : ℚ) (nc ns : Bool)
    (label : Fin q → Fin N) (c extra flag target : Fin N)
    (cs : List (Fin N)) (value : ℕ) (ws : List (Fin N)) : List FiniteGateCode :=
  patternCode c cs value ws ++ controlledRationalRotationCode p nc ns label c extra flag target ws ++
    patternCode c cs value ws

noncomputable def patternIdealMatrix {N : ℕ} (c : Fin N) (cs : List (Fin N)) (value : ℕ)
    (ws : List (Fin N)) (target : Fin N) (A : Matrix Bool Bool ℂ) : Matrix (Reg N) (Reg N) ℂ :=
  patternMatrix c cs value ws * coherentMatrix c (wireGate N target A) * patternMatrix c cs value ws

theorem patternControlledCode_matrix {q N : ℕ} (p : ℚ) (nc ns : Bool)
    (label : Fin q → Fin N) (c extra flag target : Fin N)
    (cs : List (Fin N)) (value : ℕ) (ws : List (Fin N)) :
    finiteCodeWordMatrix N (patternControlledCode p nc ns label c extra flag target cs value ws) =
      patternMatrix c cs value ws * finiteCodeWordMatrix N
        (controlledRationalRotationCode p nc ns label c extra flag target ws) * patternMatrix c cs value ws := by
  simp only [patternControlledCode, finiteWordMatrix_append, patternMatrix, Matrix.mul_assoc]

/-- Exact rectangular factorization retaining all physical output rows. -/
theorem pattern_physical_error_factor {q N : ℕ} (label : Fin q → Fin N)
    (flag c extra : Fin N) (cs : List (Fin N)) (value : ℕ) (ws : List (Fin N))
    (hd : (c :: (cs ++ ws)).Nodup) (hfc : flag ≠ c) (hw : cs.length-1 ≤ ws.length)
    (hlc : ∀ i, label i ≠ c) (hec : extra ≠ c) (V U : Matrix (Reg N) (Reg N) ℂ) :
    workColumns flag ws (patternMatrix c cs value ws * V * patternMatrix c cs value ws -
      patternMatrix c cs value ws * U * patternMatrix c cs value ws) *
        workZeroProjector label flag ws * workExtraProjector flag ws extra =
    patternMatrix c cs value ws *
      (workColumns flag ws (V-U) * workZeroProjector label flag ws * workExtraProjector flag ws extra) *
        workMatrix flag ws (patternMatrix c cs value ws) := by
  let T := patternMatrix c cs value ws
  let T₀ := workMatrix flag ws T
  let E := workColumns flag ws (V-U)
  let P := workZeroProjector label flag ws
  let Pe := workExtraProjector flag ws extra
  have hT := patternMatrix_preserves_work flag c cs value ws hd hfc hw
  have hP := patternFrame_commutes_selector label flag c cs value ws hd hw hlc
  have he := patternFrame_commutes_extra flag c extra cs value ws hd hw hec
  have heq : T*V*T-T*U*T = T*(V-U)*T := by rw [mul_sub, sub_mul]
  change workColumns flag ws (T*V*T-T*U*T)*P*Pe = T*(E*P*Pe)*T₀
  rw [heq, workColumns_mul_right flag ws (T*(V-U)) T hT, workColumns_mul_left]
  change (T*E*T₀)*P*Pe = T*(E*P*Pe)*T₀
  calc
    _ = T*E*(T₀*P)*Pe := by simp only [Matrix.mul_assoc]
    _ = T*E*(P*T₀)*Pe := by rw [hP]
    _ = (T*E*P)*(T₀*Pe) := by simp only [Matrix.mul_assoc]
    _ = (T*E*P)*(Pe*T₀) := by rw [he]
    _ = _ := by simp only [Matrix.mul_assoc]

private theorem unitary_reference {I R : Type*} [Fintype I] [DecidableEq I]
    [Fintype R] [DecidableEq R] (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    U ⊗ₖ (1 : Matrix R R ℂ) ∈ Matrix.unitaryGroup (I × R) ℂ := by
  have hu : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    hu, Matrix.one_mul]
  simp

private theorem unitary_norm_le {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) : ‖U‖ ≤ 1 := by
  have hu : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have hn : ‖U‖*‖U‖ = ‖(1 : Matrix I I ℂ)‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hu]
  have ho := IsStarProjection.norm_le (1 : Matrix I I ℂ) (IsStarProjection.one (Matrix I I ℂ))
  nlinarith [norm_nonneg U]

private theorem unitary_sandwich_norm {I J R : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R]
    (T : Matrix I I ℂ) (E : Matrix I J ℂ) (S : Matrix J J ℂ)
    (hT : T ∈ Matrix.unitaryGroup I ℂ) (hS : S ∈ Matrix.unitaryGroup J ℂ) :
    ‖(T*E*S) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ ‖E ⊗ₖ (1 : Matrix R R ℂ)‖ := by
  have ht := unitary_norm_le _ (unitary_reference (R := R) T hT)
  have hs := unitary_norm_le _ (unitary_reference (R := R) S hS)
  have hk : (T*E*S) ⊗ₖ (1 : Matrix R R ℂ) =
      ((T*E) ⊗ₖ (1 : Matrix R R ℂ)) * (S ⊗ₖ 1) := by
    simpa only [Matrix.one_mul] using Matrix.mul_kronecker_mul (T*E) S
      (1 : Matrix R R ℂ) (1 : Matrix R R ℂ)
  rw [hk]
  refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hs).trans ?_)
  have hk' : (T*E) ⊗ₖ (1 : Matrix R R ℂ) = (T ⊗ₖ (1 : Matrix R R ℂ)) * (E ⊗ₖ 1) := by
    simpa only [Matrix.one_mul] using Matrix.mul_kronecker_mul T E
      (1 : Matrix R R ℂ) (1 : Matrix R R ℂ)
  rw [hk']
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ht)

/-- Same actual complete word, with an arbitrary finite reference. No
clean actual output or correct-computation certificate is supplied. -/
theorem patternControlled_physical_reference_error {R : Type*} [Fintype R] [DecidableEq R]
    {q N : ℕ} (p : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 2 ≤ q) (nc ns : Bool)
    (label : Fin q → Fin N) (hinj : Function.Injective label)
    (c extra flag target : Fin N) (cs : List (Fin N)) (value : ℕ) (ws : List (Fin N))
    (hd : (c :: extra :: target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (htest : (c :: (cs ++ ws)).Nodup) (hw : q-1 ≤ ws.length) (hwt : cs.length-1 ≤ ws.length) :
    ‖(workColumns flag ws (finiteCodeWordMatrix N
      (patternControlledCode p nc ns label c extra flag target cs value ws) -
      patternIdealMatrix c cs value ws target (realRotation (signedRoot nc (1-p)) (signedRoot ns p))) *
      workZeroProjector label flag ws * workExtraProjector flag ws extra) ⊗ₖ
        (1 : Matrix R R ℂ)‖ ≤ 12 / ((2^q : ℕ) : ℝ) := by
  have hfc : flag ≠ c := fun he => hd.notMem (by simp [he])
  have hec : extra ≠ c := fun he => hd.notMem (by simp [he])
  have hlc (i : Fin q) : label i ≠ c := fun he => hd.notMem (by simp [← he])
  rw [patternControlledCode_matrix, patternIdealMatrix,
    pattern_physical_error_factor label flag c extra cs value ws htest hfc hwt hlc hec]
  refine (unitary_sandwich_norm _ _ _ (patternMatrix_unitary c cs value ws htest (by omega))
    (patternFrame_unitary flag c cs value ws htest hfc hwt)).trans ?_
  exact controlledRationalRotation_physical_reference_error p hp hp1 hq nc ns label hinj
    c extra flag target ws hd hw

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
