import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicNativeLayout
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Coherent rational control with all physical output rows

The extra-zero input projector is essential. The active branch is a right
projection of the already proved physical error, so arbitrary reference
entanglement and every selector failure remain in the norm.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped Classical Matrix.Norms.L2Operator Kronecker

noncomputable def coherentMatrix {N : ℕ} (c : Fin N) (U : Matrix (Reg N) (Reg N) ℂ) :
    Matrix (Reg N) (Reg N) ℂ := fun y x => if x c then U y x else (1 : Matrix (Reg N) (Reg N) ℂ) y x

noncomputable def workExtraProjector {N : ℕ} (flag : Fin N) (ws : List (Fin N)) (extra : Fin N) :
    Matrix (WorkBasis flag ws) (WorkBasis flag ws) ℂ :=
  Matrix.diagonal (fun x => if x.val extra = false then 1 else 0)

noncomputable def workActiveExtraProjector {N : ℕ} (flag : Fin N) (ws : List (Fin N))
    (c extra : Fin N) : Matrix (WorkBasis flag ws) (WorkBasis flag ws) ℂ :=
  Matrix.diagonal (fun x => if x.val c = true ∧ x.val extra = false then 1 else 0)

theorem workActiveExtraProjector_isStarProjection {N : ℕ} (flag : Fin N) (ws : List (Fin N))
    (c extra : Fin N) : IsStarProjection (workActiveExtraProjector flag ws c extra) := by
  rw [isStarProjection_iff']
  constructor
  · change (workActiveExtraProjector flag ws c extra) * workActiveExtraProjector flag ws c extra = _
    rw [workActiveExtraProjector, Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    split <;> simp
  · change (workActiveExtraProjector flag ws c extra)ᴴ = _
    ext x y
    by_cases hxy : x = y
    · subst y
      by_cases h : x.val c = true ∧ x.val extra = false <;>
        simp [workActiveExtraProjector, Matrix.conjTranspose_apply, h]
    · simp [workActiveExtraProjector, Matrix.conjTranspose_apply, hxy, Ne.symm hxy]

theorem controlled_physical_error_factor {q N : ℕ} (label : Fin q → Fin N)
    (c extra flag : Fin N) (ws : List (Fin N)) (U V W : Matrix (Reg N) (Reg N) ℂ)
    (hW : ControlledOnClean c extra V W) :
    workColumns flag ws (W - coherentMatrix c U) * workZeroProjector label flag ws *
      workExtraProjector flag ws extra =
    (workColumns flag ws (V - U) * workZeroProjector label flag ws) *
      workActiveExtraProjector flag ws c extra := by
  ext y x
  simp only [workExtraProjector, workActiveExtraProjector, workZeroProjector,
    Matrix.mul_diagonal, workColumns, Matrix.submatrix_apply, Matrix.sub_apply, coherentMatrix, id_eq]
  by_cases he : x.val extra = false
  · rw [hW x.val y he]
    cases x.val c <;> simp [he]
  · simp [he]

private theorem active_reference_projection {R : Type*} [Fintype R] [DecidableEq R]
    {N : ℕ} (flag : Fin N) (ws : List (Fin N)) (c extra : Fin N) :
    IsStarProjection (workActiveExtraProjector flag ws c extra ⊗ₖ (1 : Matrix R R ℂ)) := by
  have hp := workActiveExtraProjector_isStarProjection flag ws c extra
  rw [isStarProjection_iff']
  constructor
  · change (_ ⊗ₖ (1 : Matrix R R ℂ)) * (_ ⊗ₖ 1) = _
    rw [← Matrix.mul_kronecker_mul, hp.isIdempotentElem.eq, Matrix.one_mul]
  · change (_ ⊗ₖ (1 : Matrix R R ℂ))ᴴ = _
    have hs : (workActiveExtraProjector flag ws c extra)ᴴ = _ := hp.isSelfAdjoint.star_eq
    rw [Matrix.conjTranspose_kronecker, hs, Matrix.conjTranspose_one]

def controlledRationalRotationCode {q N : ℕ} (p : ℚ) (negativeC negativeS : Bool)
    (label : Fin q → Fin N) (c extra flag target : Fin N) (ws : List (Fin N)) : List FiniteGateCode :=
  nativeControl c extra (nativeRationalRotation p negativeC negativeS label flag target ws)

theorem controlledRationalRotation_columns {q N : ℕ} (p : ℚ) (negativeC negativeS : Bool)
    (label : Fin q → Fin N) (c extra flag target : Fin N) (ws : List (Fin N))
    (hd : (c :: extra :: target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) :
    ControlledOnClean c extra
      (finiteCodeWordMatrix N (rationalRotationCode p negativeC negativeS label flag target ws))
      (finiteCodeWordMatrix N (controlledRationalRotationCode p negativeC negativeS label c extra flag target ws)) := by
  simpa only [controlledRationalRotationCode, nativeRationalRotation_lower] using
    nativeControl_columns c extra _
      (nativeRationalRotation_admissible p negativeC negativeS label c extra flag target ws hd hw)

/-- The same integer-emitted, positively lowered controlled word has the
same all-output norm bound on clean extra, including coherent controls and
an arbitrary finite external reference. No output-error premise is supplied. -/
theorem controlledRationalRotation_physical_reference_error {R : Type*} [Fintype R] [DecidableEq R]
    {q N : ℕ} (p : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 2 ≤ q)
    (negativeC negativeS : Bool) (label : Fin q → Fin N) (hinj : Function.Injective label)
    (c extra flag target : Fin N) (ws : List (Fin N))
    (hd : (c :: extra :: target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) :
    ‖(workColumns flag ws (finiteCodeWordMatrix N
      (controlledRationalRotationCode p negativeC negativeS label c extra flag target ws) -
      coherentMatrix c (wireGate N target
        (realRotation (signedRoot negativeC (1 - p)) (signedRoot negativeS p)))) *
      workZeroProjector label flag ws * workExtraProjector flag ws extra) ⊗ₖ
        (1 : Matrix R R ℂ)‖ ≤ 12 / ((2 ^ q : ℕ) : ℝ) := by
  rw [controlled_physical_error_factor label c extra flag ws _ _ _
    (controlledRationalRotation_columns p negativeC negativeS label c extra flag target ws hd hw)]
  let E := workColumns flag ws (finiteCodeWordMatrix N
    (rationalRotationCode p negativeC negativeS label flag target ws) -
    wireGate N target (realRotation (signedRoot negativeC (1 - p)) (signedRoot negativeS p))) *
      workZeroProjector label flag ws
  change ‖(E * workActiveExtraProjector flag ws c extra) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ _
  have hk : (E * workActiveExtraProjector flag ws c extra) ⊗ₖ (1 : Matrix R R ℂ) =
      (E ⊗ₖ (1 : Matrix R R ℂ)) * (workActiveExtraProjector flag ws c extra ⊗ₖ 1) := by
    simpa only [Matrix.one_mul] using Matrix.mul_kronecker_mul E
      (workActiveExtraProjector flag ws c extra) (1 : Matrix R R ℂ) (1 : Matrix R R ℂ)
  rw [hk]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (IsStarProjection.norm_le _
    (active_reference_projection (R := R) flag ws c extra))).trans ?_
  exact rationalRotation_physical_reference_error p hp hp1 hq negativeC negativeS label hinj
    flag target ws hd.of_cons.of_cons hw

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
