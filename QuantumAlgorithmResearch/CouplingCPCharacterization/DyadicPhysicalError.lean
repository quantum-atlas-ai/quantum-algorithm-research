import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicFullError
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Physical output columns, retaining every output and an external reference -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Matrix
open scoped Classical Matrix.Norms.L2Operator Kronecker

/-- Only the input columns are restricted. Output rows range over the entire
physical register, including every failure and every flag/work value. -/
noncomputable def workColumns {N : ℕ} (flag : Fin N) (ws : List (Fin N))
    (D : Matrix (Reg N) (Reg N) ℂ) : Matrix (Reg N) (WorkBasis flag ws) ℂ :=
  D.submatrix id Subtype.val

theorem workColumns_gram {N : ℕ} (flag : Fin N) (ws : List (Fin N))
    (D : Matrix (Reg N) (Reg N) ℂ) (hD : PreservesWork flag ws D)
    (P : Matrix (WorkBasis flag ws) (WorkBasis flag ws) ℂ) :
    (workColumns flag ws D * P)ᴴ * (workColumns flag ws D * P) =
      (workMatrix flag ws D * P)ᴴ * (workMatrix flag ws D * P) := by
  have hc : (workColumns flag ws D)ᴴ * workColumns flag ws D = workMatrix flag ws (Dᴴ * D) := by
    ext x y
    simp only [workColumns, workMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, Matrix.toBlock_apply, id_eq]
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (workColumns flag ws D)ᴴ,
    hc, workMatrix_mul flag ws Dᴴ D hD, workMatrix_star]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The same full-error identity with ALL physical output rows. No clean
output condition or state-preparation certificate is assumed. -/
theorem oaaCode_physical_error_gram {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag target : Fin N) (ws : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q)
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    let P := workZeroProjector label flag ws
    let W := finiteCodeWordMatrix N (oaaCode label flag target ws e₀ e₁ e₂)
    let U := wireGate N target (realRotation c s)
    let E := workColumns flag ws (W - U) * P
    let a := blockRealPart q e₀ e₁
    let b := blockImagPart q e₁ e₂
    Eᴴ * E = ((2 - 2 * (3 - 4 * (a ^ 2 + b ^ 2)) * (c * a + s * b) : ℝ) : ℂ) • P := by
  dsimp only
  have htf : flag ≠ target := fun he => hd.notMem (by simp [he])
  have htw : target ∉ ws := fun hm => hd.notMem (by simp [hm])
  have hW := oaaCode_preserves_work label hinj flag target ws hd hw e₀ e₁ e₂ h01 h12 h2
  have hU := wireGate_preserves_work flag target ws htf htw (realRotation c s)
  have hD : PreservesWork flag ws
      (finiteCodeWordMatrix N (oaaCode label flag target ws e₀ e₁ e₂) -
        wireGate N target (realRotation c s)) := by
    intro x y hx hy
    simp only [Matrix.sub_apply, hW x y hx hy, hU x y hx hy, sub_self]
  rw [workColumns_gram flag ws _ hD]
  exact oaaCode_error_gram label hinj flag target ws hd hw e₀ e₁ e₂ h01 h12 h2 c s hcs

private theorem projection_reference {I R : Type*} [Fintype I] [Fintype R]
    [DecidableEq I] [DecidableEq R] (P : Matrix I I ℂ) (hp : IsStarProjection P) :
    IsStarProjection (P ⊗ₖ (1 : Matrix R R ℂ)) := by
  rw [isStarProjection_iff']
  constructor
  · change (P ⊗ₖ (1 : Matrix R R ℂ)) * (P ⊗ₖ 1) = _
    rw [← Matrix.mul_kronecker_mul, hp.isIdempotentElem.eq, Matrix.one_mul]
  · change (P ⊗ₖ (1 : Matrix R R ℂ))ᴴ = _
    have hps : Pᴴ = P := hp.isSelfAdjoint.star_eq
    rw [Matrix.conjTranspose_kronecker, hps, Matrix.conjTranspose_one]

private theorem norm_from_rotation_gram {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (E : Matrix I J ℂ) (P : Matrix J J ℂ)
    (hp : IsStarProjection P) (a b c s K : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hK : 4 ≤ K)
    (hacc : (a - c / 2) ^ 2 + (b - s / 2) ^ 2 ≤ 5 / K ^ 2)
    (hg : Eᴴ * E = ((2 - 2 * (3 - 4 * (a ^ 2 + b ^ 2)) * (c * a + s * b) : ℝ) : ℂ) • P) :
    ‖E‖ ≤ 12 / K := by
  let κ := 2 - 2 * (3 - 4 * (a ^ 2 + b ^ 2)) * (c * a + s * b)
  have hK0 : 0 < K := by linarith
  have hz : (a - c / 2) ^ 2 + (b - s / 2) ^ 2 ≤ 1 := by
    have hf : 5 / K ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hK0)).mpr (by nlinarith)
    exact hacc.trans hf
  have hκ := rotation_error_scalar a b c s hcs hz
  have hn : ‖E‖ * ‖E‖ ≤ κ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hg, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hκ.1]
    exact mul_le_of_le_one_right hκ.1 (IsStarProjection.norm_le P hp)
  have hsquare : ‖E‖ ^ 2 ≤ (10 / K) ^ 2 := by
    calc
      _ ≤ 20 * ((a - c / 2) ^ 2 + (b - s / 2) ^ 2) := by nlinarith [hκ.2]
      _ ≤ 20 * (5 / K ^ 2) := mul_le_mul_of_nonneg_left hacc (by norm_num)
      _ = _ := by ring
  have hten : ‖E‖ ≤ 10 / K := by
    have hq : 0 ≤ 10 / K := by positivity
    nlinarith [norm_nonneg E, sq_nonneg (‖E‖ - 10 / K)]
  exact hten.trans (div_le_div_of_nonneg_right (by norm_num) hK0.le)

/-- Physical, all-failure operator error, tensored with an arbitrary finite
reference identity. The count-accuracy hypothesis remains explicit. -/
theorem oaaCode_physical_reference_error {R : Type*} [Fintype R] [DecidableEq R]
    {q N : ℕ} (label : Fin q → Fin N) (hinj : Function.Injective label)
    (flag target : Fin N) (ws : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q)
    (c s K : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hK : 4 ≤ K)
    (hacc : (blockRealPart q e₀ e₁ - c / 2) ^ 2 +
      (blockImagPart q e₁ e₂ - s / 2) ^ 2 ≤ 5 / K ^ 2) :
    ‖(workColumns flag ws (finiteCodeWordMatrix N (oaaCode label flag target ws e₀ e₁ e₂) -
      wireGate N target (realRotation c s)) * workZeroProjector label flag ws) ⊗ₖ
        (1 : Matrix R R ℂ)‖ ≤ 12 / K := by
  let P := workZeroProjector label flag ws
  let E := workColumns flag ws (finiteCodeWordMatrix N (oaaCode label flag target ws e₀ e₁ e₂) -
    wireGate N target (realRotation c s)) * P
  have hg := oaaCode_physical_error_gram label hinj flag target ws hd hw e₀ e₁ e₂ h01 h12 h2 c s hcs
  dsimp only at hg
  have hgr : (E ⊗ₖ (1 : Matrix R R ℂ))ᴴ * (E ⊗ₖ (1 : Matrix R R ℂ)) =
      ((2 - 2 * (3 - 4 * (blockRealPart q e₀ e₁ ^ 2 + blockImagPart q e₁ e₂ ^ 2)) *
        (c * blockRealPart q e₀ e₁ + s * blockImagPart q e₁ e₂) : ℝ) : ℂ) •
          (P ⊗ₖ (1 : Matrix R R ℂ)) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one, Matrix.one_mul]
    change (Eᴴ * E) ⊗ₖ (1 : Matrix R R ℂ) = _
    rw [hg, Matrix.smul_kronecker]
  exact norm_from_rotation_gram _ _
    (projection_reference P (workZeroProjector_isStarProjection label flag ws))
    _ _ c s K hcs hK hacc hgr

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
