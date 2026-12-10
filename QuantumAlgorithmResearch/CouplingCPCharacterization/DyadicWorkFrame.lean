import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicBlock
import Qatlib.Concepts.CoherentSim.ResetDiscard.ObliviousAmplitudeAmplification
import Mathlib.Data.Matrix.Block
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # Restrict the actual physical word to its invariant comparison-work frame

Every selector value and every spectator remains in the frame. Restriction is
multiplicative only with a proved support condition on the right factor.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Matrix
open scoped Classical

abbrev WorkBasis {N : ℕ} (flag : Fin N) (ws : List (Fin N)) :=
  {x : Reg N // CleanWorkFrame flag ws x}

noncomputable def workMatrix {N : ℕ} (flag : Fin N) (ws : List (Fin N))
    (U : Matrix (Reg N) (Reg N) ℂ) : Matrix (WorkBasis flag ws) (WorkBasis flag ws) ℂ :=
  U.toBlock (CleanWorkFrame flag ws) (CleanWorkFrame flag ws)

def PreservesWork {N : ℕ} (flag : Fin N) (ws : List (Fin N))
    (U : Matrix (Reg N) (Reg N) ℂ) : Prop :=
  ∀ x y, CleanWorkFrame flag ws x → ¬CleanWorkFrame flag ws y → U y x = 0

private theorem off_work_zero {N : ℕ} (flag : Fin N) (ws : List (Fin N))
    (U : Matrix (Reg N) (Reg N) ℂ) (hU : PreservesWork flag ws U) :
    U.toBlock (fun x => ¬CleanWorkFrame flag ws x) (CleanWorkFrame flag ws) = 0 := by
  ext y x
  exact hU x.val y.val x.property y.property

@[simp] theorem workMatrix_one {N : ℕ} (flag : Fin N) (ws : List (Fin N)) :
    workMatrix flag ws (1 : Matrix (Reg N) (Reg N) ℂ) = 1 := Matrix.toBlock_one_self _

@[simp] theorem workMatrix_star {N : ℕ} (flag : Fin N) (ws : List (Fin N))
    (U : Matrix (Reg N) (Reg N) ℂ) :
    workMatrix flag ws Uᴴ = (workMatrix flag ws U)ᴴ := rfl

@[simp] theorem workMatrix_neg {N : ℕ} (flag : Fin N) (ws : List (Fin N))
    (U : Matrix (Reg N) (Reg N) ℂ) :
    workMatrix flag ws (-U) = -workMatrix flag ws U := rfl

theorem workMatrix_mul {N : ℕ} (flag : Fin N) (ws : List (Fin N))
    (U V : Matrix (Reg N) (Reg N) ℂ) (hV : PreservesWork flag ws V) :
    workMatrix flag ws (U * V) = workMatrix flag ws U * workMatrix flag ws V := by
  unfold workMatrix
  rw [Matrix.toBlock_mul_eq_add _ (CleanWorkFrame flag ws), off_work_zero flag ws V hV,
    Matrix.mul_zero, add_zero]

theorem preservesWork_mul {N : ℕ} (flag : Fin N) (ws : List (Fin N))
    (U V : Matrix (Reg N) (Reg N) ℂ) (hU : PreservesWork flag ws U)
    (hV : PreservesWork flag ws V) : PreservesWork flag ws (U * V) := by
  intro x y hx hy
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : CleanWorkFrame flag ws z
  · rw [hU z y hz hy, zero_mul]
  · rw [hV x z hx hz, mul_zero]

/-- A finite square invariant block of a unitary is itself unitary. Only the
proved forward support condition is assumed; no inverse support is inserted. -/
theorem workMatrix_unitary {N : ℕ} (flag : Fin N) (ws : List (Fin N))
    (U : Matrix (Reg N) (Reg N) ℂ) (hU : U ∈ Matrix.unitaryGroup (Reg N) ℂ)
    (hframe : PreservesWork flag ws U) :
    workMatrix flag ws U ∈ Matrix.unitaryGroup (WorkBasis flag ws) ℂ := by
  have hu : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have h := workMatrix_mul flag ws Uᴴ U hframe
  rw [hu, workMatrix_one, workMatrix_star] at h
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  exact h.symm

/-- In finite dimension the forward invariant unitary frame is reducing.
This supplies the missing inverse support, rather than assuming it. -/
theorem preservesWork_star {N : ℕ} (flag : Fin N) (ws : List (Fin N))
    (U : Matrix (Reg N) (Reg N) ℂ) (hU : U ∈ Matrix.unitaryGroup (Reg N) ℂ)
    (hframe : PreservesWork flag ws U) : PreservesWork flag ws Uᴴ := by
  let F := CleanWorkFrame flag ws
  have hs : (Uᴴ).toBlock F (fun x => ¬F x) = 0 := by
    ext x y
    change star (U y.val x.val) = 0
    rw [hframe x.val y.val x.property y.property, star_zero]
  have hid : (1 : Matrix (Reg N) (Reg N) ℂ).toBlock F (fun x => ¬F x) = 0 := by
    ext x y
    have hxy : x.val ≠ y.val := fun he => y.property (he ▸ x.property)
    simp only [Matrix.toBlock_apply, Matrix.one_apply, if_neg hxy, Matrix.zero_apply]
  have hu : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have he := Matrix.toBlock_mul_eq_add F F (fun x => ¬F x) Uᴴ U
  rw [hu, hid, hs, Matrix.zero_mul, add_zero] at he
  have hsmall := workMatrix_unitary flag ws U hU hframe
  have hright : workMatrix flag ws U * (workMatrix flag ws U)ᴴ = 1 :=
    Unitary.mul_star_self_of_mem hsmall
  have hcross : U.toBlock F (fun x => ¬F x) = 0 := by
    calc
      _ = (1 : Matrix (WorkBasis flag ws) (WorkBasis flag ws) ℂ) *
          U.toBlock F (fun x => ¬F x) := (Matrix.one_mul _).symm
      _ = (workMatrix flag ws U * (workMatrix flag ws U)ᴴ) *
          U.toBlock F (fun x => ¬F x) := by rw [hright]
      _ = workMatrix flag ws U *
          ((workMatrix flag ws U)ᴴ * U.toBlock F (fun x => ¬F x)) := Matrix.mul_assoc _ _ _
      _ = 0 := by
        change workMatrix flag ws U * ((Uᴴ).toBlock F F * U.toBlock F (fun x => ¬F x)) = 0
        rw [← he, Matrix.mul_zero]
  intro x y hx hy
  have hz := congrArg (fun A => A ⟨x, hx⟩ ⟨y, hy⟩) hcross
  change U x y = 0 at hz
  change star (U x y) = 0
  rw [hz, star_zero]

/-- Actual selector-zero projector inside the work frame; all spectators remain. -/
noncomputable def workZeroProjector {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (ws : List (Fin N)) : Matrix (WorkBasis flag ws) (WorkBasis flag ws) ℂ :=
  Matrix.diagonal (fun x => if FixedAngle.labelValue label x.val = 0 then 1 else 0)

theorem workZeroProjector_isStarProjection {q N : ℕ} (label : Fin q → Fin N)
    (flag : Fin N) (ws : List (Fin N)) : IsStarProjection (workZeroProjector label flag ws) := by
  rw [isStarProjection_iff']
  constructor
  · change (workZeroProjector label flag ws) * (workZeroProjector label flag ws) = _
    rw [workZeroProjector, Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    split <;> simp
  · change (workZeroProjector label flag ws)ᴴ = workZeroProjector label flag ws
    ext x y
    by_cases hxy : x = y
    · subst y
      by_cases hz : FixedAngle.labelValue label x.val = 0 <;>
        simp [workZeroProjector, Matrix.conjTranspose_apply, hz]
    · simp [workZeroProjector, Matrix.conjTranspose_apply, hxy, Ne.symm hxy]

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
