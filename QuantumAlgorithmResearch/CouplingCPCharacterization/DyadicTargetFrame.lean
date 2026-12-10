import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicOAA
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # The actual target-wire representation on the comparison-work frame

No selector or spectator is discarded. The representation is obtained by
restricting Frozen's physical `wireGate`, with its support proved explicitly.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open scoped Classical

noncomputable def targetFrame {N : ℕ} (flag target : Fin N) (ws : List (Fin N))
    (A : Matrix Bool Bool ℂ) : Matrix (WorkBasis flag ws) (WorkBasis flag ws) ℂ :=
  workMatrix flag ws (wireGate N target A)

theorem wireGate_preserves_work {N : ℕ} (flag target : Fin N) (ws : List (Fin N))
    (htf : flag ≠ target) (htw : target ∉ ws) (A : Matrix Bool Bool ℂ) :
    PreservesWork flag ws (wireGate N target A) := by
  intro x y hx hy
  rw [wireGate_apply]
  apply if_neg
  intro hs
  apply hy
  constructor
  · rw [hs flag htf]; exact hx.1
  · intro w hw
    rw [hs w (fun he => htw (he ▸ hw))]
    exact hx.2 w hw

@[simp] theorem targetFrame_one {N : ℕ} (flag target : Fin N) (ws : List (Fin N)) :
    targetFrame flag target ws 1 = 1 := by
  simp [targetFrame, wireGate_one]

@[simp] theorem targetFrame_star {N : ℕ} (flag target : Fin N) (ws : List (Fin N))
    (A : Matrix Bool Bool ℂ) : targetFrame flag target ws Aᴴ = (targetFrame flag target ws A)ᴴ := by
  rw [targetFrame, ← wireGate_conjTranspose, workMatrix_star]; rfl

theorem targetFrame_mul {N : ℕ} (flag target : Fin N) (ws : List (Fin N))
    (htf : flag ≠ target) (htw : target ∉ ws) (A B : Matrix Bool Bool ℂ) :
    targetFrame flag target ws (A * B) = targetFrame flag target ws A * targetFrame flag target ws B := by
  rw [targetFrame, ← wireGate_mul,
    workMatrix_mul flag ws _ _ (wireGate_preserves_work flag target ws htf htw B)]
  rfl

@[simp] theorem targetFrame_add {N : ℕ} (flag target : Fin N) (ws : List (Fin N))
    (A B : Matrix Bool Bool ℂ) :
    targetFrame flag target ws (A + B) = targetFrame flag target ws A + targetFrame flag target ws B := by
  ext y x
  change wireGate N target (A + B) y.val x.val =
    wireGate N target A y.val x.val + wireGate N target B y.val x.val
  simp only [wireGate_apply, Matrix.add_apply]
  split <;> simp

@[simp] theorem targetFrame_smul {N : ℕ} (flag target : Fin N) (ws : List (Fin N))
    (c : ℂ) (A : Matrix Bool Bool ℂ) :
    targetFrame flag target ws (c • A) = c • targetFrame flag target ws A := by
  ext y x
  change wireGate N target (c • A) y.val x.val = c * wireGate N target A y.val x.val
  simp only [wireGate_apply, Matrix.smul_apply, smul_eq_mul]
  split <;> simp

theorem targetFrame_unitary {N : ℕ} (flag target : Fin N) (ws : List (Fin N))
    (htf : flag ≠ target) (htw : target ∉ ws) (A : Matrix Bool Bool ℂ)
    (hA : A ∈ Matrix.unitaryGroup Bool ℂ) :
    targetFrame flag target ws A ∈ Matrix.unitaryGroup (WorkBasis flag ws) ℂ :=
  workMatrix_unitary flag ws _ (wireGate_unitary N target A hA)
    (wireGate_preserves_work flag target ws htf htw A)

theorem targetFrame_commutes_zero {q N : ℕ} (label : Fin q → Fin N)
    (flag target : Fin N) (ws : List (Fin N)) (ht : ∀ i, label i ≠ target)
    (A : Matrix Bool Bool ℂ) :
    targetFrame flag target ws A * workZeroProjector label flag ws =
      workZeroProjector label flag ws * targetFrame flag target ws A := by
  ext y x
  simp only [workZeroProjector, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change wireGate N target A y.val x.val * (if labelValue label x.val = 0 then 1 else 0) =
    (if labelValue label y.val = 0 then 1 else 0) * wireGate N target A y.val x.val
  rw [wireGate_apply]
  split
  · rename_i hs
    have he : labelValue label y.val = labelValue label x.val := by
      have hf : (fun i => y.val (label i)) = (fun i => x.val (label i)) :=
        funext (fun i => hs (label i) (ht i))
      exact congrArg (fun f : Fin q → Bool => (BitVec.ofBoolListLE (List.ofFn f)).toNat) hf
    rw [he]; ring
  · simp

/-- The all-entry corner proved from the emitted block is the physical
target representation between the actual selector-zero projectors. -/
theorem blockCode_projected_target {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag target : Fin N) (ws : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q) :
    let P := workZeroProjector label flag ws
    P * workMatrix flag ws (finiteCodeWordMatrix N (blockCode label flag target ws e₀ e₁ e₂)) * P =
      P * targetFrame flag target ws (blockTargetMatrix q e₀ e₁ e₂) * P := by
  dsimp only
  ext y x
  rw [blockCode_projected_entry label hinj flag target ws hd hw e₀ e₁ e₂ h01 h12 h2]
  simp only [workZeroProjector, Matrix.diagonal_mul, Matrix.mul_diagonal]
  change _ = ((if labelValue label y.val = 0 then 1 else 0) *
    wireGate N target (blockTargetMatrix q e₀ e₁ e₂) y.val x.val) *
      (if labelValue label x.val = 0 then 1 else 0)
  rw [wireGate_apply]
  split_ifs <;> simp_all

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
