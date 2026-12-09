import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicRotation
import Mathlib.Analysis.CStarAlgebra.Matrix
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Full-output error of the actual dyadic OAA word

The error operator includes every selector output. The numerical coefficient
accuracy is an explicit input here; proving it for the rational count compiler
is a separate obligation.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Matrix
open scoped Classical Matrix.Norms.L2Operator

private theorem corner_mul {I : Type*} [Fintype I] [DecidableEq I]
    (P A B : Matrix I I ℂ) (hpp : P * P = P) (hb : B * P = P * B) :
    (A * P) * (B * P) = (A * B) * P := by
  calc
    _ = A * (P * B) * P := by noncomm_ring
    _ = A * (B * P) * P := by rw [← hb]
    _ = (A * B) * (P * P) := by noncomm_ring
    _ = _ := by rw [hpp]

private theorem corner_star {I : Type*} [Fintype I] [DecidableEq I]
    (P A : Matrix I I ℂ) (hps : Pᴴ = P) (ha : A * P = P * A) :
    (A * P)ᴴ = Aᴴ * P := by
  have hs := congrArg Matrix.conjTranspose ha
  simp only [Matrix.conjTranspose_mul, hps] at hs
  rw [Matrix.conjTranspose_mul, hps, hs]

private theorem rotation_cubic (a b : ℝ) :
    realRotation a b * (realRotation a b)ᴴ * realRotation a b =
      ((a ^ 2 + b ^ 2 : ℝ) : ℂ) • realRotation a b := by
  rw [realRotation_star, realRotation_mul, realRotation_mul, realRotation_smul]
  congr 1 <;> ring

/-- The actual cubic, now evaluated on the actual target representation.
The equality controls a corner only; the full error below also uses unitarity. -/
theorem oaaCode_projected_rotation {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag target : Fin N) (ws : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q) :
    let P := workZeroProjector label flag ws
    let a := blockRealPart q e₀ e₁
    let b := blockImagPart q e₁ e₂
    P * workMatrix flag ws (finiteCodeWordMatrix N (oaaCode label flag target ws e₀ e₁ e₂)) * P =
      ((3 - 4 * (a ^ 2 + b ^ 2) : ℝ) : ℂ) •
        (targetFrame flag target ws (realRotation a b) * P) := by
  dsimp only
  let P := workZeroProjector label flag ws
  let a := blockRealPart q e₀ e₁
  let b := blockImagPart q e₁ e₂
  let V := targetFrame flag target ws (realRotation a b)
  have htf : flag ≠ target := fun he => hd.notMem (by simp [he])
  have htw : target ∉ ws := fun hm => hd.notMem (by simp [hm])
  have htl : ∀ i, label i ≠ target := by
    intro i he
    apply hd.notMem
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange, true_and]
    exact Or.inr (Or.inl ⟨i, he⟩)
  have hp := workZeroProjector_isStarProjection label flag ws
  have hpp : P * P = P := hp.isIdempotentElem.eq
  have hps : Pᴴ = P := hp.isSelfAdjoint.star_eq
  have hv : V * P = P * V := targetFrame_commutes_zero label flag target ws htl _
  have hvs : Vᴴ * P = P * Vᴴ := by
    have hh := congrArg Matrix.conjTranspose hv
    simpa only [Matrix.conjTranspose_mul, hps] using hh.symm
  have hc := blockCode_projected_target label hinj flag target ws hd hw e₀ e₁ e₂ h01 h12 h2
  dsimp only at hc
  rw [blockTargetMatrix_real] at hc
  have hshort : P * V * P = V * P := by rw [← hv, Matrix.mul_assoc, hpp]
  have hcubic : (V * P) * (V * P)ᴴ * (V * P) =
      ((a ^ 2 + b ^ 2 : ℝ) : ℂ) • (V * P) := by
    rw [corner_star P V hps hv, corner_mul P V Vᴴ hpp hvs,
      corner_mul P (V * Vᴴ) V hpp hv]
    have hh : V * Vᴴ * V = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) • V := by
      dsimp only [V]
      rw [← targetFrame_star, ← targetFrame_mul flag target ws htf htw,
        ← targetFrame_mul flag target ws htf htw, rotation_cubic, targetFrame_smul]
    rw [hh, Matrix.smul_mul]
  have ho := oaaCode_cubic label hinj flag target ws hd hw e₀ e₁ e₂ h01 h12 h2
  dsimp only at ho
  rw [hc] at ho
  change P * _ * P = 3 * (P * V * P) - 4 * ((P * V * P) * (P * V * P)ᴴ * (P * V * P)) at ho
  rw [hshort, hcubic] at ho
  rw [ho]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, sub_smul,
    mul_smul, ofNat_smul_eq_nsmul, nsmul_eq_mul]
  norm_num only [Nat.cast_ofNat]
  rfl

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
