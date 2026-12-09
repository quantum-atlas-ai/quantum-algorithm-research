import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicError
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # All-selector error, derived from the same emitted word and unitarity -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Matrix
open scoped Classical Matrix.Norms.L2Operator

private theorem gram_from_corner {I : Type*} [Fintype I] [DecidableEq I]
    (P W U V : Matrix I I ℂ) (f k : ℝ) (hp : IsStarProjection P)
    (hw : W ∈ Matrix.unitaryGroup I ℂ) (hu : U ∈ Matrix.unitaryGroup I ℂ)
    (hup : U * P = P * U) (hvp : V * P = P * V) (hcorner : P * W * P = (f : ℂ) • (V * P))
    (hcross : Uᴴ * V + Vᴴ * U = (k : ℂ) • 1) :
    ((W - U) * P)ᴴ * ((W - U) * P) = ((2 - f * k : ℝ) : ℂ) • P := by
  have hpp : P * P = P := hp.isIdempotentElem.eq
  have hps : Pᴴ = P := hp.isSelfAdjoint.star_eq
  have hus : Uᴴ * P = P * Uᴴ := by
    have hs := congrArg Matrix.conjTranspose hup
    simpa only [Matrix.conjTranspose_mul, hps] using hs.symm
  have ht : P * Uᴴ * W * P = (f : ℂ) • (Uᴴ * V * P) := by
    calc
      _ = Uᴴ * (P * W * P) := by rw [← hus]; noncomm_ring
      _ = _ := by rw [hcorner, Matrix.mul_smul]; simp only [Matrix.mul_assoc]
  have hts : P * Wᴴ * U * P = (f : ℂ) • (P * Vᴴ * U) := by
    have hs := congrArg Matrix.conjTranspose ht
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hps,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mul_assoc] using hs
  have hvs : Vᴴ * P = P * Vᴴ := by
    have hs := congrArg Matrix.conjTranspose hvp
    simpa only [Matrix.conjTranspose_mul, hps] using hs.symm
  have hsum : P * Uᴴ * W * P + P * Wᴴ * U * P = ((f * k : ℝ) : ℂ) • P := by
    rw [ht, hts, ← hvs, Matrix.mul_assoc Vᴴ P U, ← hup, ← Matrix.mul_assoc,
      ← smul_add, ← Matrix.add_mul, hcross, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    simp only [Complex.ofReal_mul]
  have hww : P * Wᴴ * W * P = P := by
    have hh : Wᴴ * W = 1 := Unitary.star_mul_self_of_mem hw
    rw [Matrix.mul_assoc P Wᴴ W, hh, Matrix.mul_one, hpp]
  have huu : P * Uᴴ * U * P = P := by
    have hh : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hu
    rw [Matrix.mul_assoc P Uᴴ U, hh, Matrix.mul_one, hpp]
  calc
    _ = P * Wᴴ * W * P + P * Uᴴ * U * P -
        (P * Uᴴ * W * P + P * Wᴴ * U * P) := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, hps]
      noncomm_ring
    _ = P + P - ((f * k : ℝ) : ℂ) • P := by rw [hww, huu, hsum]
    _ = _ := by
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, sub_smul,
        ofNat_smul_eq_nsmul, nsmul_eq_mul]
      norm_num only [Nat.cast_ofNat]
      rw [two_mul]

private theorem rotation_cross (a b c s : ℝ) :
    (realRotation c s)ᴴ * realRotation a b + (realRotation a b)ᴴ * realRotation c s =
      ((2 * (c * a + s * b) : ℝ) : ℂ) • 1 := by
  rw [realRotation_star, realRotation_star, realRotation_mul, realRotation_mul,
    realRotation_add, ← realRotation_scalar]
  congr 1 <;> ring

/-- Full-output Gram identity. There is deliberately no left projector on
the error: all selector failure amplitudes contribute to its norm. -/
theorem oaaCode_error_gram {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag target : Fin N) (ws : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q)
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    let P := workZeroProjector label flag ws
    let W := workMatrix flag ws (finiteCodeWordMatrix N (oaaCode label flag target ws e₀ e₁ e₂))
    let U := targetFrame flag target ws (realRotation c s)
    let a := blockRealPart q e₀ e₁
    let b := blockImagPart q e₁ e₂
    ((W - U) * P)ᴴ * ((W - U) * P) =
      ((2 - 2 * (3 - 4 * (a ^ 2 + b ^ 2)) * (c * a + s * b) : ℝ) : ℂ) • P := by
  dsimp only
  have htf : flag ≠ target := fun he => hd.notMem (by simp [he])
  have htw : target ∉ ws := fun hm => hd.notMem (by simp [hm])
  have htl : ∀ i, label i ≠ target := by
    intro i he
    apply hd.notMem
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange, true_and]
    exact Or.inr (Or.inl ⟨i, he⟩)
  let a := blockRealPart q e₀ e₁
  let b := blockImagPart q e₁ e₂
  have hcross :
      (targetFrame flag target ws (realRotation c s))ᴴ * targetFrame flag target ws (realRotation a b) +
        (targetFrame flag target ws (realRotation a b))ᴴ * targetFrame flag target ws (realRotation c s) =
      ((2 * (c * a + s * b) : ℝ) : ℂ) • 1 := by
    rw [← targetFrame_star, ← targetFrame_star,
      ← targetFrame_mul flag target ws htf htw, ← targetFrame_mul flag target ws htf htw,
      ← targetFrame_add, rotation_cross, targetFrame_smul, targetFrame_one]
  have hh := gram_from_corner (workZeroProjector label flag ws)
    (workMatrix flag ws (finiteCodeWordMatrix N (oaaCode label flag target ws e₀ e₁ e₂)))
    (targetFrame flag target ws (realRotation c s)) (targetFrame flag target ws (realRotation a b))
    (3 - 4 * (a ^ 2 + b ^ 2)) (2 * (c * a + s * b))
    (workZeroProjector_isStarProjection label flag ws)
    ((oaa_endpoint label hinj flag target ws hd hw e₀ e₁ e₂ h01 h12 h2).2.2.2.1)
    (targetFrame_unitary flag target ws htf htw _ (realRotation_unitary c s hcs))
    (targetFrame_commutes_zero label flag target ws htl _)
    (targetFrame_commutes_zero label flag target ws htl _)
    (oaaCode_projected_rotation label hinj flag target ws hd hw e₀ e₁ e₂ h01 h12 h2) hcross
  convert hh using 1
  congr 1
  push_cast
  ring

/-- Scalar estimate used by the actual full-output consumer. -/
theorem rotation_error_scalar (a b c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hz : (a - c / 2) ^ 2 + (b - s / 2) ^ 2 ≤ 1) :
    0 ≤ 2 - 2 * (3 - 4 * (a ^ 2 + b ^ 2)) * (c * a + s * b) ∧
      2 - 2 * (3 - 4 * (a ^ 2 + b ^ 2)) * (c * a + s * b) ≤
        20 * ((a - c / 2) ^ 2 + (b - s / 2) ^ 2) := by
  let x := a - c / 2
  let y := b - s / 2
  let z := x ^ 2 + y ^ 2
  let t := c * x + s * y
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hz1 : z ≤ 1 := hz
  have ht2 : t ^ 2 ≤ z := by
    have he : z - t ^ 2 = (s * x - c * y) ^ 2 := by
      calc
        _ = (c ^ 2 + s ^ 2) * z - t ^ 2 := by rw [hcs, one_mul]
        _ = _ := by dsimp [z, t]; ring
    nlinarith [sq_nonneg (s * x - c * y)]
  have ht1 : t ≤ 1 := by nlinarith [sq_nonneg (t - 1)]
  have htz : t * z ≤ z := by nlinarith [mul_le_mul_of_nonneg_right ht1 hz0]
  have he : 2 - 2 * (3 - 4 * (a ^ 2 + b ^ 2)) * (c * a + s * b) =
      4 * z + 8 * t ^ 2 + 8 * t * z := by
    dsimp [z, t, x, y]
    linear_combination (4 * a ^ 2 + 2 * a * c + 4 * b ^ 2 + 2 * b * s - c ^ 2 - s ^ 2 - 2) * hcs
  rw [he]
  constructor
  · have hid : 4 * z + 8 * t ^ 2 + 8 * t * z =
        8 * (t + z / 2) ^ 2 + 4 * z - 2 * z ^ 2 := by ring
    rw [hid]
    nlinarith [sq_nonneg (t + z / 2), mul_nonneg hz0 (sub_nonneg.mpr hz1)]
  · change _ ≤ 20 * z
    nlinarith only [ht2, htz]

/-- Quantitative all-selector operator error from numerical coefficient
accuracy. This does not yet assert that the rational compiler supplies it. -/
theorem oaaCode_error_norm {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag target : Fin N) (ws : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q)
    (c s K : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hK : 4 ≤ K)
    (hacc : (blockRealPart q e₀ e₁ - c / 2) ^ 2 +
      (blockImagPart q e₁ e₂ - s / 2) ^ 2 ≤ 5 / K ^ 2) :
    ‖(workMatrix flag ws (finiteCodeWordMatrix N (oaaCode label flag target ws e₀ e₁ e₂)) -
      targetFrame flag target ws (realRotation c s)) * workZeroProjector label flag ws‖ ≤ 12 / K := by
  let a := blockRealPart q e₀ e₁
  let b := blockImagPart q e₁ e₂
  let P := workZeroProjector label flag ws
  let E := (workMatrix flag ws (finiteCodeWordMatrix N (oaaCode label flag target ws e₀ e₁ e₂)) -
    targetFrame flag target ws (realRotation c s)) * P
  let κ := 2 - 2 * (3 - 4 * (a ^ 2 + b ^ 2)) * (c * a + s * b)
  have hK0 : 0 < K := by linarith
  have hz : (a - c / 2) ^ 2 + (b - s / 2) ^ 2 ≤ 1 := by
    have hf : 5 / K ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hK0)).mpr (by nlinarith)
    exact hacc.trans hf
  have hκ := rotation_error_scalar a b c s hcs hz
  have hg : Eᴴ * E = (κ : ℂ) • P :=
    oaaCode_error_gram label hinj flag target ws hd hw e₀ e₁ e₂ h01 h12 h2 c s hcs
  have hn : ‖E‖ * ‖E‖ ≤ κ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hg, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hκ.1]
    exact mul_le_of_le_one_right hκ.1 (IsStarProjection.norm_le P
      (workZeroProjector_isStarProjection label flag ws))
  have hsquare : ‖E‖ ^ 2 ≤ (10 / K) ^ 2 := by
    calc
      _ ≤ 20 * ((a - c / 2) ^ 2 + (b - s / 2) ^ 2) := by nlinarith [hκ.2]
      _ ≤ 20 * (5 / K ^ 2) := mul_le_mul_of_nonneg_left hacc (by norm_num)
      _ = _ := by ring
  have hten : ‖E‖ ≤ 10 / K := by
    have hq : 0 ≤ 10 / K := by positivity
    nlinarith [norm_nonneg E, sq_nonneg (‖E‖ - 10 / K)]
  exact hten.trans (div_le_div_of_nonneg_right (by norm_num) hK0.le)

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
