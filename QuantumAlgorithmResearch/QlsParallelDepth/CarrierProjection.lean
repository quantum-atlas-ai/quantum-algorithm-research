module

public import QuantumAlgorithmResearch.QlsParallelDepth.ActiveFrame
public import QuantumAlgorithmResearch.QlsParallelDepth.ZeroModeMatrix

/-!

The zero selector on the paired walk frame projects the original signal
onto the true kernel of the compressed Hermitian carrier.
-/

@[expose] public section

open Matrix
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.CarrierProjection

variable {I : Type} [Fintype I] [DecidableEq I]

/-- An orthogonal projector onto the nullspace is obtained by retaining
the zero entries of the exact Hermitian diagonalization. -/
theorem zero_projection (H : Matrix I I ℂ) (hH : H.IsHermitian) :
    let Z := (hH.eigenvectorUnitary : Matrix I I ℂ)
    let Q := ZeroModeMatrix.projector Z hH.eigenvalues
    Q.IsHermitian ∧ H * Q = 0 ∧ ∀ v : I → ℂ, H *ᵥ v = 0 → Q *ᵥ v = v := by
  let Z := (hH.eigenvectorUnitary : Matrix I I ℂ)
  let d := hH.eigenvalues
  let Q := ZeroModeMatrix.projector Z d
  let D := diagonal (fun i => (d i : ℂ))
  have ⟨hZ, hZ'⟩ : Zᴴ * Z = 1 ∧ Z * Zᴴ = 1 :=
    ⟨Matrix.mem_unitaryGroup_iff'.mp (SetLike.coe_mem hH.eigenvectorUnitary),
      Matrix.mem_unitaryGroup_iff.mp (SetLike.coe_mem hH.eigenvectorUnitary)⟩
  have hHD : H * Z = Z * D := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    change H = Z * D * Zᴴ at hs
    calc
      H * Z = (Z * D) * (Zᴴ * Z) := by rw [← Matrix.mul_assoc, ← hs]
      _ = Z * D := by rw [hZ, Matrix.mul_one]
  have hD0 : D * ZeroModeMatrix.selector d = 0 := by
    rw [ZeroModeMatrix.selector, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1
    funext i
    by_cases hi : d i = 0 <;> simp [hi]
  have hHQ : H * Q = 0 := by
    unfold Q ZeroModeMatrix.projector
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hHD, Matrix.mul_assoc Z D, hD0,
      Matrix.mul_zero, Matrix.zero_mul]
  refine ⟨ZeroModeMatrix.projector_hermitian Z d, hHQ, ?_⟩
  intro v hv
  let w := Zᴴ *ᵥ v
  have hvw : Z *ᵥ w = v := by
    rw [show Z *ᵥ w = (Z * Zᴴ) *ᵥ v by exact Matrix.mulVec_mulVec _ _ _, hZ', Matrix.one_mulVec]
  have hdw : D *ᵥ w = 0 := by
    have h := hv
    rw [← hvw, Matrix.mulVec_mulVec, hHD, ← Matrix.mulVec_mulVec] at h
    have hc := congrArg (fun x : I → ℂ => Zᴴ *ᵥ x) h
    simpa only [Matrix.mulVec_mulVec _ Zᴴ Z, hZ, Matrix.one_mulVec, Matrix.mulVec_zero] using hc
  have hQw : ZeroModeMatrix.selector d *ᵥ w = w := by
    funext i
    rw [ZeroModeMatrix.selector, Matrix.mulVec_diagonal]
    by_cases hi : d i = 0
    · simp [hi]
    · have hi' : (d i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hi
      have h := congrFun hdw i
      rw [show (D *ᵥ w) i = (d i : ℂ) * w i by exact Matrix.mulVec_diagonal _ _ _] at h
      simp [hi, (mul_eq_zero.mp h).resolve_left hi']
  change Q *ᵥ v = _
  rw [show Q *ᵥ v = Z *ᵥ (ZeroModeMatrix.selector d *ᵥ w) by
      simp only [Q, ZeroModeMatrix.projector, w, Matrix.mulVec_mulVec, Matrix.mul_assoc], hQw, hvw]

omit [DecidableEq I] in
private theorem dot_adjoint (Q : Matrix I I ℂ) (x y : I → ℂ) :
    star x ⬝ᵥ (Q *ᵥ y) = star (Qᴴ *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]

/-- The upper block of any orthogonal projection onto the actual carrier
kernel is the normalized inverse-solution projector. -/
theorem upper_solution {M : Matrix I I ℂ} (A : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)) (b : I)
    (hA : ∀ x, M *ᵥ x = A x) (s : ℂ) (hs : s ≠ 0)
    (Q : Matrix (I ⊕ I) (I ⊕ I) ℂ) (hQ : Q.IsHermitian)
    (hImage : (s • WalkSpectrum.carrierMatrix M b) * Q = 0)
    (hFix : ∀ v, (s • WalkSpectrum.carrierMatrix M b) *ᵥ v = 0 → Q *ᵥ v = v) :
    Q.submatrix Sum.inl Sum.inl = Postselection.solutionProjector (WindowOnWalk.solution A b) := by
  let x := WindowOnWalk.solution A b
  let x' : I ⊕ I → ℂ := Sum.elim x 0
  obtain ⟨q, _, hq⟩ := WindowOnWalk.solution_scale A b
  have hker : WalkSpectrum.carrier A b (x, 0) = 0 := by
    apply Prod.ext
    · change A (WalkSpectrum.mask b 0) = 0
      rw [map_zero, map_zero]
    · unfold x WindowOnWalk.solution
      change WalkSpectrum.mask b (A (_ • A.symm (Pi.single b 1))) = 0
      rw [map_smul, LinearEquiv.apply_symm_apply, map_smul]
      have hb : WalkSpectrum.mask b (Pi.single b (1 : ℂ)) = 0 := by
        funext i
        by_cases hi : i = b <;> simp [WalkSpectrum.mask, hi]
      rw [hb, smul_zero]
  have hxx : Q *ᵥ x' = x' := by
    apply hFix
    rw [Matrix.smul_mulVec, WalkSpectrum.carrierMatrix_mulVec M A b hA x 0, hker]
    funext i
    cases i <;> simp
  have hnorm : star x ⬝ᵥ x = 1 := by
    have hn := congrArg Complex.ofReal (WindowOnWalk.solution_norm A b)
    rw [Complex.ofReal_one, Complex.ofReal_sum] at hn
    unfold dotProduct
    rw [← hn]
    refine Finset.sum_congr rfl fun i _ => ?_
    change star (x i) * x i = Complex.ofReal (‖x i‖ ^ 2)
    rw [mul_comm]
    change x i * (starRingEnd ℂ) (x i) = _
    rw [Complex.mul_conj, Complex.sq_norm]
  ext i j
  let ej := (Pi.single (Sum.inl j) 1 : I ⊕ I → ℂ)
  let v := Q *ᵥ ej
  have hv0 : WalkSpectrum.carrierMatrix M b *ᵥ v = 0 := by
    apply (smul_eq_zero.mp ?_).resolve_left hs
    rw [← Matrix.smul_mulVec, Matrix.mulVec_mulVec, hImage, Matrix.zero_mulVec]
  let u := v ∘ Sum.inl
  let w := v ∘ Sum.inr
  have hv : v = Sum.elim u w := by funext i; cases i <;> rfl
  rw [hv, WalkSpectrum.carrierMatrix_mulVec M A b hA] at hv0
  have hker' : WalkSpectrum.carrier A b (u, w) = 0 := by
    apply Prod.ext
    · funext k; exact congrFun hv0 (Sum.inl k)
    · funext k; exact congrFun hv0 (Sum.inr k)
  have hu := ((WalkSpectrum.carrier_kernel_iff A b u w).1 hker').1
  rw [hq, smul_smul] at hu
  let cost := A u b * q
  have hc : star x' ⬝ᵥ v = cost := by
    simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, x', hv, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, star_zero, zero_mul, Finset.sum_const_zero, add_zero]
    change (∑ i, star (x i) * u i) = _
    rw [hu]
    change star x ⬝ᵥ (cost • x) = _
    rw [dotProduct_smul, hnorm, smul_eq_mul, mul_one]
  have hc' : star x' ⬝ᵥ v = star (x j) := by
    rw [dot_adjoint, show Qᴴ = Q from hQ, hxx]
    simp [ej, dotProduct, Pi.single_apply, x']
  have hcost := hc.symm.trans hc'
  change Q (Sum.inl i) (Sum.inl j) = x i * star (x j)
  calc
    _ = u i := by simp [u, v, ej]
    _ = _ := by
      rw [hu]
      change cost * x i = x i * star (x j)
      rw [hcost, mul_comm]

/-- Include the upper carrier sector, with zero in the lower sector. -/
noncomputable def upper : Matrix (I ⊕ I) I ℂ := fromRows 1 0

/-- Reading a matrix through the upper-sector inclusion is the ordinary
upper-left block. -/
theorem upper_corner (M : Matrix (I ⊕ I) (I ⊕ I) ℂ) :
    (upper : Matrix (I ⊕ I) I ℂ)ᴴ * M * upper = M.submatrix Sum.inl Sum.inl := by
  let M₁₁ := M.toBlocks₁₁
  let M₁₂ := M.toBlocks₁₂
  let M₂₁ := M.toBlocks₂₁
  let M₂₂ := M.toBlocks₂₂
  have hm : fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ = M := Matrix.fromBlocks_toBlocks M
  conv_lhs => rw [← hm]
  simp [upper, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows, M₁₁, Matrix.toBlocks₁₁]
  rfl

/-- Both copies of a compressed eigenvalue are stationary together. The
zero selector in the paired coordinates is exactly the kernel projector. -/
theorem paired_selector (Z : Matrix (I ⊕ I) (I ⊕ I) ℂ) (eigen : I ⊕ I → ℝ) :
    WindowOnWalk.zeroCorner (ActiveFrame.coordinates Z * upper) (Sum.elim eigen eigen) =
      (ZeroModeMatrix.projector Z eigen).submatrix Sum.inl Sum.inl := by
  let D := ZeroModeMatrix.selector eigen
  have hd : diagonal (fun i => if Sum.elim eigen eigen i = 0 then (1 : ℂ) else 0) =
      fromBlocks D 0 0 D := by
    ext i j
    cases i <;> cases j <;> simp [D, ZeroModeMatrix.selector, Matrix.diagonal_apply] <;> rfl
  have hreal : star ActiveFrame.inverseSqrtTwo = ActiveFrame.inverseSqrtTwo := Complex.conj_ofReal _
  have hs : ActiveFrame.inverseSqrtTwo * ActiveFrame.inverseSqrtTwo = (1 / 2 : ℂ) := by
    unfold ActiveFrame.inverseSqrtTwo
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hc : (ActiveFrame.coordinates Z)ᴴ * fromBlocks D 0 0 D * ActiveFrame.coordinates Z =
      ZeroModeMatrix.projector Z eigen := by
    unfold ActiveFrame.coordinates ZeroModeMatrix.projector
    rw [Matrix.conjTranspose_smul, hreal, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hs, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
    simp only [Matrix.mul_zero, add_zero, zero_add, ← two_smul ℂ, smul_smul]
    change _ = Z * D * Zᴴ
    norm_num
  unfold WindowOnWalk.zeroCorner
  rw [hd, ← upper_corner]
  calc
    _ = upperᴴ * ((ActiveFrame.coordinates Z)ᴴ * fromBlocks D 0 0 D * ActiveFrame.coordinates Z) * upper := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hc]

end QuantumAlgorithmResearch.QlsParallelDepth.CarrierProjection
