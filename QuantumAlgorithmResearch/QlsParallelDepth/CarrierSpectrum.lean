module

public import QuantumAlgorithmResearch.QlsParallelDepth.WalkSpectrum
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!

The signed spectrum of the actual two-sector carrier inherits a strict
upper bound and the nonzero lower gap of the original scaled system.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator Classical

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.CarrierSpectrum

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem mask_norm (b : I) : ‖WalkSpectrum.maskMatrix b‖ ≤ 1 := by
  rw [WalkSpectrum.maskMatrix, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  split <;> simp

omit [Fintype I] in
private theorem mask_hermitian (b : I) : (WalkSpectrum.maskMatrix b).IsHermitian := by
  change (WalkSpectrum.maskMatrix b)ᴴ = _
  ext i j
  by_cases e : i = j
  · subst j
    by_cases e : i = b <;> simp [WalkSpectrum.maskMatrix, e]
  · simp [WalkSpectrum.maskMatrix, e, Ne.symm e]

private theorem mask_idempotent (b : I) :
    WalkSpectrum.maskMatrix b * WalkSpectrum.maskMatrix b = WalkSpectrum.maskMatrix b := by
  unfold WalkSpectrum.maskMatrix
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split <;> simp

private theorem toEuclidean_mul_apply (A B : Matrix I I ℂ) (v : EuclideanSpace ℂ I) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  change Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) (A * B) v = _
  rw [map_mul]
  rfl

private theorem norm_mul_apply (A : Matrix I I ℂ) (v : EuclideanSpace ℂ I) :
    ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ :=
  (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) A).le_opNorm v

/-- For a real eigenpair of the scaled carrier, the two sector equations
give the full spectral promise using only the bounds on the original system. -/
theorem carrier_eigenvalues (A : Matrix I I ℂ) (b : I) (hA : A.IsHermitian)
    (H : Matrix (I ⊕ I) (I ⊕ I) ℂ) (hH : H.IsHermitian)
    (hCarrier : H = WalkSpectrum.carrierMatrix A b) (gap bound : ℝ)
    (hbound : 0 ≤ bound) (ha : ‖A‖ ≤ bound)
    (hgap : ∀ v : EuclideanSpace ℂ I, gap * ‖v‖ ≤ ‖A.toEuclideanLin v‖)
    (j : I ⊕ I) :
    |hH.eigenvalues j| ≤ bound ∧ (hH.eigenvalues j = 0 ∨ gap ≤ |hH.eigenvalues j|) := by
  let v := hH.eigenvectorBasis j
  let e := hH.eigenvalues j
  let M := WalkSpectrum.maskMatrix b
  let P := M.toEuclideanLin
  let L := A.toEuclideanLin
  let x := WithLp.toLp 2 (v.ofLp ∘ Sum.inl)
  let y := WithLp.toLp 2 (v.ofLp ∘ Sum.inr)
  have heq : H *ᵥ v.ofLp = (e : ℂ) • v.ofLp := hH.mulVec_eigenvectorBasis j
  rw [hCarrier, WalkSpectrum.carrierMatrix, Matrix.fromBlocks_mulVec] at heq
  simp only [Matrix.zero_mulVec, zero_add, add_zero] at heq
  have hx : L (P y) = (e : ℂ) • x := by
    rw [← toEuclidean_mul_apply]
    apply WithLp.ofLp_injective
    funext i
    exact congrFun heq (Sum.inl i)
  have hy : P (L x) = (e : ℂ) • y := by
    rw [← toEuclidean_mul_apply]
    apply WithLp.ofLp_injective
    funext i
    exact congrFun heq (Sum.inr i)
  have hnz : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    have hz : v = 0 := by
      apply WithLp.ofLp_injective
      funext i
      rcases i with i | i
      · exact congrFun (congrArg WithLp.ofLp h.1) i
      · exact congrFun (congrArg WithLp.ofLp h.2) i
    have h := hH.eigenvectorBasis.orthonormal.norm_eq_one j
    simp [show hH.eigenvectorBasis j = 0 from hz] at h
  have hP : P.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.2 (mask_hermitian b)
  have hPdel (v : EuclideanSpace ℂ I) : P (P v) = P v := by
    change M.toEuclideanLin (M.toEuclideanLin v) = M.toEuclideanLin v
    rw [← toEuclidean_mul_apply, mask_idempotent]
  have hpnorm (v : EuclideanSpace ℂ I) : ‖P v‖ ≤ ‖v‖ :=
    (norm_mul_apply M v).trans (mul_le_of_le_one_left (norm_nonneg _) (mask_norm b))
  have hlnorm (v : EuclideanSpace ℂ I) : ‖L v‖ ≤ bound * ‖v‖ :=
    (norm_mul_apply A v).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have hnx : |e| * ‖x‖ ≤ bound * ‖y‖ := by
    have h := (hlnorm (P y)).trans (mul_le_mul_of_nonneg_left (hpnorm y) hbound)
    rw [hx, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have hny : |e| * ‖y‖ ≤ bound * ‖x‖ := by
    have h := (hpnorm (L x)).trans (hlnorm x)
    rw [hy, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  constructor
  · rcases le_total ‖x‖ ‖y‖ with hr | hr
    · have hp : 0 < ‖y‖ := hnz.elim (fun h => (norm_pos_iff.2 h).trans_le hr) norm_pos_iff.2
      exact (mul_le_mul_iff_of_pos_right hp).1 (hny.trans (mul_le_mul_of_nonneg_left hr hbound))
    · have hp : 0 < ‖x‖ := hnz.elim norm_pos_iff.2 (fun h => (norm_pos_iff.2 h).trans_le hr)
      exact (mul_le_mul_iff_of_pos_right hp).1 (hnx.trans (mul_le_mul_of_nonneg_left hr hbound))
  · by_cases hn : e = 0
    · exact Or.inl hn
    · exact Or.inr (WalkSpectrum.carrier_nonzero_eigen_gap L P
        (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) hP hPdel gap e hgap hn x y hnz hx hy)

/-- Moving a real scalar into the two off-diagonal products gives the
carrier of the scaled matrix. -/
theorem carrier_smul (A : Matrix I I ℂ) (b : I) (r : ℂ) :
    WalkSpectrum.carrierMatrix (r • A) b = r • WalkSpectrum.carrierMatrix A b := by
  unfold WalkSpectrum.carrierMatrix
  rw [Matrix.smul_mul, Matrix.mul_smul]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp

end QuantumAlgorithmResearch.QlsParallelDepth.CarrierSpectrum
