import QuantumAlgorithmResearch.QuantumMaxCutConstructive.StarBoundsAndGramRounding
set_option backward.isDefEq.respectTransparency false
/-!
# Compression of incident singlet projectors

For distinct vertices `u`, `v`, and `w` in an arbitrary finite qubit system,
`P_uv * P_uw * P_uv = (1/4) • P_uv`, and likewise with the two edges exchanged.
The proof uses only the existing three-vertex anticommutator identities and
idempotence. It supplies a local operator relation; no general-graph spectral
bound or approximation algorithm is asserted here.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.PhysicalGlobalState
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.TriangleSpectralBound
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.StarBoundsAndGramRounding

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.IncidentProjectorCompression

private theorem compression_of_two_anticommutators
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q R : Matrix ι ι ℂ) (hP : P * P = P)
    (hPQ : P * Q + Q * P = (1 / 2 : ℂ) • P + (1 / 2 : ℂ) • Q - (1 / 2 : ℂ) • R)
    (hPR : P * R + R * P = (1 / 2 : ℂ) • P + (1 / 2 : ℂ) • R - (1 / 2 : ℂ) • Q) :
    P * Q * P = (1 / 4 : ℂ) • P := by
  have hQP : P * Q * P * P = P * Q * P := by
    simp only [mul_assoc, hP]
  have hRP : P * R * P * P = P * R * P := by
    simp only [mul_assoc, hP]
  have h₁ := congrArg (fun X : Matrix ι ι ℂ => P * X * P) hPQ
  have h₂ := congrArg (fun X : Matrix ι ι ℂ => P * X * P) hPR
  simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, ← mul_assoc, hP, hQP, hRP] at h₁ h₂
  ext i j
  have h₁ij := congr_fun (congr_fun h₁ i) j
  have h₂ij := congr_fun (congr_fun h₂ i) j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h₁ij h₂ij ⊢
  linear_combination (3 / 4 : ℂ) * h₁ij - (1 / 4 : ℂ) * h₂ij

/-- Compressing a singlet projector on `uw` to the singlet subspace on `uv`
gives exactly one quarter of the latter projector. All vertices are distinct;
the ambient finite qubit space can contain additional vertices. -/
theorem embedTwoQubit_qmcEdgeTerm_compress_shared
    {V : Type*} [DecidableEq V] [Fintype V]
    (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    embedTwoQubit u v qmcEdgeTerm * embedTwoQubit u w qmcEdgeTerm *
        embedTwoQubit u v qmcEdgeTerm =
      (1 / 4 : ℂ) • embedTwoQubit u v qmcEdgeTerm := by
  have hPQ := embedTwoQubit_qmcEdgeTerm_anticomm u v w huv hvw huw
  have hPR := embedTwoQubit_qmcEdgeTerm_anticomm v u w huv.symm huw hvw
  rw [embedTwoQubit_qmcEdgeTerm_symm u v huv] at hPR
  exact compression_of_two_anticommutators
    (embedTwoQubit u v qmcEdgeTerm) (embedTwoQubit u w qmcEdgeTerm)
    (embedTwoQubit v w qmcEdgeTerm)
    (embedTwoQubit_qmcEdgeTerm_idem u v huv) hPQ hPR

/-- The reverse compression identity for the same two incident edges. -/
theorem embedTwoQubit_qmcEdgeTerm_compress_shared_reverse
    {V : Type*} [DecidableEq V] [Fintype V]
    (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    embedTwoQubit u w qmcEdgeTerm * embedTwoQubit u v qmcEdgeTerm *
        embedTwoQubit u w qmcEdgeTerm =
      (1 / 4 : ℂ) • embedTwoQubit u w qmcEdgeTerm :=
  embedTwoQubit_qmcEdgeTerm_compress_shared u w v huw hvw.symm huv


private theorem mulVec_star_dot_self {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    star (A *ᵥ ψ) ⬝ᵥ (A *ᵥ ψ) = star ψ ⬝ᵥ ((Aᴴ * A) *ᵥ ψ) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec]

/-- The compression identity acts on actual state vectors. The Hermitian
quadratic form here is the squared Euclidean norm, with no function-space
supremum norm or matrix Frobenius norm involved. No normalization of `ψ` is needed. -/
theorem incidentSingletProjectors_mulVec_inner
    {V : Type*} [DecidableEq V] [Fintype V]
    (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (ψ : (V → Fin 2) → ℂ) :
    let P := embedTwoQubit u v qmcEdgeTerm
    let Q := embedTwoQubit u w qmcEdgeTerm
    star (P *ᵥ (Q *ᵥ ψ)) ⬝ᵥ (P *ᵥ (Q *ᵥ ψ)) =
      (1 / 4 : ℂ) * (star (Q *ᵥ ψ) ⬝ᵥ (Q *ᵥ ψ)) := by
  intro P Q
  have hP : Pᴴ = P := (embedTwoQubit_qmcEdgeTerm_isHermitian u v huv).eq
  have hQ : Qᴴ = Q := (embedTwoQubit_qmcEdgeTerm_isHermitian u w huw).eq
  have hP2 : P * P = P := embedTwoQubit_qmcEdgeTerm_idem u v huv
  have hQ2 : Q * Q = Q := embedTwoQubit_qmcEdgeTerm_idem u w huw
  have hcomp : Q * P * Q = (1 / 4 : ℂ) • Q :=
    embedTwoQubit_qmcEdgeTerm_compress_shared_reverse u v w huv hvw huw
  have hgram : (P * Q)ᴴ * (P * Q) = (1 / 4 : ℂ) • Q := by
    calc
      _ = Q * P * (P * Q) := by rw [Matrix.conjTranspose_mul, hP, hQ]
      _ = Q * (P * P) * Q := by simp only [Matrix.mul_assoc]
      _ = (1 / 4 : ℂ) • Q := by rw [hP2]; exact hcomp
  have hquadQ : star (Q *ᵥ ψ) ⬝ᵥ (Q *ᵥ ψ) = star ψ ⬝ᵥ (Q *ᵥ ψ) := by
    rw [mulVec_star_dot_self, hQ, hQ2]
  calc
    _ = star ψ ⬝ᵥ (((P * Q)ᴴ * (P * Q)) *ᵥ ψ) := by
      rw [Matrix.mulVec_mulVec, mulVec_star_dot_self]
    _ = (1 / 4 : ℂ) * (star ψ ⬝ᵥ (Q *ᵥ ψ)) := by
      rw [hgram, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    _ = (1 / 4 : ℂ) * (star (Q *ᵥ ψ) ⬝ᵥ (Q *ᵥ ψ)) := by rw [hquadQ]

/-- Exact squared Euclidean-norm contraction on the image of an incident singlet
projector, expressed as a finite sum of complex coordinate squared norms. -/
theorem incidentSingletProjectors_mulVec_normSq
    {V : Type*} [DecidableEq V] [Fintype V]
    (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (ψ : (V → Fin 2) → ℂ) :
    let P := embedTwoQubit u v qmcEdgeTerm
    let Q := embedTwoQubit u w qmcEdgeTerm
    (∑ x : V → Fin 2, Complex.normSq ((P *ᵥ (Q *ᵥ ψ)) x)) =
      (1 / 4 : ℝ) * ∑ x : V → Fin 2, Complex.normSq ((Q *ᵥ ψ) x) := by
  intro P Q
  have hC := incidentSingletProjectors_mulVec_inner u v w huv hvw huw ψ
  have hsum (ξ : (V → Fin 2) → ℂ) :
      (star ξ ⬝ᵥ ξ).re = ∑ x : V → Fin 2, Complex.normSq (ξ x) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.re_sum, Complex.ofReal_re]
  have hr : (1 / 4 : ℂ).re = (1 / 4 : ℝ) := by norm_num
  have hi : (1 / 4 : ℂ).im = 0 := by norm_num
  simpa only [Complex.mul_re, hr, hi, zero_mul, sub_zero, hsum] using
    congrArg Complex.re hC

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.IncidentProjectorCompression
