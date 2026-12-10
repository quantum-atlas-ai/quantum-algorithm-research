import QuantumAlgorithmResearch.DenseHistory.ZeroModeExponential
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Star.StarProjection
set_option backward.isDefEq.respectTransparency false
/-!
# Canonical complement data for every physical Hermitian Hamiltonian

We diagonalize the actual Hermitian matrix iQ, on the original product index,
rather than asking the caller for spectral data or a complement-inverse law.
The resulting definitions are noncomputable mathematical representations.
They do not implement or price spectral access, density-vector preparation,
projection, inversion, or a quantum readout procedure.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

namespace QuantumAlgorithmResearch.DenseHistory
open Matrix

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- The actual density generator multiplied by i, with no supplied spectral basis. -/
def densityFrequencyMatrix (H : Matrix I I ℂ) : Matrix (I × I) (I × I) ℂ :=
  Complex.I • densityLiftMatrix H

omit [Fintype I] in
theorem densityFrequencyMatrix_eq (H : Matrix I I ℂ) :
    densityFrequencyMatrix H =
      Matrix.kronecker H (1 : Matrix I I ℂ) -
        Matrix.kronecker (1 : Matrix I I ℂ) (H.map star) := by
  unfold densityFrequencyMatrix densityLiftMatrix
  simp only [smul_add,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,
    one_smul,neg_one_smul,sub_eq_add_neg]

omit [Fintype I] in
theorem densityFrequencyMatrix_hermitian (H : Matrix I I ℂ) (hH : H.IsHermitian) :
    (densityFrequencyMatrix H).IsHermitian := by
  rw [densityFrequencyMatrix_eq]
  apply Matrix.IsHermitian.sub
  · change (Matrix.kronecker H (1 : Matrix I I ℂ))ᴴ = _
    simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker, hH.eq,
      Matrix.conjTranspose_one]
  · have hstar : (H.map star).IsHermitian := hH.map star (fun _ => rfl)
    change (Matrix.kronecker (1 : Matrix I I ℂ) (H.map star))ᴴ = _
    simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, hstar.eq]

omit [Fintype I] in
theorem density_lift_skewHermitian (H : Matrix I I ℂ) (hH : H.IsHermitian) :
    (densityLiftMatrix H)ᴴ = -densityLiftMatrix H := by
  have hb := (densityFrequencyMatrix_hermitian H hH).eq
  change (Complex.I • densityLiftMatrix H)ᴴ = Complex.I • densityLiftMatrix H at hb
  rw [Matrix.conjTranspose_smul] at hb
  have he := congrArg (fun M : Matrix (I × I) (I × I) ℂ => Complex.I • M) hb
  simpa only [Complex.star_def,Complex.conj_I,smul_smul,mul_neg,
    Complex.I_mul_I,neg_neg,one_smul,neg_one_smul] using he

/-- The spectral theorem supplies these values from H. The index is I × I,
not a user-provided energy-difference table or an additional oracle input. -/
def densityCanonicalFrequencies (H : Matrix I I ℂ) (hH : H.IsHermitian) : I × I → ℝ :=
  (densityFrequencyMatrix_hermitian H hH).eigenvalues

def densityCanonicalConjugation (H : Matrix I I ℂ) (hH : H.IsHermitian) :
    Matrix (I × I) (I × I) ℂ ≃⋆ₐ[ℂ] Matrix (I × I) (I × I) ℂ :=
  Unitary.conjStarAlgAut ℂ (Matrix (I × I) (I × I) ℂ)
    (densityFrequencyMatrix_hermitian H hH).eigenvectorUnitary

/-- Canonical spectral transport for the actual physical lift. -/
theorem density_lift_canonical_spectral (H : Matrix I I ℂ) (hH : H.IsHermitian) :
    densityLiftMatrix H =
      densityCanonicalConjugation H hH (spectralSkewGenerator (densityCanonicalFrequencies H hH)) := by
  have hs : densityFrequencyMatrix H = densityCanonicalConjugation H hH
      (Matrix.diagonal (fun j => (densityCanonicalFrequencies H hH j : ℂ))) := by
    exact (densityFrequencyMatrix_hermitian H hH).spectral_theorem
  calc
    densityLiftMatrix H = (-Complex.I) • densityFrequencyMatrix H := by
      simp only [densityFrequencyMatrix,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
    _ = (-Complex.I) • densityCanonicalConjugation H hH
        (Matrix.diagonal (fun j => (densityCanonicalFrequencies H hH j : ℂ))) := by rw [hs]
    _ = densityCanonicalConjugation H hH
        ((-Complex.I) • Matrix.diagonal (fun j => (densityCanonicalFrequencies H hH j : ℂ))) := by
      rw [map_smul]
    _ = densityCanonicalConjugation H hH (spectralSkewGenerator (densityCanonicalFrequencies H hH)) := by
      congr 1
      exact (Matrix.diagonal_smul (-Complex.I)
        (fun j => (densityCanonicalFrequencies H hH j : ℂ))).symm

def densityComplementInverse (H : Matrix I I ℂ) (hH : H.IsHermitian) : Matrix (I × I) (I × I) ℂ :=
  densityCanonicalConjugation H hH (spectralComplementInverse (densityCanonicalFrequencies H hH))

def densityKernelProjection (H : Matrix I I ℂ) (hH : H.IsHermitian) : Matrix (I × I) (I × I) ℂ :=
  densityCanonicalConjugation H hH (spectralZeroProjector (densityCanonicalFrequencies H hH))

/-- Both identities are consequences of the actual Hamiltonian, not hypotheses
required from a caller of the augmented exponential consumer. -/
theorem density_complement_inverse (H : Matrix I I ℂ) (hH : H.IsHermitian) :
    densityComplementInverse H hH * densityLiftMatrix H = 1-densityKernelProjection H hH := by
  unfold densityComplementInverse densityKernelProjection
  rw [density_lift_canonical_spectral H hH,← map_mul,spectral_complement_inverse,map_sub,map_one]

theorem density_kernel_generator (H : Matrix I I ℂ) (hH : H.IsHermitian) :
    densityKernelProjection H hH * densityLiftMatrix H = 0 := by
  unfold densityKernelProjection
  rw [density_lift_canonical_spectral H hH,← map_mul,spectral_zero_generator,map_zero]

private theorem spectral_generator_zero_right {J : Type*} [Fintype J] [DecidableEq J]
    (ω : J → ℝ) : spectralSkewGenerator ω * spectralZeroProjector ω = 0 := by
  unfold spectralSkewGenerator spectralZeroProjector
  rw [Matrix.diagonal_mul_diagonal]
  have he : (fun i => (-Complex.I*(ω i:ℂ))*(if ω i=0 then (1:ℂ) else 0)) = fun _ => 0 := by
    funext i
    by_cases h : ω i=0 <;> simp [h]
  rw [he,Matrix.diagonal_zero]

theorem density_generator_kernel (H : Matrix I I ℂ) (hH : H.IsHermitian) :
    densityLiftMatrix H * densityKernelProjection H hH = 0 := by
  unfold densityKernelProjection
  rw [density_lift_canonical_spectral H hH,← map_mul,spectral_generator_zero_right,map_zero]

private theorem spectral_zero_star_projection {J : Type*} [Fintype J] [DecidableEq J]
    (ω : J → ℝ) : IsStarProjection (spectralZeroProjector ω) := by
  rw [isStarProjection_iff',Matrix.star_eq_conjTranspose]
  constructor
  · unfold spectralZeroProjector
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : ω i=0 <;> simp [h]
  · unfold spectralZeroProjector
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    by_cases h : ω i=0 <;> simp [h]

/-- Hermitian idempotence is transported by the canonical star-algebra map. -/
theorem density_kernel_isStarProjection (H : Matrix I I ℂ) (hH : H.IsHermitian) :
    IsStarProjection (densityKernelProjection H hH) :=
  (spectral_zero_star_projection (densityCanonicalFrequencies H hH)).map
    (densityCanonicalConjugation H hH)

/-- Its fixed vectors are exactly the kernel of the physical density generator.
Together with IsStarProjection this identifies the actual orthogonal kernel,
not a projection inferred solely from its name. -/
theorem density_kernel_fixed_iff (H : Matrix I I ℂ) (hH : H.IsHermitian) (x : I × I → ℂ) :
    densityKernelProjection H hH *ᵥ x = x ↔ densityLiftMatrix H *ᵥ x = 0 := by
  constructor
  · intro hx
    calc
      densityLiftMatrix H *ᵥ x =
          densityLiftMatrix H *ᵥ (densityKernelProjection H hH *ᵥ x) :=
        congrArg (fun v => densityLiftMatrix H *ᵥ v) hx.symm
      _ = (densityLiftMatrix H * densityKernelProjection H hH) *ᵥ x :=
        Matrix.mulVec_mulVec _ _ _
      _ = 0 := by rw [density_generator_kernel H hH,Matrix.zero_mulVec]
  · intro hx
    have he : (1-densityKernelProjection H hH) *ᵥ x = 0 := by
      rw [← density_complement_inverse H hH,← Matrix.mulVec_mulVec,hx,Matrix.mulVec_zero]
    have hz : x-densityKernelProjection H hH *ᵥ x = 0 := by
      simpa only [Matrix.sub_mulVec,Matrix.one_mulVec] using he
    exact (sub_eq_zero.mp hz).symm

/-- The unavoidable identity direction survives the canonical projection. -/
theorem density_kernel_identity (H : Matrix I I ℂ) (hH : H.IsHermitian) :
    densityKernelProjection H hH *ᵥ densityRowVec (1 : Matrix I I ℂ) =
      densityRowVec (1 : Matrix I I ℂ) :=
  (density_kernel_fixed_iff H hH _).mpr (density_lift_identity H hH)

theorem density_canonical_zero_aware_normal_form (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (P : Matrix K (I × I) ℂ) :
    zeroAwareShear (P*densityComplementInverse H hH) * zeroAwareAugment (densityLiftMatrix H) P *
      zeroAwareShearInv (P*densityComplementInverse H hH) =
        zeroAwareAugment (densityLiftMatrix H) (P*densityKernelProjection H hH) :=
  zero_aware_normal_form _ _ _ P (density_complement_inverse H hH)

/-- The original physical augmentation, for arbitrary Hermitian H, including
all zero modes and every real time. There is no inverse or spectral premise. -/
theorem density_canonical_zero_aware_exponential (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (P : Matrix K (I × I) ℂ) (t : ℝ) :
    NormedSpace.exp (t • zeroAwareAugment (densityLiftMatrix H) P) =
      Matrix.fromBlocks 1
        (t • (P*densityKernelProjection H hH)+
          (P*densityComplementInverse H hH)*(NormedSpace.exp (t • densityLiftMatrix H)-1))
        0 (NormedSpace.exp (t • densityLiftMatrix H)) :=
  zero_aware_exponential _ _ _ P
    (density_complement_inverse H hH) (density_kernel_generator H hH) t

end QuantumAlgorithmResearch.DenseHistory
