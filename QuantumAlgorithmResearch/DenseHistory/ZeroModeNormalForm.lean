import QuantumAlgorithmResearch.DenseHistory.DensityEvolution
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.Block
/-! The physical row-vectorized density lift and an augmented normal form that
retains the kernel. The spectral inverse is algebraic data, not a free oracle. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped BigOperators

namespace QuantumAlgorithmResearch.DenseHistory
open Matrix

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

def densityRowVec (X : Matrix I I ℂ) : I × I → ℂ := fun p => X p.1 p.2

noncomputable def densityLiftMatrix (H : Matrix I I ℂ) : Matrix (I × I) (I × I) ℂ :=
  (-Complex.I) • Matrix.kronecker H (1 : Matrix I I ℂ) +
    Complex.I • Matrix.kronecker (1 : Matrix I I ℂ) (H.map star)

/-- The conjugate tensor factor has the positive sign, for every physical
Hermitian Hamiltonian and every matrix, including mixed density matrices. -/
theorem density_lift_mulVec (H X : Matrix I I ℂ) (hH : H.IsHermitian) :
    densityLiftMatrix H *ᵥ densityRowVec X = densityRowVec (densityGenerator H X) := by
  have hs (a b : I) : star (H a b) = H b a := by
    have h := congrArg (fun M : Matrix I I ℂ => M b a) hH.eq
    exact h
  funext p
  rcases p with ⟨i,j⟩
  simp [densityLiftMatrix,densityRowVec,densityGenerator,Matrix.mulVec,dotProduct,
    Fintype.sum_prod_type,Matrix.kroneckerMap_apply,Matrix.one_apply,starRingEnd_apply,
    hs,Matrix.mul_apply,Finset.mul_sum,mul_sub,add_mul,ite_mul,mul_ite,Finset.sum_add_distrib]
  congr 1
  · simp only [mul_assoc]
  · apply Finset.sum_congr rfl
    intro a _
    ring

theorem density_lift_identity (H : Matrix I I ℂ) (hH : H.IsHermitian) :
    densityLiftMatrix H *ᵥ densityRowVec (1 : Matrix I I ℂ) = 0 := by
  rw [density_lift_mulVec H 1 hH,density_generator_identity]
  rfl

noncomputable def zeroAwareAugment (Q : Matrix I I ℂ) (P : Matrix K I ℂ) :
    Matrix (K ⊕ I) (K ⊕ I) ℂ := Matrix.fromBlocks 0 P 0 Q

noncomputable def zeroAwareShear (B : Matrix K I ℂ) : Matrix (K ⊕ I) (K ⊕ I) ℂ :=
  Matrix.fromBlocks 1 (-B) 0 1

noncomputable def zeroAwareShearInv (B : Matrix K I ℂ) : Matrix (K ⊕ I) (K ⊕ I) ℂ :=
  Matrix.fromBlocks 1 B 0 1

/-- The change of coordinates remains invertible even when Q is singular. -/
theorem zero_aware_shear_inverse (B : Matrix K I ℂ) :
    zeroAwareShear B * zeroAwareShearInv B = 1 ∧
      zeroAwareShearInv B * zeroAwareShear B = 1 := by
  constructor <;> simp [zeroAwareShear,zeroAwareShearInv,Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_one]

/-- A complement inverse R removes only the oscillatory coupling. The actual
stationary output PΠ is retained rather than assumed to vanish. -/
theorem zero_aware_normal_form (Q R E0 : Matrix I I ℂ) (P : Matrix K I ℂ)
    (hRQ : R*Q = 1-E0) :
    zeroAwareShear (P*R) * zeroAwareAugment Q P * zeroAwareShearInv (P*R) =
      zeroAwareAugment Q (P*E0) := by
  have hp : P + -(P*R*Q) = P*E0 := by
    rw [Matrix.mul_assoc,hRQ,Matrix.mul_sub,Matrix.mul_one]
    abel
  simp [zeroAwareShear,zeroAwareShearInv,zeroAwareAugment,Matrix.fromBlocks_multiply,hp]

noncomputable def zeroAwareStationary (P : Matrix K I ℂ) (E0 : Matrix I I ℂ) :
    Matrix (K ⊕ I) (K ⊕ I) ℂ := Matrix.fromBlocks 0 (P*E0) 0 0

noncomputable def zeroAwareOscillatory (Q : Matrix I I ℂ) :
    Matrix (K ⊕ I) (K ⊕ I) ℂ := Matrix.fromBlocks 0 0 0 Q

omit [DecidableEq I] [Fintype K] [DecidableEq K] in
theorem zero_aware_normal_split (Q E0 : Matrix I I ℂ) (P : Matrix K I ℂ) :
    zeroAwareAugment Q (P*E0) = zeroAwareStationary P E0 + zeroAwareOscillatory (K := K) Q := by
  simp [zeroAwareAugment,zeroAwareStationary,zeroAwareOscillatory,Matrix.fromBlocks_add]

theorem zero_aware_stationary_square (P : Matrix K I ℂ) (E0 : Matrix I I ℂ) :
    zeroAwareStationary P E0 * zeroAwareStationary P E0 = 0 := by
  simp [zeroAwareStationary,Matrix.fromBlocks_multiply]

theorem zero_aware_parts_products (Q E0 : Matrix I I ℂ) (P : Matrix K I ℂ)
    (hE0Q : E0*Q = 0) :
    zeroAwareStationary P E0 * zeroAwareOscillatory (K := K) Q = 0 ∧
      zeroAwareOscillatory (K := K) Q * zeroAwareStationary P E0 = 0 := by
  constructor <;> simp [zeroAwareStationary,zeroAwareOscillatory,Matrix.fromBlocks_multiply,
    Matrix.mul_assoc,hE0Q]

/-- Exact spectral data, including zero frequencies; it is not an access promise. -/
noncomputable def spectralSkewGenerator (ω : I → ℝ) : Matrix I I ℂ :=
  Matrix.diagonal (fun i => -Complex.I*(ω i:ℂ))
noncomputable def spectralZeroProjector (ω : I → ℝ) : Matrix I I ℂ :=
  Matrix.diagonal (fun i => if ω i=0 then 1 else 0)
noncomputable def spectralComplementInverse (ω : I → ℝ) : Matrix I I ℂ :=
  Matrix.diagonal (fun i => if ω i=0 then 0 else (-Complex.I*(ω i:ℂ))⁻¹)

omit [Fintype I] in
/-- A literal Hamiltonian consumer: the density frequencies are energy
differences, including zero and all degenerate pairs. No spectral oracle is supplied. -/
theorem density_lift_diagonal (energy : I → ℝ) :
    densityLiftMatrix (Matrix.diagonal (fun i => (energy i:ℂ))) =
      spectralSkewGenerator (fun p : I × I => energy p.1-energy p.2) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases hik : i=k <;> by_cases hjl : j=l
  · subst k
    subst l
    simp [densityLiftMatrix,spectralSkewGenerator,Matrix.kroneckerMap_apply]
    ring
  · simp [densityLiftMatrix,spectralSkewGenerator,Matrix.kroneckerMap_apply,hik,hjl]
  · simp [densityLiftMatrix,spectralSkewGenerator,Matrix.kroneckerMap_apply,hik,hjl]
  · simp [densityLiftMatrix,spectralSkewGenerator,Matrix.kroneckerMap_apply,hik,hjl]

theorem spectral_complement_inverse (ω : I → ℝ) :
    spectralComplementInverse ω * spectralSkewGenerator ω = 1-spectralZeroProjector ω := by
  unfold spectralComplementInverse spectralSkewGenerator spectralZeroProjector
  rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one,Matrix.diagonal_sub]
  congr 1
  funext i
  by_cases h : ω i=0
  · simp [h]
  · have hn : -Complex.I*(ω i:ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr h)
    simp only [if_neg h,inv_mul_cancel₀ hn,sub_zero]

theorem spectral_zero_generator (ω : I → ℝ) :
    spectralZeroProjector ω * spectralSkewGenerator ω = 0 := by
  simp only [spectralZeroProjector,spectralSkewGenerator,Matrix.diagonal_mul_diagonal]
  have hf : (fun i => (if ω i=0 then (1:ℂ) else 0)*(-Complex.I*(ω i:ℂ))) = fun _ => 0 := by
    funext i
    by_cases h : ω i=0 <;> simp [h]
  rw [hf,Matrix.diagonal_zero]

/-- Literal full-spectrum consumer. No invertibility of Q, nonzero-frequency
gap, vanishing stationary readout, or diagonalization of the augmentation is assumed. -/
theorem spectral_zero_aware_normal_form (ω : I → ℝ) (P : Matrix K I ℂ) :
    zeroAwareShear (P*spectralComplementInverse ω) * zeroAwareAugment (spectralSkewGenerator ω) P *
      zeroAwareShearInv (P*spectralComplementInverse ω) =
        zeroAwareAugment (spectralSkewGenerator ω) (P*spectralZeroProjector ω) :=
  zero_aware_normal_form _ _ _ P (spectral_complement_inverse ω)

/-- The repair applies to the actual lifted Hamiltonian without declaring its
zero frequencies invertible or assuming that the physical readout kills them. -/
theorem diagonal_density_zero_aware_normal_form (energy : I → ℝ) (P : Matrix K (I × I) ℂ) :
    let ω := fun p : I × I => energy p.1-energy p.2
    let Q := densityLiftMatrix (Matrix.diagonal (fun i => (energy i:ℂ)))
    zeroAwareShear (P*spectralComplementInverse ω) * zeroAwareAugment Q P *
      zeroAwareShearInv (P*spectralComplementInverse ω) = zeroAwareAugment Q (P*spectralZeroProjector ω) := by
  dsimp only
  rw [density_lift_diagonal]
  exact spectral_zero_aware_normal_form _ P

end QuantumAlgorithmResearch.DenseHistory
