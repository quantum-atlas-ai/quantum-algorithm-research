import QuantumAlgorithmResearch.DenseHistory.ZeroModeNormalForm
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
/-! Exact propagation of the corrected augmentation, with its stationary term.
All inverses below are complement inverses; the full generator may be singular. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped BigOperators Matrix.Norms.Operator

namespace QuantumAlgorithmResearch.DenseHistory
open Matrix NormedSpace

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

private theorem exp_entry {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℂ) (i j : J) :
    exp M i j = ∑' k : ℕ, ((k.factorial:ℂ)⁻¹ • M^k) i j := by
  have hs := expSeries_summable' (𝕂 := ℂ) M
  rw [exp_eq_tsum ℂ]
  change (∑' k : ℕ, (k.factorial:ℂ)⁻¹ • M^k) i j = _
  exact (congrArg (fun row : J → ℂ => row j) (Pi.tsum_apply (x := i) hs)).trans
    (Pi.tsum_apply (x := j) (Pi.summable.mp hs i))

private theorem block_diagonal_exp (B : Matrix K K ℂ) (Q : Matrix I I ℂ) :
    exp (Matrix.fromBlocks B 0 0 Q) = Matrix.fromBlocks (exp B) 0 0 (exp Q) := by
  ext (i|i) (j|j)
  · simp only [Matrix.fromBlocks_apply₁₁,exp_entry,Matrix.fromBlocks_diagonal_pow,Matrix.smul_apply]
  · simp only [Matrix.fromBlocks_apply₁₂,exp_entry,Matrix.fromBlocks_diagonal_pow,Matrix.smul_apply,
      Matrix.zero_apply,smul_zero,tsum_zero]
  · simp only [Matrix.fromBlocks_apply₂₁,exp_entry,Matrix.fromBlocks_diagonal_pow,Matrix.smul_apply,
      Matrix.zero_apply,smul_zero,tsum_zero]
  · simp only [Matrix.fromBlocks_apply₂₂,exp_entry,Matrix.fromBlocks_diagonal_pow,Matrix.smul_apply]

private theorem square_zero_exp {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℂ) (hM : M*M = 0) : exp M = 1+M := by
  have hz (k : ℕ) (hk : 2 ≤ k) : M^k = 0 := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add,pow_two,hM,zero_mul]
  rw [exp_eq_tsum ℂ]
  change (∑' k : ℕ, (k.factorial:ℂ)⁻¹ • M^k) = _
  rw [tsum_eq_sum (s := Finset.range 2) (by
    intro k hk
    have hnot : ¬ k < 2 := by simpa only [Finset.mem_range] using hk
    have hk' : 2 ≤ k := Nat.le_of_not_gt hnot
    rw [hz k hk', smul_zero])]
  norm_num [Finset.sum_range_succ]

private theorem stationary_exp_right (Q E0 : Matrix I I ℂ) (hE0Q : E0*Q=0) (t : ℝ) :
    E0*exp (t • Q) = E0 := by
  have hc : SemiconjBy E0 (t • Q) (0 : Matrix I I ℂ) := by
    simp only [SemiconjBy,Matrix.mul_smul,hE0Q,smul_zero,Matrix.zero_mul]
  have h := hc.exp_right
  rw [SemiconjBy] at h
  rw [exp_zero, Matrix.one_mul] at h
  exact h

/-- The normal form propagates the stationary readout linearly, without a
full inverse, a nonzero gap, or a premise that the output kills the kernel. -/
theorem zero_aware_normal_exponential (Q E0 : Matrix I I ℂ) (P : Matrix K I ℂ)
    (hE0Q : E0*Q=0) (t : ℝ) :
    exp (t • zeroAwareAugment Q (P*E0)) =
      Matrix.fromBlocks 1 (t • (P*E0)) 0 (exp (t • Q)) := by
  let N := zeroAwareStationary P E0
  let D := zeroAwareOscillatory (K := K) Q
  have hp := zero_aware_parts_products Q E0 P hE0Q
  have hc : Commute (t • N) (t • D) := by
    change (t • N)*(t • D) = (t • D)*(t • N)
    rw [smul_mul_smul,smul_mul_smul,hp.1,hp.2]
  have hn : (t • N)*(t • N) = 0 := by
    rw [smul_mul_smul,zero_aware_stationary_square,smul_zero]
  have hb : (1 : Matrix (K ⊕ I) (K ⊕ I) ℂ)+t • N = Matrix.fromBlocks 1 (t • (P*E0)) 0 1 := by
    ext (i|i) (j|j) <;> simp [N,zeroAwareStationary,Matrix.fromBlocks,Matrix.one_apply]
  have hd : t • D = Matrix.fromBlocks (0 : Matrix K K ℂ) 0 0 (t • Q) := by
    simp [D,zeroAwareOscillatory,Matrix.fromBlocks_smul]
  rw [zero_aware_normal_split,smul_add,Matrix.exp_add_of_commute _ _ hc,square_zero_exp _ hn,hb,hd,
    block_diagonal_exp,exp_zero]
  simp only [Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.one_mul,
    Matrix.mul_one,add_zero,zero_add,Matrix.smul_mul,Matrix.mul_assoc,stationary_exp_right Q E0 hE0Q t]

/-- Replacement for the inverse-only augmented exponential formula. The same
stationary term is retained for every real time, including negative times. -/
theorem zero_aware_exponential (Q R E0 : Matrix I I ℂ) (P : Matrix K I ℂ)
    (hRQ : R*Q=1-E0) (hE0Q : E0*Q=0) (t : ℝ) :
    exp (t • zeroAwareAugment Q P) =
      Matrix.fromBlocks 1 (t • (P*E0)+(P*R)*(exp (t • Q)-1)) 0 (exp (t • Q)) := by
  let S := zeroAwareShear (P*R)
  let V := zeroAwareShearInv (P*R)
  have hi := zero_aware_shear_inverse (P*R)
  let U : (Matrix (K ⊕ I) (K ⊕ I) ℂ)ˣ := ⟨S,V,hi.1,hi.2⟩
  have ha : zeroAwareAugment Q P = V*zeroAwareAugment Q (P*E0)*S := by
    rw [← zero_aware_normal_form Q R E0 P hRQ]
    simp only [← Matrix.mul_assoc]
    change _ = (V*S)*zeroAwareAugment Q P*V*S
    rw [hi.2,Matrix.one_mul,Matrix.mul_assoc,hi.2,Matrix.mul_one]
  have hat : t • zeroAwareAugment Q P = V*(t • zeroAwareAugment Q (P*E0))*S := by
    rw [ha,← Matrix.smul_mul,← Matrix.mul_smul]
  rw [hat]
  have he := Matrix.exp_units_conj' U (t • zeroAwareAugment Q (P*E0))
  change exp (V*(t • zeroAwareAugment Q (P*E0))*S) = V*exp (t • zeroAwareAugment Q (P*E0))*S at he
  rw [he,zero_aware_normal_exponential Q E0 P hE0Q t]
  simp only [V,S,zeroAwareShearInv,zeroAwareShear,Matrix.fromBlocks_multiply,Matrix.mul_zero,
    Matrix.zero_mul,Matrix.one_mul,Matrix.mul_one,add_zero,zero_add]
  congr 1
  rw [Matrix.mul_sub,Matrix.mul_one]
  abel

theorem spectral_zero_aware_exponential (ω : I → ℝ) (P : Matrix K I ℂ) (t : ℝ) :
    exp (t • zeroAwareAugment (spectralSkewGenerator ω) P) =
      Matrix.fromBlocks 1
        (t • (P*spectralZeroProjector ω)+(P*spectralComplementInverse ω)*(exp (t • spectralSkewGenerator ω)-1))
        0 (exp (t • spectralSkewGenerator ω)) :=
  zero_aware_exponential _ _ _ P (spectral_complement_inverse ω) (spectral_zero_generator ω) t

theorem diagonal_density_zero_aware_exponential (energy : I → ℝ) (P : Matrix K (I × I) ℂ) (t : ℝ) :
    let ω := fun p : I × I => energy p.1-energy p.2
    let Q := densityLiftMatrix (Matrix.diagonal (fun i => (energy i:ℂ)))
    exp (t • zeroAwareAugment Q P) =
      Matrix.fromBlocks 1
        (t • (P*spectralZeroProjector ω)+(P*spectralComplementInverse ω)*(exp (t • Q)-1)) 0 (exp (t • Q)) := by
  dsimp only
  rw [density_lift_diagonal]
  exact spectral_zero_aware_exponential _ P t

end QuantumAlgorithmResearch.DenseHistory
