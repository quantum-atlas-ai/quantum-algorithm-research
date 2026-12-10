module

public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.ConnectedIsingComplexifiedAction

@[expose] public section
/-! Return from a complex spectral L2 norm estimate to the actual real matrix.
This completes norm equality for the same real single-particle operator. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem coefficient_ofReal_norm {n : ℕ} (v : MajoranaIndex n → ℝ) :
    ‖(EuclideanSpace.equiv (MajoranaIndex n) ℂ).symm (fun p => (v p : ℂ))‖ =
      ‖(EuclideanSpace.equiv (MajoranaIndex n) ℝ).symm v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro p _
  exact congrArg (fun r : ℝ => r^2) (Complex.norm_real (v p))

theorem complexified_mulVec_ofReal {n : ℕ} (K : SingleParticle n)
    (v : MajoranaIndex n → ℝ) :
    (K.map Complex.ofReal).mulVec (fun p => (v p : ℂ)) =
      fun p => (K.mulVec v p : ℂ) := by
  funext p
  simp [Matrix.mulVec, dotProduct, Matrix.map, Complex.ofReal_sum, Complex.ofReal_mul]

theorem real_norm_le_complexified_norm {n : ℕ} (K : SingleParticle n) :
    ‖K‖ ≤ ‖K.map Complex.ofReal‖ := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖(EuclideanSpace.equiv (MajoranaIndex n) ℝ).symm (K.mulVec (fun p => v p))‖ ≤
    ‖K.map Complex.ofReal‖ * ‖v‖
  have h := Matrix.l2_opNorm_mulVec (K.map Complex.ofReal)
    ((EuclideanSpace.equiv (MajoranaIndex n) ℂ).symm (fun p => (v p : ℂ)))
  change ‖(EuclideanSpace.equiv (MajoranaIndex n) ℂ).symm
    ((K.map Complex.ofReal).mulVec (fun p => (v p : ℂ)))‖ ≤
      ‖K.map Complex.ofReal‖ *
        ‖(EuclideanSpace.equiv (MajoranaIndex n) ℂ).symm (fun p => (v p : ℂ))‖ at h
  rw [complexified_mulVec_ofReal, coefficient_ofReal_norm, coefficient_ofReal_norm] at h
  exact h

theorem complexified_norm_eq {n : ℕ} (K : SingleParticle n) :
    ‖K.map Complex.ofReal‖ = ‖K‖ := by
  apply le_antisymm _ (real_norm_le_complexified_norm K)
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  exact complexified_mulVec_norm_le K (fun p => v p)

#print axioms coefficient_ofReal_norm
#print axioms complexified_mulVec_ofReal
#print axioms real_norm_le_complexified_norm
#print axioms complexified_norm_eq
end TrotterConnectedIsingResearch
