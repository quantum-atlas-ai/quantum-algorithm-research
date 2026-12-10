module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticWeightedPhysical
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

open Qatlib.Foundations.PureStateMath.BornBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Exact uniform mixed norms for arbitrary complex coefficients -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

theorem quadratic_weighted_norm (lam mu : ℂ) :
    ‖lam • (quadraticWeightedTuple lam mu false * quadraticWeightedTuple lam mu true) +
      mu • (quadraticWeightedTuple lam mu true * quadraticWeightedTuple lam mu false)‖ =
      quadraticMixedBound lam mu := by
  apply le_antisymm (quadratic_mixed_bound _ (quadratic_weighted_contraction lam mu) lam mu)
  have he : ‖toEuclidean_fromVec (![1,0,0] : Fin 3 → ℂ)‖ = 1 := by
    have hs := norm_toEuclidean_fromVec_sq (![1,0,0] : Fin 3 → ℂ)
    norm_num [Fin.sum_univ_succ] at hs
    rcases hs with hs | hs
    · exact hs
    · nlinarith [norm_nonneg (toEuclidean_fromVec (![1,0,0] : Fin 3 → ℂ))]
  have hv : ‖toEuclidean_fromVec
      ((lam • (quadraticWeightedTuple lam mu false * quadraticWeightedTuple lam mu true) +
        mu • (quadraticWeightedTuple lam mu true * quadraticWeightedTuple lam mu false)) *ᵥ
        ![1,0,0])‖ = quadraticMixedBound lam mu := by
    rw [quadratic_weighted_eigenvector]
    change ‖((quadraticMixedBound lam mu : ℝ) : ℂ) •
      toEuclidean_fromVec (![1,0,0] : Fin 3 → ℂ)‖ = _
    rw [norm_smul, he, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (quadratic_mixed_bound_nonneg lam mu)]
  have h := l2_norm_mulVec_fromVec_le
    (lam • (quadraticWeightedTuple lam mu false * quadraticWeightedTuple lam mu true) +
      mu • (quadraticWeightedTuple lam mu true * quadraticWeightedTuple lam mu false)) (![1,0,0])
  simpa only [hv, he, mul_one] using h

/-- G139: exact weighted sharpness with an actual original raw completion. -/
theorem quadratic_weighted_physical : ∀ lam mu : ℂ,
    ‖packingJointBlock quadraticF (quadraticWeightedTuple lam mu)‖ ≤ 1 ∧
    (∃ U : Matrix (QuadraticAux × Fin 3) (QuadraticAux × Fin 3) ℂ,
      U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 3) ℂ ∧
      (quadraticFrame.kronecker (1 : Matrix (Fin 3) (Fin 3) ℂ))ᴴ * U *
        quadraticFrame.kronecker (1 : Matrix (Fin 3) (Fin 3) ℂ) =
          packingJointBlock quadraticF (quadraticWeightedTuple lam mu)) ∧
    ‖lam • (quadraticWeightedTuple lam mu false * quadraticWeightedTuple lam mu true) +
      mu • (quadraticWeightedTuple lam mu true * quadraticWeightedTuple lam mu false)‖ =
      quadraticMixedBound lam mu := by
  intro lam mu
  exact ⟨quadratic_weighted_contraction lam mu,
    quadratic_raw_of_contraction _ (quadratic_weighted_contraction lam mu),
    quadratic_weighted_norm lam mu⟩

/-- G140: exactly those real numbers above F are uniform bounds. -/
theorem quadratic_weighted_uniform_iff (lam mu : ℂ) (B : ℝ) :
    (∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ),
      ‖packingJointBlock quadraticF A‖ ≤ 1 →
      ‖lam • (A false * A true) + mu • (A true * A false)‖ ≤ B) ↔
    quadraticMixedBound lam mu ≤ B := by
  constructor
  · intro h
    have hw := h (Fin 3) (quadraticWeightedTuple lam mu) (quadratic_weighted_contraction lam mu)
    simpa only [quadratic_weighted_norm] using hw
  · intro h S _ _ A hM
    exact (quadratic_mixed_bound A hM lam mu).trans h

end QuantumAlgorithmResearch.MultivarNorm
