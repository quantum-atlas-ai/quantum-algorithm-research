module

public import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.SourceFamily
public import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.QueryDerivatives
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# The unitary oracle for the two-mode observations
-/

namespace QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

open NormedSpace Finset Matrix
open scoped BigOperators

@[expose] public section

variable {m : ℕ}

/-- The rotation generator is zero outside the two selected singular coordinates. -/
def rotationGeneratorMatrix (a b : Fin m) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.single b a 1 - Matrix.single a b 1

/-- The rotation generator is skew-adjoint. -/
noncomputable def rotationGenerator (a b : Fin m) :
    EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  (rotationGeneratorMatrix a b).toEuclideanLin.toContinuousLinearMap

/-- The adjoint of the generator is its negative. -/
theorem rotationGenerator_skew (a b : Fin m) :
    rotationGenerator a b ∈ skewAdjoint (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) := by
  rw [skewAdjoint.mem_iff, ContinuousLinearMap.star_eq_adjoint]
  have h : (rotationGenerator a b).adjoint.toLinearMap = (-rotationGenerator a b).toLinearMap := by
    rw [← ContinuousLinearMap.adjoint_toLinearMap]
    change (rotationGeneratorMatrix a b).toEuclideanLin.adjoint =
      -(rotationGeneratorMatrix a b).toEuclideanLin
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← map_neg]
    congr 1
    simp [rotationGeneratorMatrix, Matrix.conjTranspose_sub, Matrix.conjTranspose_single, neg_sub]
  apply ContinuousLinearMap.ext
  intro x
  exact LinearMap.congr_fun h x

/-- A coordinate form of the action is used both for the norm and for the prepared state. -/
theorem rotationGenerator_apply (a b : Fin m) (x : EuclideanSpace ℂ (Fin m)) (i : Fin m) :
    rotationGenerator a b x i =
      (if i = b then x a else 0) - (if i = a then x b else 0) := by
  simp [rotationGenerator, rotationGeneratorMatrix, Matrix.toLpLin_apply,
    Matrix.single_mulVec_eq]

/-- The query angle generator is a contraction on the entire register, including all other
singular modes. -/
theorem rotationGenerator_norm {a b : Fin m} (hne : a ≠ b) :
    ‖rotationGenerator a b‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq]
  have hTerm (i : Fin m) :
      ‖rotationGenerator a b x i‖ ^ 2 =
        (if i = b then ‖x a‖ ^ 2 else 0) + (if i = a then ‖x b‖ ^ 2 else 0) := by
    rw [rotationGenerator_apply]
    by_cases hi : i = a
    · subst i
      simp [hne]
    by_cases hj : i = b
    · subst i
      simp [hne.symm]
    · simp [hi, hj]
  simp_rw [hTerm]
  rw [sum_add_distrib]
  simp only [sum_ite_eq', mem_univ, ite_true]
  calc
    _ = ∑ i ∈ ({a, b} : Finset (Fin m)), ‖x i‖ ^ 2 := by
      rw [sum_insert (by simpa), sum_singleton]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _

set_option maxHeartbeats 1000000 in
/-- An eigenvector of a continuous operator remains an eigenvector of its exponential. -/
private theorem exp_apply_eigen {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (G : X →L[ℂ] X) (v : X) (z : ℂ) (hv : G v = z • v) :
    exp G v = Complex.exp z • v := by
  have hPow (n : ℕ) : (G ^ n) v = z ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, mul_apply_eq_comp, hv, map_smul, ih, smul_smul, mul_comm]
  let L : (X →L[ℂ] X) →L[ℂ] X := ContinuousLinearMap.apply ℂ X v
  have hG : HasSum (fun n : ℕ => L ((n.factorial : ℂ)⁻¹ • G ^ n)) (L (exp G)) :=
    L.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) G)
  have hz : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * z ^ n) • v) (exp z • v) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const v
  have heq (n : ℕ) : L ((n.factorial : ℂ)⁻¹ • G ^ n) = ((n.factorial : ℂ)⁻¹ * z ^ n) • v := by
    simp only [map_smul, L, ContinuousLinearMap.apply_apply, hPow, smul_smul]
  rw [Complex.exp_eq_exp_ℂ]
  exact hG.unique (hz.congr_fun heq)

/-- The exponential of the physical generator sends the unit head vector to the normalized
observation of the dyadic rotation family. -/
theorem rotation_prepares_observation {a b : Fin m} (hne : a ≠ b) (θ : ℝ) :
    exp (θ • rotationGenerator a b) (EuclideanSpace.single a 1) =
      twoMode a b (Real.cos θ) (Real.sin θ) := by
  let e : EuclideanSpace ℂ (Fin m) := EuclideanSpace.single a 1
  let f : EuclideanSpace ℂ (Fin m) := EuclideanSpace.single b 1
  let G := rotationGenerator a b
  have he : G e = f := by
    ext i
    rw [rotationGenerator_apply]
    simp [e, f, PiLp.single_apply, hne.symm]
  have hf : G f = -e := by
    ext i
    rw [rotationGenerator_apply]
    simp [e, f, PiLp.single_apply, hne]
  let p := e - Complex.I • f
  let q := e + Complex.I • f
  have hp : G p = Complex.I • p := by
    dsimp [p]
    rw [map_sub, map_smul, he, hf, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, smul_neg]
    abel
  have hq : G q = (-Complex.I) • q := by
    dsimp [q]
    rw [map_add, map_smul, he, hf, smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg,
      one_smul, smul_neg, neg_smul]
    abel
  have hpt : (θ • G) p = ((θ : ℂ) * Complex.I) • p := by
    rw [_root_.smul_apply, hp]
    exact (smul_assoc θ Complex.I p).symm
  have hqt : (θ • G) q = ((θ : ℂ) * -Complex.I) • q := by
    rw [_root_.smul_apply, hq]
    exact (smul_assoc θ (-Complex.I) q).symm
  have hEq : e = (1 / 2 : ℂ) • (p + q) := by
    dsimp [p, q]
    rw [show e - Complex.I • f + (e + Complex.I • f) = (2 : ℂ) • e by
      rw [two_smul]
      abel, smul_smul]
    norm_num
  change exp (θ • G) e = _
  rw [hEq, map_smul, map_add, exp_apply_eigen _ _ _ hpt, exp_apply_eigen _ _ _ hqt, mul_neg,
    ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I]
  ext i
  by_cases hi : i = a
  · subst i
    simp [p, q, e, f, twoMode, PiLp.smul_apply, hne]
    ring
  by_cases hj : i = b
  · subst i
    simp [p, q, e, f, twoMode, PiLp.smul_apply, hne.symm, Complex.ofReal_sin]
    linear_combination -(Complex.sin θ) * Complex.I_mul_I
  · simp [p, q, e, f, twoMode, PiLp.smul_apply, hi, hj]

end
end QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse
