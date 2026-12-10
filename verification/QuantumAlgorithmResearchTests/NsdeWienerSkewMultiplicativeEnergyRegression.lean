module

public import QuantumAlgorithmResearch.NsdeWiener.SkewMultiplicativeEnergy

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Energy cancellation for two independent rotation planes
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerSkewMultiplicativeEnergyRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators InnerProductSpace Matrix

/-- The two actual skew matrices rotate distinct coordinate planes
with independently specified angular speeds. -/
@[expose]
noncomputable def rotationPlaneMatrix (u v : ℝ) (i : Fin 2) : Matrix (Fin 4) (Fin 4) ℝ :=
  if i = 0 then !![0, -u, 0, 0; u, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  else !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -v; 0, 0, v, 0]

private theorem rotationPlaneMatrix_skew (u v : ℝ) (i : Fin 2) :
    (rotationPlaneMatrix u v i).conjTranspose = -rotationPlaneMatrix u v i := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals simp [rotationPlaneMatrix, Matrix.conjTranspose_apply]

/-- The actual two-plane diffusion has no stochastic change of squared
norm. Its corrected Itô energy drift is the deterministic damping for
any energy-tangent feedback at the current state. -/
theorem two_rotation_planes_ito_energy
    (a u v : ℝ) (z tangent : EuclideanSpace ℝ (Fin 4)) (hQ : ⟪z, tangent⟫_ℝ = 0) :
    let K (i : Fin 2) := (rotationPlaneMatrix u v i).toEuclideanLin
    (2 * ⟪z, (-a) • z + tangent + ∑ i, (1 / 2 : ℝ) • K i (K i z)⟫_ℝ +
      ∑ i, ‖K i z‖ ^ 2) = -2 * a * ‖z‖ ^ 2 ∧
      (∀ i, 2 * ⟪z, K i z⟫_ℝ = 0) := by
  let K (i : Fin 2) := (rotationPlaneMatrix u v i).toEuclideanLin
  have hK (i : Fin 2) : (K i).adjoint = -K i := by
    change (rotationPlaneMatrix u v i).toEuclideanLin.adjoint = -(rotationPlaneMatrix u v i).toEuclideanLin
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, rotationPlaneMatrix_skew, map_neg]
  have hpair (i : Fin 2) (x y : EuclideanSpace ℝ (Fin 4)) :
      ⟪x, K i y⟫_ℝ + ⟪K i x, y⟫_ℝ = 0 := by
    have h := LinearMap.adjoint_inner_right (K i) x y
    rw [hK, LinearMap.neg_apply, inner_neg_right] at h
    linarith only [h]
  exact skew_multiplicative_ito_energy K hpair a z tangent hQ

end QuantumAlgorithmResearchTests.NsdeWienerSkewMultiplicativeEnergyRegression
