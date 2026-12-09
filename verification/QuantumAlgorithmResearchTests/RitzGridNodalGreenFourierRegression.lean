import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalGreenFourier
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
set_option backward.isDefEq.respectTransparency false
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false

private theorem check_q1_nodal_reduced_green_fourier :
  ∀ (N : ℕ) [NeZero N],
  (q1NodalAliasFourier2D N)ᴴ * q1PeriodicReducedGreen2D (2*N) *
    q1NodalAliasFourier2D N =
    Matrix.diagonal (fun a : Q1AliasCoords N =>
      (q1NodalGreenScalar N a.2.1 a.2.2 a.1 : ℂ)) :=
  q1_nodal_reduced_green_fourier

-- Consume the original assembled operator: the three N=1 details are nonzero.
example : ((q1NodalAliasFourier2D 1)ᴴ * q1PeriodicReducedGreen2D (2*1) *
    q1NodalAliasFourier2D 1) ((0,0),(0,0)) ((0,0),(0,0)) = (0 : ℂ) := by
  rw [q1_nodal_reduced_green_fourier]
  norm_num [q1NodalGreenScalar,q1RitzMeshScale,q1AliasCos,q1NodalAliasMu,q1NodalSignedCos]

example : ((q1NodalAliasFourier2D 1)ᴴ * q1PeriodicReducedGreen2D (2*1) *
    q1NodalAliasFourier2D 1) ((1,0),(0,0)) ((1,0),(0,0)) = (1/16 : ℂ) := by
  rw [q1_nodal_reduced_green_fourier]
  norm_num [q1NodalGreenScalar,q1RitzMeshScale,q1AliasCos,q1NodalAliasMu,q1NodalSignedCos]

example : ((q1NodalAliasFourier2D 1)ᴴ * q1PeriodicReducedGreen2D (2*1) *
    q1NodalAliasFourier2D 1) ((0,1),(0,0)) ((0,1),(0,0)) = (1/16 : ℂ) := by
  rw [q1_nodal_reduced_green_fourier]
  norm_num [q1NodalGreenScalar,q1RitzMeshScale,q1AliasCos,q1NodalAliasMu,q1NodalSignedCos]

example : ((q1NodalAliasFourier2D 1)ᴴ * q1PeriodicReducedGreen2D (2*1) *
    q1NodalAliasFourier2D 1) ((1,1),(0,0)) ((1,1),(0,0)) = (3/32 : ℂ) := by
  rw [q1_nodal_reduced_green_fourier]
  norm_num [q1NodalGreenScalar,q1RitzMeshScale,q1AliasCos,q1NodalAliasMu,q1NodalSignedCos]

example : ((q1NodalAliasFourier2D 1)ᴴ * q1PeriodicReducedGreen2D (2*1) *
    q1NodalAliasFourier2D 1) ((1,0),(0,0)) ((0,1),(0,0)) = 0 := by
  rw [q1_nodal_reduced_green_fourier]
  norm_num [Matrix.diagonal]

private theorem green_cos3_neg : q1AliasCos 3 (2 : Fin 3) = -(1/2 : ℝ) := by
  change Real.cos (Real.pi*2/3) = -(1/2 : ℝ)
  rw [show Real.pi*2/3 = Real.pi-Real.pi/3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]
private theorem green_cos3_pos : q1AliasCos 3 (1 : Fin 3) = (1/2 : ℝ) := by
  norm_num [q1AliasCos, Real.cos_pi_div_three]

-- Genuine negative cosine in an original fine-frequency diagonal.
example : ((q1NodalAliasFourier2D 3)ᴴ * q1PeriodicReducedGreen2D (2*3) *
    q1NodalAliasFourier2D 3) ((0,0),(2,1)) ((0,0),(2,1)) = (1/108 : ℂ) := by
  rw [q1_nodal_reduced_green_fourier]
  norm_num [q1NodalGreenScalar,q1RitzMeshScale,q1NodalAliasMu,q1NodalSignedCos,
    green_cos3_neg,green_cos3_pos]

-- Genuine negative cosine in an original fine-frequency diagonal.
example : ((q1NodalAliasFourier2D 3)ᴴ * q1PeriodicReducedGreen2D (2*3) *
    q1NodalAliasFourier2D 3) ((1,0),(2,1)) ((1,0),(2,1)) = (1/60 : ℂ) := by
  rw [q1_nodal_reduced_green_fourier]
  norm_num [q1NodalGreenScalar,q1RitzMeshScale,q1NodalAliasMu,q1NodalSignedCos,
    green_cos3_neg,green_cos3_pos]

#print axioms q1_nodal_reduced_green_fourier
end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
