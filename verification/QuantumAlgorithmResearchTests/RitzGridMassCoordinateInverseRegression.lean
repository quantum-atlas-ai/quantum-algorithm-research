import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassCoordinateInverse
import Mathlib.Tactic.NormNum
set_option backward.isDefEq.respectTransparency false
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
private theorem check_q1_mass_coordinate_inverse_bridge :
∀ (N : ℕ) [NeZero N],
    (∀ i : Fin (2*N) × Fin (2*N),
      (1/3:ℝ) ≤ q1MassCoordinateWeight2D (2*N) i ∧
      q1MassCoordinateWeight2D (2*N) i ≤ 1) ∧
    (∀ a : Q1AliasCoords N,
      q1MassCoordinateWeight2D (2*N) (q1NodalAliasIndex2D N a) =
        q1MassAmplitude N a.2 a.1) ∧
    q1PeriodicReducedFrame2D (2*N) =
      q1MassCoordinateFourier2D (2*N) *
        Matrix.diagonal (fun i => (q1MassCoordinateWeight2D (2*N) i : ℂ)⁻¹) ∧
    q1MassCoordinateAnalysis2D (2*N)*q1PeriodicReducedFrame2D (2*N)=1 ∧
    q1PeriodicReducedFrame2D (2*N)*q1MassCoordinateAnalysis2D (2*N)=1 ∧
    ‖q1MassCoordinateAnalysis2D (2*N)‖≤1 ∧
    q1PeriodicEnergy2D (2*N) =
      (q1PeriodicReducedFrame2D (2*N))ᴴ*q1NodalNewNodeFineStiffness N*
        q1PeriodicReducedFrame2D (2*N) :=
  q1_mass_coordinate_inverse_bridge

-- Independent values on the original complete fine-frequency grid.
example : q1MassCoordinateWeight2D 2 (0,0)=1 := by
  norm_num [q1MassCoordinateWeight2D,q1PeriodicCos,q1PeriodicAngle]
example : q1MassCoordinateWeight2D 2 (1,1)=(1/3:ℝ) := by
  norm_num [q1MassCoordinateWeight2D,q1PeriodicCos,q1PeriodicAngle]
example : q1MassCoordinateWeight2D 2 (1,0)=Real.sqrt 3/3 := by
  norm_num [q1MassCoordinateWeight2D,q1PeriodicCos,q1PeriodicAngle]

-- The inverse is two-sided, including the nontrivial non-dyadic grid.
example : q1MassCoordinateAnalysis2D 6*q1PeriodicReducedFrame2D 6=1 ∧
    q1PeriodicReducedFrame2D 6*q1MassCoordinateAnalysis2D 6=1 := by
  have h := q1_mass_coordinate_inverse_bridge 3
  exact ⟨h.2.2.2.1,h.2.2.2.2.1⟩
example (a : Q1AliasCoords 3) :
    q1MassCoordinateWeight2D 6 (q1NodalAliasIndex2D 3 a)=q1MassAmplitude 3 a.2 a.1 :=
  (q1_mass_coordinate_inverse_bridge 3).2.1 a

#print axioms q1_mass_coordinate_inverse_bridge
end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
