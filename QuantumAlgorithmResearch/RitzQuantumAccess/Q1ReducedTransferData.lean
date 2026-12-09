import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicReducedBridgeData
set_option backward.isDefEq.respectTransparency false
/-!
# Actual reduced nodal transfer and Green operators

In two dimensions, scaling nodal coefficient vectors by the mesh width changes
the original bilinear interpolation to exactly one half of that interpolation.
These definitions retain the original periodic grid and its constant zero mode.
They do not assume a contraction bound or supply a quantum implementation.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

set_option autoImplicit false

/-- The actual two-dimensional interpolation in reduced nodal coordinates. -/
noncomputable def q1PeriodicReducedTransfer2D (N : ℕ) :
    Matrix (Fin (2 * N) × Fin (2 * N)) (Fin N × Fin N) ℂ :=
  (1 / 2 : ℂ) • q1PeriodicInterpolation2D N

/-- The original dual-load Green operator in two-dimensional reduced coordinates. -/
noncomputable def q1PeriodicReducedGreen2D (N : ℕ) [NeZero N] :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  (((1 / (N : ℝ)) ^ 2 : ℝ) : ℂ) • q1PeriodicGreen2D N

/-- The normalized constant nodal vector on an `N × N` periodic grid. -/
noncomputable def q1PeriodicReducedConstant2D (N : ℕ) : Fin N × Fin N → ℂ :=
  fun _ => 1 / (N : ℂ)

end QuantumAlgorithmResearch.RitzQuantumAccess
