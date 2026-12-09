import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GridData
import Mathlib.Data.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-!
# Periodic neighbor and coarse-node indices for arbitrary Q1 grids

These indices describe the existing nodal mass/stiffness/interpolation matrices.
They do not introduce a different discretization or assume a Fourier identity.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

/-- The next node, with periodic wrap-around. -/
def q1Next {N : ℕ} [NeZero N] (i : Fin N) : Fin N :=
  ⟨(i.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩

/-- The previous node, with periodic wrap-around. -/
def q1Prev {N : ℕ} [NeZero N] (i : Fin N) : Fin N :=
  ⟨(i.val + N - 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩

/-- The coarse node immediately at or to the left of a fine node. -/
def q1CoarseFloor {N : ℕ} (i : Fin (2 * N)) : Fin N :=
  ⟨i.val / 2, by have hi := i.isLt; omega⟩

/-- Positive-sign angle of a fine-grid Fourier frequency. -/
noncomputable def q1PeriodicAngle (N : ℕ) (k : Fin N) : ℝ :=
  2 * Real.pi * (k.val : ℝ) / (N : ℝ)

/-- The cosine in the actual periodic mass and stiffness symbols. -/
noncomputable def q1PeriodicCos (N : ℕ) (k : Fin N) : ℝ :=
  Real.cos (q1PeriodicAngle N k)

/-- Actual one-dimensional mass eigenvalue for a normalized Fourier column. -/
noncomputable def q1PeriodicMassSymbol (N : ℕ) (k : Fin N) : ℝ :=
  (2 + q1PeriodicCos N k) / (3 * (N : ℝ))

/-- Actual one-dimensional stiffness eigenvalue before mass normalization. -/
noncomputable def q1PeriodicStiffnessSymbol (N : ℕ) (k : Fin N) : ℝ :=
  2 * (N : ℝ) * (1 - q1PeriodicCos N k)

/-- The two fine aliases of each coarse frequency: `k` and `k+N`.
The underlying equivalence also certifies complete frequency coverage. -/
def q1AliasIndex (N : ℕ) (e : Fin 2) (k : Fin N) : Fin (2 * N) :=
  finProdFinEquiv (e, k)

/-- The cosine of the natural, not centered, representative of a coarse mode. -/
noncomputable def q1AliasCos (N : ℕ) (k : Fin N) : ℝ :=
  Real.cos (Real.pi * (k.val : ℝ) / (N : ℝ))

end QuantumAlgorithmResearch.RitzQuantumAccess
