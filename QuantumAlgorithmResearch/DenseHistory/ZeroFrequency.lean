import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
/-! The identity is an unavoidable zero-frequency mode of Hamiltonian density
evolution. A scalar energy shift cannot remove it. This does not rule out
algorithms that handle the zero mode explicitly. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Hamiltonian density evolution on matrices, with the physical commutator sign. -/
noncomputable def densityGenerator (H ρ : Matrix I I ℂ) : Matrix I I ℂ :=
  (-Complex.I) • (H * ρ - ρ * H)

theorem density_generator_identity (H : Matrix I I ℂ) :
    densityGenerator H 1 = 0 := by
  simp [densityGenerator]

theorem density_generator_scalar_shift (H ρ : Matrix I I ℂ) (c : ℂ) :
    densityGenerator (H + c • 1) ρ = densityGenerator H ρ := by
  simp [densityGenerator, Matrix.add_mul, Matrix.mul_add]

/-- The zero mode has nonzero integral readout: trace(I I) equals the dimension. -/
theorem zero_mode_readout :
    Matrix.trace ((1 : Matrix I I ℂ) * 1) = (Fintype.card I : ℂ) := by
  simp

end QuantumAlgorithmResearch.DenseHistory
