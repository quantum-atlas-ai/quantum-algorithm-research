import QuantumAlgorithmResearch.DenseHistory.ZeroFrequency
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Tactic.Ring
/-! The physical pure-state bridge uses a real time parameter. In particular,
complex conjugation differentiates the Schrödinger velocity to its conjugate;
the Hermitian Hamiltonian then gives the density commutator with the correct
sign. No state-preparation or readout cost follows from this representation. -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.Elementwise

namespace QuantumAlgorithmResearch.DenseHistory

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The rank-one matrix `|ψ⟩⟨ψ|`, without a normalization assumption. -/
noncomputable def ketDensity (ψ : I → ℂ) : Matrix I I ℂ :=
  fun i j => ψ i * star (ψ j)

/-- Observable trace on the rank-one density matrix is the ket expectation. -/
theorem trace_ket_density (O : Matrix I I ℂ) (ψ : I → ℂ) :
    Matrix.trace (O * ketDensity ψ) = ∑ i, star (ψ i) * (O *ᵥ ψ) i := by
  change Matrix.trace (O * Matrix.vecMulVec ψ (star ψ)) = _
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
  simp [dotProduct, mul_comm]

private theorem ket_density_velocity (H : Matrix I I ℂ) (ψ : I → ℂ)
    (hH : H.IsHermitian) (i j : I) :
    (densityGenerator H (ketDensity ψ)) i j =
      ((-Complex.I) • (H *ᵥ ψ)) i * star (ψ j) +
        ψ i * star (((-Complex.I) • (H *ᵥ ψ)) j) := by
  have hleft : (H * ketDensity ψ) i j = (H *ᵥ ψ) i * star (ψ j) := by
    change (H * Matrix.vecMulVec ψ (star ψ)) i j = _
    rw [Matrix.mul_vecMulVec]
    rfl
  have hrow : star (H *ᵥ ψ) = star ψ ᵥ* H := by
    rw [Matrix.star_mulVec, hH.eq]
  have hright : (ketDensity ψ * H) i j = ψ i * star ((H *ᵥ ψ) j) := by
    change (Matrix.vecMulVec ψ (star ψ) * H) i j = _
    rw [Matrix.vecMulVec_mul, ← hrow]
    rfl
  change (-Complex.I) * ((H * ketDensity ψ) i j - (ketDensity ψ * H) i j) = _
  rw [hleft, hright]
  simp only [Pi.smul_apply, smul_eq_mul, star_mul, star_neg, Complex.star_def,
    Complex.conj_I, neg_neg]
  ring

/-- A Schrödinger solution induces the physical density ODE at real time `t`. -/
theorem ket_density_hasDerivAt (H : Matrix I I ℂ) (ψ : ℝ → I → ℂ) (t : ℝ)
    (hH : H.IsHermitian)
    (hψ : HasDerivAt ψ ((-Complex.I) • (H *ᵥ ψ t)) t) :
    HasDerivAt (fun s => ketDensity (ψ s))
      (densityGenerator H (ketDensity (ψ t))) t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  rw [ket_density_velocity H (ψ t) hH i j]
  exact (hasDerivAt_pi.mp hψ i).mul (hasDerivAt_pi.mp hψ j).star

end QuantumAlgorithmResearch.DenseHistory
