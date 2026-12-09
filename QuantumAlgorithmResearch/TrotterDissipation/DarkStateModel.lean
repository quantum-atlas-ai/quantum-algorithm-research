module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

/-! # Actual dissipative evolution and dark-state obstruction vocabulary -/
set_option autoImplicit false

namespace QuantumAlgorithmResearch.TrotterDissipation
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The actual matrix exponential, acting with the Euclidean operator norm. -/
noncomputable def dissipativeEvolution (H L : Matrix n n ℂ) (t : ℝ) :
    EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
  Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
    (NormedSpace.exp (t • (Complex.I • H - L)))

/-- A nonzero real-frequency eigenvector of H in the kernel of L. -/
def HasDarkState (H L : Matrix n n ℂ) : Prop :=
  ∃ (v : n → ℂ) (ω : ℝ),
    v ≠ 0 ∧ H *ᵥ v = (ω : ℂ) • v ∧ L *ᵥ v = 0

/-- Uniform exponential decay, including the necessary prefactor freedom. -/
def ExponentiallyStable (H L : Matrix n n ℂ) : Prop :=
  ∃ C μ : ℝ, 1 ≤ C ∧ 0 < μ ∧
    ∀ t : ℝ, 0 ≤ t → ‖dissipativeEvolution H L t‖ ≤ C * Real.exp (-μ * t)

end QuantumAlgorithmResearch.TrotterDissipation
