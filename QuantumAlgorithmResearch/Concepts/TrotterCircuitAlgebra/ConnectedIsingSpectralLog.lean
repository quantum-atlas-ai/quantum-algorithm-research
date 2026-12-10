module

public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.RealMatrixCoordinates
public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.ConnectedIsingRealPolynomial
public import Qatlib.Concepts.MpsAdaptation.MpsTransfer.UnitaryMoments
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

@[expose] public section
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
/-! Real polynomial functional calculus on an actual complex unitary spectrum.
Quantitative real logarithm construction is developed from this exact bridge. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix Polynomial
open scoped BigOperators Polynomial Matrix.Norms.L2Operator

abbrev ComplexParticle (n : ℕ) := Matrix (MajoranaIndex n) (MajoranaIndex n) ℂ

theorem complexification_aeval {n : ℕ} (E : SingleParticle n) (q : ℝ[X]) :
    (Polynomial.aeval E q).map Complex.ofReal =
      Polynomial.aeval (E.map Complex.ofReal) (q.map Complex.ofRealHom) := by
  let f : SingleParticle n →+* ComplexParticle n := Complex.ofRealHom.mapMatrix
  change f (Polynomial.aeval E q) = Polynomial.aeval (f E) (q.map Complex.ofRealHom)
  refine Polynomial.map_aeval_eq_aeval_map (φ := Complex.ofRealHom) (ψ := f) ?_ q E
  ext r p t
  by_cases h : p=t <;> simp [f, Matrix.algebraMap_eq_diagonal, h]

theorem aeval_diagonal_complex {n : ℕ} (z : MajoranaIndex n → ℂ) (p : ℂ[X]) :
    Polynomial.aeval (Matrix.diagonal z) p = Matrix.diagonal (fun j => p.eval (z j)) := by
  have heval : (Polynomial.aeval z) p = fun j => p.eval (z j) := by
    funext j
    rw [Polynomial.aeval_pi_apply₂]
    simp [Polynomial.aeval_def]
  have h := Polynomial.aeval_algHom_apply (Matrix.diagonalAlgHom ℂ) z p
  rw [heval] at h
  exact h

theorem aeval_unitary_diagonalization {n : ℕ} (E V : ComplexParticle n)
    (hVV : V * Vᴴ = 1) (z : MajoranaIndex n → ℂ)
    (hE : E = V * Matrix.diagonal z * Vᴴ) (p : ℂ[X]) :
    Polynomial.aeval E p = V * Matrix.diagonal (fun j => p.eval (z j)) * Vᴴ := by
  let U : Matrix.unitaryGroup (MajoranaIndex n) ℂ :=
    ⟨V, Matrix.mem_unitaryGroup_iff.mpr hVV⟩
  let phi := Unitary.conjStarAlgAut ℂ (ComplexParticle n) U
  have he : E = phi (Matrix.diagonal z) := hE
  rw [he, Polynomial.aeval_algHom_apply, aeval_diagonal_complex]
  rfl

/-- A real polynomial taking principal logarithms at the actual eigenvalues
produces the genuine matrix logarithm's spectral representation. -/
theorem real_log_polynomial_spectral {n : ℕ} (E : SingleParticle n)
    (V : ComplexParticle n) (hVV : V * Vᴴ = 1) (z : MajoranaIndex n → ℂ)
    (hE : E.map Complex.ofReal = V * Matrix.diagonal z * Vᴴ)
    (q : ℝ[X]) (hq : ∀ j, q.eval₂ Complex.ofRealHom (z j) = Complex.log (z j)) :
    (Polynomial.aeval E q).map Complex.ofReal =
      V * Matrix.diagonal (fun j => Complex.log (z j)) * Vᴴ := by
  rw [complexification_aeval, aeval_unitary_diagonalization _ V hVV z hE]
  simp only [Polynomial.eval_map, hq]

#print axioms complexification_aeval
#print axioms aeval_diagonal_complex
#print axioms aeval_unitary_diagonalization
#print axioms real_log_polynomial_spectral
end TrotterConnectedIsingResearch
