module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Tactic

@[expose] public section
/-! Real polynomial interpolation for the principal logarithm on a finite
conjugation-closed set. This is the algebraic step toward an actual real
matrix logarithm, not yet the matrix-logarithm consumer. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Polynomial
open scoped BigOperators Polynomial

def realPartPolynomial (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.re (by simp)⟩

theorem realPartPolynomial_coeff (p : ℂ[X]) (k : ℕ) :
    (realPartPolynomial p).coeff k = (p.coeff k).re := rfl

theorem realPartPolynomial_map (p : ℂ[X]) :
    (realPartPolynomial p).map Complex.ofRealHom =
      (1/2 : ℝ) • (p + p.map (starRingEnd ℂ)) := by
  ext k
  simp only [Polynomial.coeff_map, Polynomial.coeff_smul, Polynomial.coeff_add,
    realPartPolynomial_coeff, Complex.real_smul]
  change ((p.coeff k).re : ℂ) = ((1/2 : ℝ) : ℂ) * (p.coeff k + star (p.coeff k))
  apply Complex.ext <;> simp
  ring

theorem realPartPolynomial_eval (p : ℂ[X]) (z : ℂ) :
    (realPartPolynomial p).eval₂ Complex.ofRealHom z =
      (1/2 : ℝ) • (p.eval z + star (p.eval (star z))) := by
  rw [← Polynomial.eval_map, realPartPolynomial_map, Polynomial.eval_smul,
    Polynomial.eval_add]
  have hc := Polynomial.eval_map_apply (p := p) (starRingEnd ℂ) (star z)
  simpa only [starRingEnd_apply, star_star] using!
    congrArg (fun w : ℂ => (1/2 : ℝ) • (p.eval z + w)) hc

/-- Repeated spectral values are removed by the finset; no matching of
conjugate eigenspaces or eigenvalue multiplicities is required. -/
theorem exists_real_log_interpolating_polynomial (s : Finset ℂ)
    (hs : ∀ z ∈ s, star z ∈ s) (harg : ∀ z ∈ s, z.arg ≠ Real.pi) :
    ∃ q : ℝ[X], ∀ z ∈ s, q.eval₂ Complex.ofRealHom z = Complex.log z := by
  classical
  let p : ℂ[X] := Lagrange.interpolate s id Complex.log
  have hp (z : ℂ) (hz : z ∈ s) : p.eval z = Complex.log z :=
    Lagrange.eval_interpolate_at_node Complex.log (by intro a _ b _ h; exact h) hz
  refine ⟨realPartPolynomial p, ?_⟩
  intro z hz
  rw [realPartPolynomial_eval, hp z hz, hp (star z) (hs z hz)]
  rw [show Complex.log (star z) = star (Complex.log z) from Complex.log_conj z (harg z hz)]
  simp only [star_star]
  module

#print axioms realPartPolynomial_coeff
#print axioms realPartPolynomial_map
#print axioms realPartPolynomial_eval
#print axioms exists_real_log_interpolating_polynomial
end TrotterConnectedIsingResearch
