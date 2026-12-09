import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryReinsertionAlgebra
import Mathlib.Algebra.Polynomial.Roots
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ExecutionRemainder
open Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridProgram
set_option backward.isDefEq.respectTransparency false
/-! No rounding after multiplication: the actual finite polynomial preserves
all supplied root multiplicities, including repeated and coincident roots. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

theorem boundary_root_product_ne_zero (rs : List ℂ) : boundaryRootProduct rs≠0 := by
  induction rs with
  | nil => exact one_ne_zero
  | cons r rs ih => exact mul_ne_zero (X_sub_C_ne_zero r) ih

theorem boundary_root_product_eval_zero (rs : List ℂ) (z : ℂ) (hz : z∈rs) :
    (boundaryRootProduct rs).eval z=0 := by
  induction rs with
  | nil => simp at hz
  | cons r rs ih =>
    rcases List.mem_cons.mp hz with hr|ht
    · subst z
      simp [boundaryRootProduct]
    · simp only [boundaryRootProduct,Polynomial.eval_mul,ih ht,mul_zero]

theorem boundary_root_product_multiplicity (rs : List ℂ) (z : ℂ) :
    (boundaryRootProduct rs).rootMultiplicity z = by classical exact rs.count z := by
  classical
  induction rs with
  | nil => simp [boundaryRootProduct]
  | cons r rs ih =>
    rw [boundaryRootProduct,rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero r)
      (boundary_root_product_ne_zero rs)),rootMultiplicity_X_sub_C,ih]
    by_cases h : z=r
    · subst z
      simp [Nat.add_comm]
    · simp [h,Ne.symm h]

/-- G567: exact multiplicity for the actual output; the zero-polynomial
convention is excluded only where multiplicity additivity requires it. -/
theorem boundary_reinsertion_root_certificate : ∀ (d : ℕ) (a : GaussianDyadicArray d) (rs : List GaussianIntegerFraction),
  (∀ r∈rs,0<r.denominator) →
  let R := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
  let Q := boundaryReinsertionPolynomial (boundaryReinsertionOutput a rs).output
  (∀ r∈rs,Q.eval (gaussianPointValue r)=0) ∧
  (R≠0 → ∀ z : ℂ, Q.rootMultiplicity z=boundaryRootCount rs z+R.rootMultiplicity z) ∧
  (∀ z : ℂ, R.eval z≠0 → Q.rootMultiplicity z=boundaryRootCount rs z) := by
  intro d a rs h
  let R := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
  let Q := boundaryReinsertionPolynomial (boundaryReinsertionOutput a rs).output
  have hp : Q=boundaryRootProduct (rs.map gaussianPointValue)*R :=
    (boundary_reinsertion_output_certificate d a rs h).2.2.1
  have hm (hR : R≠0) (z : ℂ) : Q.rootMultiplicity z=boundaryRootCount rs z+R.rootMultiplicity z := by
    rw [hp,rootMultiplicity_mul (mul_ne_zero (boundary_root_product_ne_zero _) hR),
      boundary_root_product_multiplicity]
    rfl
  refine ⟨?_,hm,?_⟩
  · intro r hr
    change Q.eval (gaussianPointValue r)=0
    rw [hp,Polynomial.eval_mul,boundary_root_product_eval_zero _ _ (List.mem_map.mpr ⟨r,hr,rfl⟩),zero_mul]
  · intro z hz
    change R.eval z≠0 at hz
    change Q.rootMultiplicity z=boundaryRootCount rs z
    have hR : R≠0 := by intro hzero; rw [hzero,Polynomial.eval_zero] at hz; exact hz rfl
    rw [hm hR z,rootMultiplicity_eq_zero hz,Nat.add_zero]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
