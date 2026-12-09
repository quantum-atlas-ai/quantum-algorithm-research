import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryDeflationMultiplicity
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryReinsertionRoots
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ExecutionRemainder
open Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridProgram
set_option backward.isDefEq.respectTransparency false
/-! The inverse direction genuinely reads R102's returned integer packet.
The root multiplicity is recovered by division, not copied from the root list. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- G600: deflation of the actual reinsertion result recovers all copies of
one supplied rational root, including distinct encodings of the same point. -/
theorem boundary_deflation_reinsertion_certificate : ∀ (d : ℕ) (a : GaussianDyadicArray d)
  (rs : List GaussianIntegerFraction) (r : GaussianIntegerFraction),
  (∀ s∈rs,0<s.denominator) → 0<r.denominator →
  (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))).eval (gaussianPointValue r)≠0 →
  let original := boundaryReinsertionOutput a rs
  let out := boundaryDeflationExtract original.output r
  out.zeroInput=false ∧ out.removed=boundaryRootCount rs (gaussianPointValue r) ∧
  0<out.residue.denominator ∧
  (boundaryReinsertionPolynomial out.residue).eval (gaussianPointValue r)≠0 ∧
  boundaryReinsertionPolynomial original.output=
    (X-C (gaussianPointValue r))^out.removed*boundaryReinsertionPolynomial out.residue ∧
  out.removed+out.residue.coefficients.length=d+1+rs.length := by
  intro d a rs r hrs hr ha
  let original := boundaryReinsertionOutput a rs
  let out := boundaryDeflationExtract original.output r
  have hold := boundary_reinsertion_output_certificate d a rs hrs
  have hroot := boundary_reinsertion_root_certificate d a rs hrs
  have hrem : generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))≠0 := by
    intro hz
    exact ha (by rw [hz,Polynomial.eval_zero])
  have hp : boundaryReinsertionPolynomial original.output≠0 := by
    rw [hold.2.2.1]
    exact mul_ne_zero (boundary_root_product_ne_zero _) hrem
  have h := boundary_deflation_extract_certificate original.output r hold.1 hr
  have he := h.2.2 hp
  have hf : out.zeroInput=false := by
    apply Bool.eq_false_iff.mpr
    intro hz
    exact hp (h.1.mp hz)
  exact ⟨hf,he.2.2.2.1.trans (hroot.2.2 (gaussianPointValue r) ha),he.1,he.2.1,
    he.2.2.1,he.2.2.2.2.trans hold.2.1⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
