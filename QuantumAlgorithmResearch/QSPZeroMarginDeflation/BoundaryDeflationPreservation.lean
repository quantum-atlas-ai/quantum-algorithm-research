import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryDeflationEndpoint
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryDeflationSweepModel
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ExecutionRemainder
open Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridProgram
set_option backward.isDefEq.respectTransparency false
/-! Exact deflation changes only the supplied root, independently of its
finite rational encoding. A nonroot is not accepted for removal. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- G601: all other complex root multiplicities are preserved, and equal
rational encodings produce the same mathematical residual polynomial. -/
theorem boundary_deflation_preservation_certificate : ∀ (a : BoundaryReinsertionPacket) (r : GaussianIntegerFraction),
  0<a.denominator → 0<r.denominator → boundaryReinsertionPolynomial a≠0 →
  let out := boundaryDeflationExtract a r
  (∀ z : ℂ, z≠gaussianPointValue r →
    (boundaryReinsertionPolynomial out.residue).rootMultiplicity z=
      (boundaryReinsertionPolynomial a).rootMultiplicity z) ∧
  (∀ s : GaussianIntegerFraction, 0<s.denominator → gaussianPointValue s=gaussianPointValue r →
    let other := boundaryDeflationExtract a s
    other.removed=out.removed ∧
    boundaryReinsertionPolynomial other.residue=boundaryReinsertionPolynomial out.residue) := by
  intro a r ha hr hp
  let out := boundaryDeflationExtract a r
  have h := (boundary_deflation_extract_certificate a r ha hr).2.2 hp
  have he : boundaryReinsertionPolynomial a=(X-C (gaussianPointValue r))^out.removed*
      boundaryReinsertionPolynomial out.residue := h.2.2.1
  constructor
  · intro z hz
    have hf : ((X-C (gaussianPointValue r))^out.removed : Polynomial ℂ).eval z≠0 := by
      simp only [eval_pow,eval_sub,eval_X,eval_C]
      exact pow_ne_zero _ (sub_ne_zero.mpr hz)
    have hm : ((X-C (gaussianPointValue r))^out.removed : Polynomial ℂ).rootMultiplicity z=0 :=
      rootMultiplicity_eq_zero hf
    have hprod : (X-C (gaussianPointValue r))^out.removed*boundaryReinsertionPolynomial out.residue≠0 := by
      rw [←he]
      exact hp
    rw [he,rootMultiplicity_mul hprod,hm,zero_add]
  · intro s hs hv
    let other := boundaryDeflationExtract a s
    have hother := (boundary_deflation_extract_certificate a s ha hs).2.2 hp
    have hm : other.removed=out.removed := by
      rw [hother.2.2.2.1,h.2.2.2.1,hv]
    refine ⟨hm,?_⟩
    have hid : (X-C (gaussianPointValue r))^out.removed*boundaryReinsertionPolynomial other.residue=
        (X-C (gaussianPointValue r))^out.removed*boundaryReinsertionPolynomial out.residue := by
      have hx := hother.2.2.1
      rw [hv,hm] at hx
      exact hx.symm.trans he
    exact mul_left_cancel₀ (pow_ne_zero _ (X_sub_C_ne_zero _)) hid

theorem boundary_deflation_extract_nonroot (a : BoundaryReinsertionPacket)
    (r : GaussianIntegerFraction) (ha : 0<a.denominator) (hr : 0<r.denominator)
    (hp : (boundaryReinsertionPolynomial a).eval (gaussianPointValue r)≠0) :
    boundaryDeflationExtract a r=⟨a,0,false⟩ := by
  have hzero : boundaryReinsertionPolynomial a≠0 := by
    intro he
    apply hp
    rw [he,Polynomial.eval_zero]
  have hz : boundaryDeflationZero a≠true := by
    intro he
    exact hzero ((boundary_deflation_zero_certificate a ha).1 he)
  have hq := boundary_deflation_divide_certificate a r ha hr
  have hn : ¬((boundaryDeflationDivide a r).remainder=(0,0) ∧ 1<a.coefficients.length) := by
    intro he
    exact hp (hq.2.2.2.2.2.mp he.1)
  rw [boundaryDeflationExtract,if_neg hz]
  cases a.coefficients.length with
  | zero => rfl
  | succ n =>
    change (if (boundaryDeflationDivide a r).remainder=(0,0) ∧ 1<a.coefficients.length then
      BoundaryDeflationResult.mk (boundaryDeflationLoop r n (boundaryDeflationDivide a r).quotient).residue
        ((boundaryDeflationLoop r n (boundaryDeflationDivide a r).quotient).removed+1) false
      else BoundaryDeflationResult.mk a 0 false)=_
    exact if_neg hn

theorem boundary_deflation_product_append (xs ys : List ℂ) :
    boundaryRootProduct (xs++ys)=boundaryRootProduct xs*boundaryRootProduct ys := by
  induction xs with
  | nil => simp [boundaryRootProduct]
  | cons x xs ih => simp only [List.cons_append,boundaryRootProduct,ih,mul_assoc]

theorem boundary_deflation_product_replicate (n : ℕ) (r : ℂ) :
    boundaryRootProduct (List.replicate n r)=(X-C r)^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,boundaryRootProduct,ih,pow_succ']

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
