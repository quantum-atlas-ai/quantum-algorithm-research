import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryDeflationEndpoint
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPBoundaryDeflationRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Polynomial

example : ∀ (a : BoundaryReinsertionPacket) (r : GaussianIntegerFraction),
  0<a.denominator → 0<r.denominator →
  let p := boundaryReinsertionPolynomial a
  let v := gaussianPointValue r
  let q := boundaryDeflationDivide a r
  let e := gaussianPointValue ⟨q.remainder,q.quotient.denominator⟩
  q.quotient.denominator=a.denominator*r.denominator^(a.coefficients.length-1) ∧
  q.quotient.coefficients.length=a.coefficients.length-1 ∧
  0<q.quotient.denominator ∧
  p=(X-C v)*boundaryReinsertionPolynomial q.quotient+C e ∧
  e=p.eval v ∧ (q.remainder=(0,0) ↔ p.eval v=0)
 := boundary_deflation_divide_certificate
#print axioms boundary_deflation_divide_certificate

example : ∀ (a : BoundaryReinsertionPacket), 0<a.denominator →
  (boundaryDeflationZero a=true ↔ boundaryReinsertionPolynomial a=0)
 := boundary_deflation_zero_certificate
#print axioms boundary_deflation_zero_certificate

example : ∀ (a : BoundaryReinsertionPacket) (r : GaussianIntegerFraction),
  0<a.denominator → 0<r.denominator →
  let p := boundaryReinsertionPolynomial a
  let v := gaussianPointValue r
  let out := boundaryDeflationExtract a r
  (out.zeroInput=true ↔ p=0) ∧
  (p=0 → out.removed=0 ∧ out.residue=a) ∧
  (p≠0 → 0<out.residue.denominator ∧
    (boundaryReinsertionPolynomial out.residue).eval v≠0 ∧
    p=(X-C v)^out.removed*boundaryReinsertionPolynomial out.residue ∧
    out.removed=p.rootMultiplicity v ∧
    out.removed+out.residue.coefficients.length=a.coefficients.length)
 := boundary_deflation_extract_certificate
#print axioms boundary_deflation_extract_certificate

example : ∀ (d : ℕ) (a : GaussianDyadicArray d)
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
  out.removed+out.residue.coefficients.length=d+1+rs.length
 := boundary_deflation_reinsertion_certificate
#print axioms boundary_deflation_reinsertion_certificate

private def oneRoot : GaussianIntegerFraction := ⟨(1,0),1⟩
private def sameRoot : GaussianIntegerFraction := ⟨(2,0),2⟩
private def nonAxis : GaussianIntegerFraction := ⟨(3,4),5⟩
private def packet : BoundaryReinsertionPacket :=
  ⟨20,[(-6,-8),(22,16),(-26,-8),(10,0)]⟩

-- No root list or known multiplicity is an input to these executions.
example : boundaryDeflationExtract packet oneRoot=
    ⟨⟨20,[(-6,-8),(10,0)]⟩,2,false⟩ := by decide
example : boundaryDeflationExtract packet sameRoot=
    ⟨⟨640,[(-192,-256),(320,0)]⟩,2,false⟩ := by decide
example : boundaryDeflationExtract packet nonAxis=
    ⟨⟨2500,[(1250,0),(-2500,0),(1250,0)]⟩,1,false⟩ := by
  norm_num [boundaryDeflationExtract,boundaryDeflationZero,packet,nonAxis,
    boundaryDeflationLoop,boundaryDeflationDivide,boundaryDeflationRaw,
    gaussianIntegerScale,gaussianIntegerMul,gaussianScalarAdd]
example : boundaryDeflationExtract packet ⟨(0,0),1⟩=⟨packet,0,false⟩ := by decide

-- Leading zero words must not invalidate the stopping or degree argument.
example : boundaryDeflationExtract ⟨1,[(1,0),(-2,0),(1,0),(0,0),(0,0)]⟩ oneRoot=
    ⟨⟨1,[(1,0),(0,0),(0,0)]⟩,2,false⟩ := by decide
example : boundaryDeflationExtract ⟨7,[(0,0),(0,0)]⟩ oneRoot=
    ⟨⟨7,[(0,0),(0,0)]⟩,0,true⟩ := by decide
example : boundaryDeflationExtract ⟨7,[]⟩ oneRoot=⟨⟨7,[]⟩,0,true⟩ := by decide
example : (boundaryDeflationDivide ⟨7,[(2,-3)]⟩ nonAxis).quotient.coefficients=[] := by decide

-- A nonroot produces a nonzero exact remainder, not a rounded acceptance.
example : (boundaryDeflationDivide ⟨1,[(1,0),(1,0)]⟩ oneRoot).remainder=(2,0) := by decide

example : (boundaryReinsertionPolynomial packet).rootMultiplicity (1:ℂ)=2 := by
  have hp : boundaryReinsertionPolynomial packet≠0 := by
    intro h
    have he := (boundary_deflation_zero_certificate packet (by decide)).2 h
    have hf : boundaryDeflationZero packet=false := by decide
    rw [hf] at he
    cases he
  have h := (boundary_deflation_extract_certificate packet oneRoot (by decide) (by decide)).2.2 hp
  have hr : (boundaryDeflationExtract packet oneRoot).removed=2 := by decide
  have hv : gaussianPointValue oneRoot=(1:ℂ) := by norm_num [gaussianPointValue,oneRoot]
  simpa only [hr,hv] using h.2.2.2.1.symm

private def halfInput : GaussianDyadicArray 0 := ⟨1,#v[(1,0)]⟩
example : (boundaryReinsertionOutput halfInput [oneRoot,sameRoot,nonAxis]).output=packet := by decide

-- The actual R102 output, not a mathematical product substituted for it.
example : (boundaryDeflationExtract
    (boundaryReinsertionOutput halfInput [oneRoot,sameRoot,nonAxis]).output oneRoot).removed=2 := by decide

-- Certification is independent of the finite encoding of the same point.
example (a : BoundaryReinsertionPacket) (ha : 0<a.denominator)
    (hp : boundaryReinsertionPolynomial a≠0) :
    (boundaryDeflationExtract a oneRoot).removed=(boundaryDeflationExtract a sameRoot).removed := by
  have h1 := (boundary_deflation_extract_certificate a oneRoot ha (by decide)).2.2 hp
  have h2 := (boundary_deflation_extract_certificate a sameRoot ha (by decide)).2.2 hp
  have he : gaussianPointValue oneRoot=gaussianPointValue sameRoot := by
    norm_num [gaussianPointValue,oneRoot,sameRoot]
  rw [h1.2.2.2.1,h2.2.2.2.1,he]

end Qatlib.Tests.QSPBoundaryDeflationRegression
