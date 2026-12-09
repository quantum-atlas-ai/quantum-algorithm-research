import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryReinsertionEndpoint
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

set_option autoImplicit false
namespace Qatlib.Tests.QSPBoundaryReinsertionRegression
open Matrix Polynomial QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Matrix.Norms.L2Operator

example : ∀ (r : GaussianIntegerFraction) (cs : List GaussianDyadicScalar),
  (boundaryReinsertionLinear r cs).length=cs.length+1 ∧
  boundaryReinsertionCoefficients (boundaryReinsertionLinear r cs)=
    (C (r.denominator : ℂ)*X-C (gaussianScalarDecode 0 r.numerator))*boundaryReinsertionCoefficients cs
 := boundary_reinsertion_linear_certificate
#print axioms boundary_reinsertion_linear_certificate

example : ∀ (a : BoundaryReinsertionPacket) (rs : List GaussianIntegerFraction),
  (∀ r∈rs,0<r.denominator) →
  let out := boundaryReinsertionRun a rs
  let m := rs.length
  let n := a.coefficients.length
  out.output.denominator=a.denominator*(rs.map (fun r => r.denominator)).prod ∧
  out.output.coefficients.length=n+m ∧
  boundaryReinsertionPolynomial out.output=
    boundaryRootProduct (rs.map gaussianPointValue)*boundaryReinsertionPolynomial a ∧
  out.multiplications=6*m*n+3*m*(m-1)+m ∧ out.additions=6*m*n+3*m*(m-1)
 := boundary_reinsertion_run_certificate
#print axioms boundary_reinsertion_run_certificate

example : ∀ (d : ℕ) (a : GaussianDyadicArray d) (rs : List GaussianIntegerFraction),
  (∀ r∈rs,0<r.denominator) →
  let out := boundaryReinsertionOutput a rs
  let R := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
  0<out.output.denominator ∧ out.output.coefficients.length=d+1+rs.length ∧
  boundaryReinsertionPolynomial out.output=boundaryRootProduct (rs.map gaussianPointValue)*R ∧
  (boundaryReinsertionPolynomial out.output).natDegree≤d+rs.length
 := boundary_reinsertion_output_certificate
#print axioms boundary_reinsertion_output_certificate

example : ∀ (d : ℕ) (a : GaussianDyadicArray d) (rs : List GaussianIntegerFraction),
  (∀ r∈rs,0<r.denominator) →
  let R := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
  let Q := boundaryReinsertionPolynomial (boundaryReinsertionOutput a rs).output
  (∀ r∈rs,Q.eval (gaussianPointValue r)=0) ∧
  (R≠0 → ∀ z : ℂ, Q.rootMultiplicity z=boundaryRootCount rs z+R.rootMultiplicity z) ∧
  (∀ z : ℂ, R.eval z≠0 → Q.rootMultiplicity z=boundaryRootCount rs z)
 := boundary_reinsertion_root_certificate
#print axioms boundary_reinsertion_root_certificate

example : ∀ (ts ss : List ℂ), ts.length=ss.length →
  (∀ r∈ts,‖r‖=1) → (∀ r∈ss,‖r‖=1) →
  ∀ z : ℂ, ‖z‖=1 →
  ‖(boundaryRootProduct ss).eval z‖≤(2:ℝ)^ss.length ∧
  |‖(boundaryRootProduct ss).eval z‖^2-‖(boundaryRootProduct ts).eval z‖^2|≤
    (4:ℝ)^ts.length*boundaryRootDistance ts ss
 := boundary_reinsertion_perturbation_certificate
#print axioms boundary_reinsertion_perturbation_certificate

example : ∀ (d : ℕ) (P : Polynomial ℂ) (a : GaussianDyadicArray d)
  (ts : List ℂ) (rs : List GaussianIntegerFraction) (H : ℂ → ℝ) (B ε : ℝ),
  ts.length=rs.length → (∀ r∈ts,‖r‖=1) →
  (∀ r∈rs,0<r.denominator ∧ ‖gaussianPointValue r‖=1) → 0≤B → 0≤ε →
  (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖^2+‖(boundaryRootProduct ts).eval z‖^2*H z=1) →
  (∀ z : ℂ, ‖z‖=1 → 0≤H z ∧ H z≤B) →
  (∀ z : ℂ, ‖z‖=1 → |‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))).eval z‖^2-H z|≤ε) →
  let Q := boundaryReinsertionPolynomial (boundaryReinsertionOutput a rs).output
  ∀ z : ℂ, ‖z‖=1 →
  circleResidual P Q z≤(4:ℝ)^rs.length*(ε+B*boundaryRootDistance ts (rs.map gaussianPointValue)) ∧
  ‖(circleCompletion P Q z)ᴴ*circleCompletion P Q z-1‖≤
    (4:ℝ)^rs.length*(ε+B*boundaryRootDistance ts (rs.map gaussianPointValue))
 := boundary_reinsertion_residual_certificate
#print axioms boundary_reinsertion_residual_certificate

private def firstRoot : GaussianIntegerFraction := ⟨(1,0),1⟩
private def duplicateRoot : GaussianIntegerFraction := ⟨(2,0),2⟩
private def nonaxisRoot : GaussianIntegerFraction := ⟨(3,4),5⟩
private def roots : List GaussianIntegerFraction := [firstRoot,duplicateRoot,nonaxisRoot]
private def halfInput : GaussianDyadicArray 0 := ⟨1,Vector.ofFn (fun _ => (1,0))⟩

-- Actual integers, including two encodings of the same boundary root.
example : (boundaryReinsertionRun ⟨2,[(1,0)]⟩ roots).output=
    ⟨20,[(-6,-8),(22,16),(-26,-8),(10,0)]⟩ := by decide
example : (boundaryReinsertionRun ⟨2,[(1,0)]⟩ roots).multiplications=39 ∧
    (boundaryReinsertionRun ⟨2,[(1,0)]⟩ roots).additions=36 := by decide
example : (boundaryReinsertionOutput halfInput roots).output=
    ⟨20,[(-6,-8),(22,16),(-26,-8),(10,0)]⟩ := by
  change (boundaryReinsertionRun ⟨2,[(1,0)]⟩ roots).output=_
  decide

private theorem half_polynomial : generalFloorInput (gaussianDyadicDecode (gaussianArrayInput halfInput))=
    C (1/2:ℂ) := by
  apply Polynomial.funext
  intro z
  simp [generalFloorInput,Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval,
    gaussianDyadicDecode,gaussianArrayInput,halfInput,Vector.getElem_ofFn]
  apply Complex.ext <;> norm_num

private theorem roots_positive : ∀ r∈roots,0<r.denominator := by
  intro r hr
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl <;> decide

private theorem first_value : gaussianPointValue firstRoot=1 := by
  apply Complex.ext <;> norm_num [gaussianPointValue,firstRoot]
private theorem duplicate_value : gaussianPointValue duplicateRoot=1 := by
  apply Complex.ext <;> norm_num [gaussianPointValue,duplicateRoot]
private theorem nonaxis_not_one : gaussianPointValue nonaxisRoot≠1 := by
  intro h
  have hi := congrArg Complex.im h
  norm_num [gaussianPointValue,nonaxisRoot] at hi

-- Exact multiplicity, not merely a small value at the approximate boundary root.
example : (boundaryReinsertionPolynomial (boundaryReinsertionOutput halfInput roots).output).rootMultiplicity 1=2 := by
  have h := (boundary_reinsertion_root_certificate 0 halfInput roots roots_positive).2.2 1
    (by rw [half_polynomial,eval_C]; norm_num)
  rw [h]
  classical
  simp [boundaryRootCount,roots,first_value,duplicate_value,nonaxis_not_one]

example : (boundaryReinsertionPolynomial (boundaryReinsertionOutput halfInput roots).output).eval
    (gaussianPointValue nonaxisRoot)=0 :=
  (boundary_reinsertion_root_certificate 0 halfInput roots roots_positive).1 nonaxisRoot (by simp [roots])

-- Empty packets/lists are real total-program cases, not assumptions removed from a contract.
example (a : BoundaryReinsertionPacket) : boundaryReinsertionRun a []=⟨a,0,0⟩ := rfl
example : (boundaryReinsertionRun ⟨1,[]⟩ [firstRoot,duplicateRoot]).output=⟨2,[(0,0),(0,0)]⟩ := by decide
example : (boundaryReinsertionRun ⟨0,[(1,0)]⟩ roots).output.denominator=0 := by decide

-- A genuinely changed root list consumes the separation-free perturbation bound.
example (z : ℂ) (hz : ‖z‖=1) :
    |‖(boundaryRootProduct [1,-1]).eval z‖^2-‖(boundaryRootProduct [1,1]).eval z‖^2|≤32 := by
  have h := (boundary_reinsertion_perturbation_certificate [1,1] [1,-1] rfl
    (by simp) (by simp) z hz).2
  norm_num [boundaryRootDistance] at h
  exact h

private def minusRoot : GaussianIntegerFraction := ⟨(-1,0),1⟩
private theorem minus_value : gaussianPointValue minusRoot=-1 := by
  apply Complex.ext <;> norm_num [gaussianPointValue,minusRoot]
private noncomputable def saturatedInput : Polynomial ℂ := C (1/2)*(1+X^2)

-- A nonconstant saturated original polynomial, with two distinct boundary
-- roots, consumes the full actual-output residual and Gram theorem.
example (z : ℂ) (hz : ‖z‖=1) :
    let Q := boundaryReinsertionPolynomial (boundaryReinsertionOutput halfInput [firstRoot,minusRoot]).output
    circleResidual saturatedInput Q z≤0 ∧
    ‖(circleCompletion saturatedInput Q z)ᴴ*circleCompletion saturatedInput Q z-1‖≤0 := by
  have hdef : ∀ w : ℂ, ‖w‖=1 → ‖saturatedInput.eval w‖^2+
      ‖(boundaryRootProduct [1,-1]).eval w‖^2*(1/4:ℝ)=1 := by
    intro w hw
    have hP : saturatedInput.eval w=(1+w^2)/2 := by simp [saturatedInput]; ring
    have hB : (boundaryRootProduct [1,-1]).eval w=w^2-1 := by simp [boundaryRootProduct]; ring
    have hpar := parallelogram_law_with_norm ℂ (1:ℂ) (w^2)
    simp only [norm_one,norm_pow,hw,one_pow] at hpar
    rw [hP,hB,norm_div,norm_sub_rev (w^2) 1]
    norm_num
    nlinarith only [hpar]
  have h := boundary_reinsertion_residual_certificate 0 saturatedInput halfInput
    [1,-1] [firstRoot,minusRoot] (fun _ => 1/4) (1/4) 0 rfl (by simp)
    (by intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl|rfl
        · exact ⟨by decide,by rw [first_value,norm_one]⟩
        · exact ⟨by decide,by rw [minus_value,norm_neg,norm_one]⟩)
    (by norm_num) (by norm_num) hdef (by intro _ _; norm_num)
    (by intro _ _; rw [half_polynomial,eval_C]; norm_num) z hz
  norm_num [boundaryRootDistance,first_value,minus_value] at h
  exact ⟨h.1,by rw [h.2,norm_zero]⟩

end Qatlib.Tests.QSPBoundaryReinsertionRegression
