import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryReinsertionCanonical
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false
namespace Qatlib.Tests.QSPBoundaryReinsertionCanonicalRegression
open Polynomial QuantumAlgorithmResearch.QSPZeroMarginDeflation

example : ∀ (d u : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  ∃ Q : Polynomial ℂ,
    strictRootSafeFactorSpec d (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))) Q ∧
    ∀ (t : ℕ) (rs : List GaussianIntegerFraction),
    (∀ r∈rs,0<r.denominator ∧ ‖gaussianPointValue r‖=1) →
    let out := boundaryCanonicalReinsertion d u t input rs
    let F := boundaryReinsertionPolynomial out.reinsertion.output
    let B := boundaryRootProduct (rs.map gaussianPointValue)
    out.target.value=t+rs.length ∧ out.factor=strictRootSafeRun d u (t+rs.length) input ∧
    out.reinsertion=boundaryReinsertionOutput out.factor.previous.output rs ∧
    0<out.reinsertion.output.denominator ∧ F.natDegree≤d+rs.length ∧
    (∀ z : ℂ, ‖z‖≤1 →
      ‖F.eval z-(B*Q).eval z‖≤1/(2:ℝ)^(t+strictRootSafeGuard u+2) ∧
      F.rootMultiplicity z=boundaryRootCount rs z ∧
      (F.eval z=0 ↔ z∈rs.map gaussianPointValue))
 := boundary_canonical_reinsertion_certificate
#print axioms boundary_canonical_reinsertion_certificate

private def quarterInput : GaussianDyadicArray 1 := ⟨2,Vector.ofFn (fun _ => (1,0))⟩
private theorem quarter_decode : gaussianDyadicDecode (gaussianArrayInput quarterInput) = fun _ => (1:ℂ)/4 := by
  funext i
  apply Complex.ext <;> norm_num [gaussianDyadicDecode,gaussianArrayInput,quarterInput,Vector.getElem_ofFn]
private theorem quarter_promise : ∀ z : ℂ, ‖z‖=1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput quarterInput))).eval z‖≤1-1/(2:ℝ)^1 := by
  intro z hz
  rw [quarter_decode]
  have hv : (generalFloorInput (fun _ : Fin 2 => (1:ℂ)/4)).eval z=(1+z)/4 := by
    simp [generalFloorInput,Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval,Fin.sum_univ_succ]
    ring
  rw [hv,norm_div]
  have hn := norm_add_le (1:ℂ) z
  simp only [norm_one,hz] at hn
  norm_num
  linarith

private def firstRoot : GaussianIntegerFraction := ⟨(1,0),1⟩
private def duplicateRoot : GaussianIntegerFraction := ⟨(2,0),2⟩
private def nonaxisRoot : GaussianIntegerFraction := ⟨(3,4),5⟩
private def roots : List GaussianIntegerFraction := [firstRoot,duplicateRoot,nonaxisRoot]

private theorem first_value : gaussianPointValue firstRoot=1 := by
  apply Complex.ext <;> norm_num [gaussianPointValue,firstRoot]
private theorem duplicate_value : gaussianPointValue duplicateRoot=1 := by
  apply Complex.ext <;> norm_num [gaussianPointValue,duplicateRoot]
private theorem nonaxis_not_one : gaussianPointValue nonaxisRoot≠1 := by
  intro h
  have hi := congrArg Complex.im h
  norm_num [gaussianPointValue,nonaxisRoot] at hi
private theorem nonaxis_norm : ‖gaussianPointValue nonaxisRoot‖=1 := by
  have h : Complex.normSq (gaussianPointValue nonaxisRoot)=1 := by
    norm_num [gaussianPointValue,nonaxisRoot,Complex.normSq_apply,Complex.add_re,
      Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im]
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (gaussianPointValue nonaxisRoot)]
private theorem roots_domain : ∀ r∈roots,0<r.denominator ∧ ‖gaussianPointValue r‖=1 := by
  intro r hr
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · exact ⟨by decide,by rw [first_value,norm_one]⟩
  · exact ⟨by decide,by rw [duplicate_value,norm_one]⟩
  · exact ⟨by decide,nonaxis_norm⟩
private theorem count_one : boundaryRootCount roots 1=2 := by
  classical
  simp [boundaryRootCount,roots,first_value,duplicate_value,nonaxis_not_one]

-- A nonconstant original input supplies the actual R95 coefficients. One
-- reference factor is shared by every requested precision and every disk point.
example : ∃ Q : Polynomial ℂ,
    strictRootSafeFactorSpec 1 (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput quarterInput))) Q ∧
    ∀ t : ℕ,
      let r := boundaryCanonicalReinsertion 1 1 t quarterInput roots
      let F := boundaryReinsertionPolynomial r.reinsertion.output
      F.rootMultiplicity 1=2 ∧ F.eval 0≠0 ∧
      (∀ z : ℂ, ‖z‖≤1 →
        ‖F.eval z-(boundaryRootProduct (roots.map gaussianPointValue)*Q).eval z‖≤
          1/(2:ℝ)^(t+strictRootSafeGuard 1+2)) := by
  obtain ⟨Q,hs,hall⟩ := boundary_canonical_reinsertion_certificate 1 1 quarterInput (by decide) quarter_promise
  refine ⟨Q,hs,fun t => ?_⟩
  have h := (hall t roots roots_domain).2.2.2.2.2
  refine ⟨(h 1 (by simp)).2.1.trans count_one,?_,fun z hz => (h z hz).1⟩
  intro hzero
  have hmem := (h 0 (by simp)).2.2.mp hzero
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hmem
  have hunit := (roots_domain r hr).2
  rw [he,norm_zero] at hunit
  norm_num at hunit

-- A supplied root count, not an unknown exact factor, drives the target guard.
example (d u t : ℕ) (input : GaussianDyadicArray d) (rs : List GaussianIntegerFraction) :
    (boundaryCanonicalReinsertion d u t input rs).target.value=t+rs.length := rfl

end Qatlib.Tests.QSPBoundaryReinsertionCanonicalRegression
