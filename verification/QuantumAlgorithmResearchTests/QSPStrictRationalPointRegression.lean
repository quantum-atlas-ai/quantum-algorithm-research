import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRationalPointBatch
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPStrictRationalPointRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation


example : ∀ (d u t : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  let p := strictRationalPointPrepare d u t input
  p.precision=t+3 ∧ p.builder=strictRationalRatioRun d u (t+2) input ∧
  ∀ z : GaussianIntegerFraction, 0<z.denominator → ‖gaussianPointValue z‖≤1 →
    let r := strictRationalPointQuery p z
    0<r.quotient.divisor ∧
    ‖gaussianScalarDecode p.precision r.quotient.value-
      (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval (gaussianPointValue z)/
      (strictRationalRatioPolynomial d u (t+2) input).eval (gaussianPointValue z)‖≤2/(2:ℝ)^(t+3)
 := strict_rational_point_prepared
#print axioms strict_rational_point_prepared

example : ∀ (d u : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  let P := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  ∃ Q : Polynomial ℂ, strictRootSafeFactorSpec d P Q ∧
    ∀ (t : ℕ) (z : GaussianIntegerFraction), 0<z.denominator → ‖gaussianPointValue z‖≤1 →
    let p := strictRationalPointPrepare d u t input
    let r := strictRationalPointQuery p z
    ‖gaussianScalarDecode p.precision r.quotient.value-P.eval (gaussianPointValue z)/Q.eval (gaussianPointValue z)‖≤1/(2:ℝ)^t ∧
    GaussianScalarBits r.quotient.value (t+strictRootSafeGuard u+8)
 := strict_rational_point_common_factor
#print axioms strict_rational_point_common_factor

example : ∀ (d u : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  let P := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  ∃ Q : Polynomial ℂ, strictRootSafeFactorSpec d P Q ∧
    ∀ (t : ℕ) (points : List GaussianIntegerFraction),
    (∀ z∈points, 0<z.denominator ∧ ‖gaussianPointValue z‖≤1) →
    let r := strictRationalPointBatch d u t input points
    r.results.length=points.length ∧
    List.Forall₂ (fun z v => 0<v.quotient.divisor ∧
      ‖gaussianScalarDecode r.prepared.precision v.quotient.value-
        P.eval (gaussianPointValue z)/Q.eval (gaussianPointValue z)‖≤1/(2:ℝ)^t) points r.results ∧
    r.charge=r.prepared.charge+(r.results.map (fun v => v.charge)).sum
 := strict_rational_point_batch
#print axioms strict_rational_point_batch

private def quarterInput : GaussianDyadicArray 1 := ⟨2,Vector.ofFn (fun _ => (1,0))⟩
private theorem quarter_decode : gaussianDyadicDecode (gaussianArrayInput quarterInput) = fun _ => (1:ℂ)/4 := by
  funext i
  apply Complex.ext <;> norm_num [gaussianDyadicDecode,gaussianArrayInput,quarterInput,Vector.getElem_ofFn]
private theorem quarter_promise : ∀ z : ℂ, ‖z‖=1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput quarterInput))).eval z‖ ≤ 1-1/(2:ℝ)^1 := by
  intro z hz
  rw [quarter_decode]
  have hv : (generalFloorInput (fun _ : Fin 2 => (1:ℂ)/4)).eval z = (1+z)/4 := by
    simp [generalFloorInput,Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval,Fin.sum_univ_succ]
    ring
  rw [hv,norm_div]
  have hn := norm_add_le (1:ℂ) z
  simp only [norm_one,hz] at hn
  norm_num
  linarith

private def circlePoint : GaussianIntegerFraction := ⟨(3,4),5⟩
private theorem circle_point_norm : ‖gaussianPointValue circlePoint‖=1 := by
  have h : Complex.normSq (gaussianPointValue circlePoint)=1 := by
    norm_num [gaussianPointValue,circlePoint,Complex.normSq_apply,Complex.add_re,
      Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im]
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (gaussianPointValue circlePoint)]

-- Nonconstant original input, non-axis circle point, one Q before both precisions.
example : ∃ Q : Polynomial ℂ,
    strictRootSafeFactorSpec 1 (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput quarterInput))) Q ∧
    ∀ t : ℕ,
      let p := strictRationalPointPrepare 1 1 t quarterInput
      let r := strictRationalPointQuery p circlePoint
      0<r.quotient.divisor ∧
      ‖gaussianScalarDecode p.precision r.quotient.value-
        (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput quarterInput))).eval (gaussianPointValue circlePoint)/
          Q.eval (gaussianPointValue circlePoint)‖≤1/(2:ℝ)^t ∧
      GaussianScalarBits r.quotient.value (t+9) := by
  obtain ⟨Q,hs,hall⟩ := strict_rational_point_common_factor 1 1 quarterInput (by decide) quarter_promise
  refine ⟨Q,hs,fun t => ?_⟩
  have h := hall t circlePoint (by decide) circle_point_norm.le
  refine ⟨((strict_rational_point_prepared 1 1 t quarterInput (by decide) quarter_promise).2.2
    circlePoint (by decide) circle_point_norm.le).1,h.1,?_⟩
  simpa only [strictRootSafeGuard,show (1+1:ℕ)/2=1 by decide,Nat.add_assoc] using h.2

-- A duplicate point is a second finite query, not a second coefficient preparation.
example : ∃ Q : Polynomial ℂ, ∀ t : ℕ,
    let r := strictRationalPointBatch 1 1 t quarterInput [circlePoint,circlePoint]
    r.results.length=2 ∧
    List.Forall₂ (fun z v => 0<v.quotient.divisor ∧
      ‖gaussianScalarDecode r.prepared.precision v.quotient.value-
        (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput quarterInput))).eval (gaussianPointValue z)/
          Q.eval (gaussianPointValue z)‖≤1/(2:ℝ)^t) [circlePoint,circlePoint] r.results ∧
    r.charge=r.prepared.charge+(r.results.map (fun v => v.charge)).sum := by
  obtain ⟨Q,_,hall⟩ := strict_rational_point_batch 1 1 quarterInput (by decide) quarter_promise
  refine ⟨Q,fun t => ?_⟩
  have hp : ∀ z∈[circlePoint,circlePoint], 0<z.denominator ∧ ‖gaussianPointValue z‖≤1 := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hz
    subst z
    exact ⟨by decide,circle_point_norm.le⟩
  exact hall t _ hp

-- The empty batch has no query fee and keeps the same prepared coefficient array.
example (d u t : ℕ) (input : GaussianDyadicArray d) :
    (strictRationalPointBatch d u t input []).results=[] ∧
    (strictRationalPointBatch d u t input []).charge=(strictRationalPointPrepare d u t input).charge := by
  simp only [strictRationalPointBatch,List.map_nil,List.sum_nil,Nat.add_zero,and_self]
example (d u t : ℕ) (input : GaussianDyadicArray d) (z : GaussianIntegerFraction) :
    (strictRationalPointBatch d u t input [z,z]).results=
      [strictRationalPointQuery (strictRationalPointPrepare d u t input) z,
       strictRationalPointQuery (strictRationalPointPrepare d u t input) z] := rfl

-- Total definitions at invalid rational points do not satisfy the positivity premise.
example : (0:ℕ)<(⟨(1,1),0⟩ : GaussianIntegerFraction).denominator → False := by change (0:ℕ)<0 → False; omega
example (d u t : ℕ) (input : GaussianDyadicArray d) :
    (strictRationalPointPrepare d u t input).precision=t+3 := rfl
end Qatlib.Tests.QSPStrictRationalPointRegression
