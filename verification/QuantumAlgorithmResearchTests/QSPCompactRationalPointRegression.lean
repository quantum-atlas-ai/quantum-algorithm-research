import QuantumAlgorithmResearch.QSPZeroMarginDeflation.CompactRationalPointBatch
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPCompactRationalPointRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

example : ∀ (d W : ℕ) (a : GaussianDyadicArray d) (z : GaussianIntegerFraction),
  1≤W → z.denominator.size≤W → GaussianScalarBits z.numerator W →
  (∀ i : Fin (d+1), GaussianScalarBits a.coefficients[i.val] W) →
  let r := gaussianPointArrayEval d a z
  r.value.denominator.size≤a.precision+(d+1)*W+2 ∧
  GaussianScalarBits r.value.numerator ((d+2)*(W+2)) ∧
  r.charge≤(2:ℕ)^26*(d+2)^3*(a.precision+W+8)^2 := gaussian_point_array_resources
#print axioms gaussian_point_array_resources

example : ∀ (b W : ℕ) (x y : GaussianIntegerFraction),
  1≤W → x.denominator.size≤W → y.denominator.size≤W →
  GaussianScalarBits x.numerator W → GaussianScalarBits y.numerator W →
  let r := gaussianPointDivide b x y
  r.divisor.size≤3*W+2 ∧ GaussianScalarBits r.value (b+3*W+4) ∧
  r.charge≤(2:ℕ)^26*(b+W+8)^2 := gaussian_point_divide_resources
#print axioms gaussian_point_divide_resources

example : ∀ (d u t : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  let p := compactRationalPointPrepare d u t input
  let b := t+strictRootSafeGuard u+(d+1).size+6
  let A := compactRationalPointA d u t
  let k := strictGramUniformGrid d u (t+2+strictRootSafeGuard u+strictRootSafeGuard u+2)
  p.original=strictRationalPointPrepare d u t input ∧ p.source.value.precision=b ∧
  (∀ i : Fin (d+1), GaussianScalarBits p.source.value.coefficients[i.val] (b+1)) ∧
  (∀ z : ℂ, ‖z‖≤1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput p.source.value))).eval z-
      (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤
        1/(2:ℝ)^(t+strictRootSafeGuard u+5)) ∧
  p.charge≤(2:ℕ)^136*((gaussianArrayPayload input)^2+2^k*A^7) := compact_rational_point_prepare_certificate
#print axioms compact_rational_point_prepare_certificate

example : ∀ (d u : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  let P := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  ∃ Q : Polynomial ℂ, strictRootSafeFactorSpec d P Q ∧
  ∀ (t : ℕ) (z : GaussianIntegerFraction), 0<z.denominator → ‖gaussianPointValue z‖≤1 →
    let p := compactRationalPointPrepare d u t input
    let r := compactRationalPointQuery p z
    0<r.quotient.divisor ∧
    ‖gaussianScalarDecode p.original.precision r.quotient.value-P.eval (gaussianPointValue z)/Q.eval (gaussianPointValue z)‖≤1/(2:ℝ)^t ∧
    GaussianScalarBits r.quotient.value (t+strictRootSafeGuard u+8) := compact_rational_point_common_factor
#print axioms compact_rational_point_common_factor

example : ∀ (d u t : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  ∀ z : GaussianIntegerFraction,
    (compactRationalPointQuery (compactRationalPointPrepare d u t input) z).charge≤
      (2:ℕ)^60*(d+2)^3*(compactRationalPointA d u t+gaussianPointWords z+16)^2 := compact_rational_point_query_resources
#print axioms compact_rational_point_query_resources

example : ∀ (d u : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  let P := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  ∃ Q : Polynomial ℂ, strictRootSafeFactorSpec d P Q ∧
  ∀ (t : ℕ) (points : List GaussianIntegerFraction),
    (∀ z∈points,0<z.denominator ∧ ‖gaussianPointValue z‖≤1) →
    let r := compactRationalPointBatch d u t input points
    let A := compactRationalPointA d u t
    let k := strictGramUniformGrid d u (t+2+strictRootSafeGuard u+strictRootSafeGuard u+2)
    r.results.length=points.length ∧
    List.Forall₂ (fun z v => 0<v.quotient.divisor ∧
      ‖gaussianScalarDecode r.prepared.original.precision v.quotient.value-P.eval (gaussianPointValue z)/Q.eval (gaussianPointValue z)‖≤1/(2:ℝ)^t ∧
      GaussianScalarBits v.quotient.value (t+strictRootSafeGuard u+8)) points r.results ∧
    r.charge=r.prepared.charge+(r.results.map (fun v => v.charge)).sum ∧
    r.charge≤(2:ℕ)^136*((gaussianArrayPayload input)^2+2^k*A^7)+
      (2:ℕ)^60*(d+2)^3*(points.map (fun z => (A+gaussianPointWords z+16)^2)).sum := compact_rational_point_batch
#print axioms compact_rational_point_batch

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


-- Error, positive actual divisor and full encoded-input query fee share one Q and array.
example : ∃ Q : Polynomial ℂ,
    strictRootSafeFactorSpec 1 (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput quarterInput))) Q ∧
    ∀ t : ℕ,
      let p := compactRationalPointPrepare 1 1 t quarterInput
      let r := compactRationalPointQuery p circlePoint
      0<r.quotient.divisor ∧
      ‖gaussianScalarDecode p.original.precision r.quotient.value-
        (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput quarterInput))).eval (gaussianPointValue circlePoint)/
          Q.eval (gaussianPointValue circlePoint)‖≤1/(2:ℝ)^t ∧
      r.charge≤(2:ℕ)^60*3^3*(compactRationalPointA 1 1 t+gaussianPointWords circlePoint+16)^2 := by
  obtain ⟨Q,hs,hall⟩ := compact_rational_point_common_factor 1 1 quarterInput (by decide) quarter_promise
  refine ⟨Q,hs,fun t => ?_⟩
  have h := hall t circlePoint (by decide) circle_point_norm.le
  exact ⟨h.1,h.2.1,compact_rational_point_query_resources 1 1 t quarterInput (by decide) quarter_promise circlePoint⟩

-- Empty batches retain preparation; duplicates repeat queries, not preparation.
example (d u t : ℕ) (input : GaussianDyadicArray d) :
    (compactRationalPointBatch d u t input []).results=[] ∧
    (compactRationalPointBatch d u t input []).charge=(compactRationalPointPrepare d u t input).charge := by
  simp only [compactRationalPointBatch,List.map_nil,List.sum_nil,Nat.add_zero,and_self]
example (d u t : ℕ) (input : GaussianDyadicArray d) (z : GaussianIntegerFraction) :
    (compactRationalPointBatch d u t input [z,z]).results=
      [compactRationalPointQuery (compactRationalPointPrepare d u t input) z,
       compactRationalPointQuery (compactRationalPointPrepare d u t input) z] := rfl

-- The old query cost grows with the numeric exponent even on zero polynomials.
example (e : ℕ) (z : GaussianIntegerFraction) :
    e≤(gaussianPointArrayEval 1 ⟨e,Vector.ofFn (fun _ => (0,0))⟩ z).charge :=
  gaussian_point_array_precision_cost 1 ⟨e,Vector.ofFn (fun _ => (0,0))⟩ z

-- Large compressed exponent: execute only the genuinely short source branch,
-- not a gigantic FFT or power-of-two denominator. Signed rounding remains correct.
private def hugeInput : GaussianDyadicArray 1 :=
  ⟨1000000,Vector.ofFn (fun i => if i.val=0 then (-1,1) else (1,-1))⟩

/-- The negative unit uses the actual short branch at the original precision. -/
private theorem huge_source_negative :
    gaussianBinarySourceScalar 1000000 10 (-1) = ⟨-1,298⟩ := by
  have he : ¬ (1000000 : ℕ) ≤ 10 := by decide
  have hs : (-1 : ℤ).natAbs.size ≤ 1000000-10 := by decide
  rw [gaussianBinarySourceScalar,ite_eq_right he,ite_eq_left hs]
  rfl

/-- The positive unit uses the same actual short branch and fee. -/
private theorem huge_source_positive :
    gaussianBinarySourceScalar 1000000 10 1 = ⟨0,298⟩ := by
  have he : ¬ (1000000 : ℕ) ≤ 10 := by decide
  have hs : (1 : ℤ).natAbs.size ≤ 1000000-10 := by decide
  rw [gaussianBinarySourceScalar,ite_eq_right he,ite_eq_left hs]
  rfl

example : (gaussianBinarySourceArray 1 10 hugeInput).values=
    Vector.ofFn (fun i : Fin 2 => if i.val=0 then (-1,0) else (0,-1)) := by
  apply Vector.ext
  intro i hi
  have hc : i=0 ∨ i=1 := by omega
  rcases hc with rfl|rfl <;>
    norm_num [gaussianBinarySourceArray,hugeInput,Vector.getElem_map,Vector.getElem_ofFn,
      huge_source_negative,huge_source_positive]
example : (gaussianBinarySourceArray 1 10 hugeInput).charge≤4096 := by
  norm_num [gaussianBinarySourceArray,hugeInput,Vector.getElem_map,Vector.getElem_ofFn,
    Fin.sum_univ_succ,huge_source_negative,huge_source_positive,
    show Nat.size 1000000 = 20 by decide,show Nat.size 10 = 4 by decide,
    show Nat.size 2 = 2 by decide]
example : hugeInput.precision>100*gaussianArrayPayload hugeInput := by decide
example : (compactRationalPointPrecision 1 1 0).value=9 := by decide
example (b W : ℕ) :
    (gaussianPointDivide b ⟨(0,0),0⟩ ⟨(0,0),0⟩).divisor.size≤3*(W+1)+2 :=
  (gaussian_point_divide_resources b (W+1) ⟨(0,0),0⟩ ⟨(0,0),0⟩
    (by omega) (by simp) (by simp) (by simp [GaussianScalarBits]) (by simp [GaussianScalarBits])).1
end Qatlib.Tests.QSPCompactRationalPointRegression
