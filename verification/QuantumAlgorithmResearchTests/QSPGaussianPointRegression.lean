import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianPointBounds
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianPointDivision
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPGaussianPointRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

example : ∀ (n : ℕ) (c : Fin n → GaussianDyadicScalar) (z : GaussianDyadicScalar) (D : ℕ),
  0<D → let r := gaussianPointHorner z D (List.ofFn c)
  r.value.denominator = D^n ∧
  gaussianPointValue r.value = ∑ i : Fin n,
    gaussianScalarDecode 0 (c i) * (gaussianPointValue ⟨z,D⟩)^i.val
 := gaussian_point_horner_correct
#print axioms gaussian_point_horner_correct

example : ∀ (cs : List GaussianDyadicScalar) (z : GaussianDyadicScalar) (D W : ℕ),
  1≤W → D.size≤W → GaussianScalarBits z W →
  (∀ c∈cs, GaussianScalarBits c W) →
  let r := gaussianPointHorner z D cs
  r.value.denominator.size ≤ cs.length*W+1 ∧
  GaussianScalarBits r.value.numerator ((cs.length+1)*(W+2)) ∧
  r.charge ≤ 1048576*(cs.length+1)^3*(W+2)^2
 := gaussian_point_horner_cost
#print axioms gaussian_point_horner_cost

example : ∀ (d : ℕ) (a : GaussianDyadicArray d) (z : GaussianIntegerFraction),
  0<z.denominator → let r := gaussianPointArrayEval d a z
  r.value.denominator = 2^a.precision*z.denominator^(d+1) ∧
  0<r.value.denominator ∧
  gaussianPointValue r.value =
    (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))).eval (gaussianPointValue z)
 := gaussian_point_array_correct
#print axioms gaussian_point_array_correct

example : ∀ (b : ℕ) (x y : GaussianIntegerFraction),
  0<x.denominator → 0<y.denominator → gaussianPointValue y≠0 →
  let r := gaussianPointDivide b x y
  0<r.divisor ∧
  ‖gaussianScalarDecode b r.value-gaussianPointValue x/gaussianPointValue y‖ ≤ 2/(2:ℝ)^b
 := gaussian_point_divide_correct
#print axioms gaussian_point_divide_correct

-- Non-axis rational circle points and signed complex numerators execute.
example : (gaussianPointHorner (3,4) 5 [(1,0),(1,0)]).value.numerator=(40,20) := by decide
example : (gaussianPointHorner (3,4) 5 [(1,0),(1,0)]).value.denominator=25 := by decide
example : (gaussianPointArrayEval 1 ⟨2,Vector.ofFn (fun _ => (1,0))⟩ ⟨(3,4),5⟩).value.denominator=100 := by decide
example : (gaussianPointDivide 6 ⟨(7,-2),8⟩ ⟨(3,4),5⟩).value=(20,-55) := by decide
example : (gaussianPointDivide 6 ⟨(7,-2),8⟩ ⟨(0,0),5⟩).divisor=0 := by decide
example : (gaussianPointDivide 6 ⟨(7,-2),8⟩ ⟨(0,0),5⟩).value=(0,0) := by decide
example : (gaussianPointHorner (3,-4) 0 []).value.denominator=1 := rfl
example : (gaussianPointHorner (3,-4) 0 []).value.numerator=(0,0) := rfl
example : (gaussianPointHorner (3,-4) 5 [(-1,2),(0,-1)]).value.numerator=(-45,35) := by decide
end Qatlib.Tests.QSPGaussianPointRegression
