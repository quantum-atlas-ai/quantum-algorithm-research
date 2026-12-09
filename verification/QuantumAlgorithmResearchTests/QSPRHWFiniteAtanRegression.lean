import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFiniteAtanEndpoint
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
set_option autoImplicit false
namespace Qatlib.Tests.QSPRHWFiniteAtanRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Matrix.Norms.L2Operator

example : ∀ (a : ℤ) (D n : ℕ), 0<D →
  let r := rhwAtanSeries a D n
  0<r.denominator ∧ (r.numerator:ℚ)/r.denominator=atanRatSeries ((a:ℚ)/D) n := rhw_finite_atan_series_certificate
#print axioms rhw_finite_atan_series_certificate

example : ∀ (M D : ℕ), 0<D →
  let r := rhwAtanReduce M D
  0<r.denominator ∧ |(r.numerator:ℝ)/r.denominator|≤1/2 ∧
    Real.arctan ((M:ℝ)/D)=(r.quarters:ℝ)*Real.pi/4+
      (r.direction:ℝ)*Real.arctan ((r.numerator:ℝ)/r.denominator) := rhw_finite_atan_reduction_certificate
#print axioms rhw_finite_atan_reduction_certificate

example : ∀ (a : ℤ) (D s : ℕ), 0<D →
  let r := rhwAtanRaw a D s
  0<r.denominator ∧
    |(r.numerator:ℝ)/r.denominator-Real.arctan ((a:ℝ)/D)|≤1/(2:ℝ)^(s+1) := rhw_finite_atan_raw_certificate
#print axioms rhw_finite_atan_raw_certificate

example : ∀ (a : ℤ) (D s : ℕ), 0<D →
  let r := rhwFiniteAtanRun a D s
  r.precision=s+2 ∧ |rhwFiniteAngleValue r-Real.arctan ((a:ℝ)/D)|≤1/(2:ℝ)^s ∧
    r.numerator.natAbs.size ≤ s + 5 := rhw_finite_atan_certificate
#print axioms rhw_finite_atan_certificate

example : ∀ (n s : ℕ) (xs : Vector RHWDyadicPhaseWords n),
  (∀ i : Fin n, 0<(xs[i.val]'(i.isLt)).first) →
  let out := rhwFiniteAtanArray s xs
  ∀ i : Fin n,
    out[i.val]=rhwFiniteAtanRun (xs[i.val]'(i.isLt)).second (xs[i.val]'(i.isLt)).first.toNat s ∧
    (out[i.val]'(i.isLt)).precision=s+2 ∧
    |rhwFiniteAngleValue (out[i.val]'(i.isLt))-rhwDyadicWordAngle (xs[i.val]'(i.isLt))|≤1/(2:ℝ)^s ∧
    (out[i.val]'(i.isLt)).numerator.natAbs.size ≤ s + 5 := rhw_finite_atan_array_certificate
#print axioms rhw_finite_atan_array_certificate

-- All three branches, their exact threshold conventions, and zero.
example : rhwAtanReduce 0 1=⟨0,1,0,1⟩ := rfl
example : rhwAtanReduce 1 2=⟨1,2,0,1⟩ := rfl
example : rhwAtanReduce 1 1=⟨0,2,1,1⟩ := rfl
example : rhwAtanReduce 2 1=⟨1,3,1,1⟩ := rfl
example : rhwAtanReduce 3 1=⟨1,3,2,-1⟩ := rfl
example : rhwAtanReduce 1000000 1=⟨1,1000000,2,-1⟩ := rfl

-- Exact integer Taylor accumulation, including negative powers.
example : (rhwAtanSeries 1 2 2).numerator=22 ∧ (rhwAtanSeries 1 2 2).denominator=48 := by decide
example : (rhwAtanSeries (-1) 2 2).numerator= -22 ∧ (rhwAtanSeries (-1) 2 2).denominator=48 := by decide
example : (rhwAtanSeries 7 9 0).numerator=0 ∧ (rhwAtanSeries 7 9 0).denominator=1 := ⟨rfl,rfl⟩

-- Negative and reciprocal branches at every requested output precision.
example (s : ℕ) :
    |rhwFiniteAngleValue (rhwFiniteAtanRun (-300) 1 s)-Real.arctan (-300)|≤1/(2:ℝ)^s ∧
    (rhwFiniteAtanRun (-300) 1 s).numerator.natAbs.size ≤ s + 5 := by
  have h := rhw_finite_atan_certificate (-300) 1 s (by decide)
  simpa only [Int.cast_neg,Int.cast_ofNat,Nat.cast_one,div_one] using h.2

private def computedPairs : Vector RHWDyadicPhaseWords 2 :=
  #v[⟨7,102,51,250⟩,⟨7,102,-52,250⟩]
example (s : ℕ) : ∀ i : Fin 2,
    let r := (rhwFiniteAtanArray s computedPairs)[i.val]
    r.precision=s+2 ∧
    |rhwFiniteAngleValue r-rhwDyadicWordAngle (computedPairs[i.val]'(i.isLt))|≤1/(2:ℝ)^s ∧
    r.numerator.natAbs.size ≤ s + 5 := by
  have hp (i : Fin 2) : 0<(computedPairs[i.val]'(i.isLt)).first := by
    fin_cases i <;> decide
  intro i
  exact (rhw_finite_atan_array_certificate 2 s computedPairs hp i).2

example : rhwFiniteAtanArray 4 (#v[] : Vector RHWDyadicPhaseWords 0)=#v[] := by
  apply Vector.ext
  intro i hi
  omega
end Qatlib.Tests.QSPRHWFiniteAtanRegression
