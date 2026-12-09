import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicPiScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWDyadicSourceModel
set_option backward.isDefEq.respectTransparency false
/-! Integer-only arctangent generation. Three rational branches reduce the
series argument to [-1/2,1/2]. Pi comes from the existing finite Machin program.
Only the last binary division rounds. No real inverse or arctangent executes.
The common-denominator Taylor implementation is not a fixed-word algorithm;
its complete bit fees and physical gate compilation remain separate. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Exact integer accumulation of the first n odd Taylor terms. -/
def rhwAtanSeries (a : ℤ) (D : ℕ) : ℕ → GaussianLogFraction
  | 0 => ⟨0,1⟩
  | n+1 =>
    let r := rhwAtanSeries a D n
    let E := D^(2*n+1)*(2*n+1)
    let v := (-1:ℤ)^n*a^(2*n+1)
    ⟨r.numerator*(E:ℤ)+v*(r.denominator:ℤ),r.denominator*E⟩

structure RHWAtanReduction where
  numerator : ℤ
  denominator : ℕ
  quarters : ℕ
  direction : ℤ
  deriving Repr, DecidableEq

/-- Nonnegative magnitude, with exact integer comparisons at both boundaries. -/
def rhwAtanReduce (M D : ℕ) : RHWAtanReduction :=
  if 2*M≤D then ⟨M,D,0,1⟩
  else if M≤2*D then ⟨(M:ℤ)-(D:ℤ),M+D,1,1⟩
  else ⟨D,M,2,-1⟩

/-- The actual series and finite pi supply the signed rational angle. -/
def rhwAtanRaw (a : ℤ) (D s : ℕ) : GaussianLogFraction :=
  let r := rhwAtanReduce a.natAbs D
  let t := rhwAtanSeries r.numerator r.denominator (s+3)
  let p := (gaussianScanPi (s+3)).value.value
  let n := (r.quarters:ℤ)*p.numerator*(t.denominator:ℤ)+
    4*(p.denominator:ℤ)*r.direction*t.numerator
  ⟨if a<0 then -n else n,4*p.denominator*t.denominator⟩

structure RHWFiniteAngle where
  precision : ℕ
  numerator : ℤ
  deriving Repr, DecidableEq

noncomputable def rhwFiniteAngleValue (r : RHWFiniteAngle) : ℝ :=
  (r.numerator:ℝ)/(2:ℝ)^r.precision

/-- The finite angle word is computed, not an encoding of an oracle atan. -/
def rhwFiniteAtanRun (a : ℤ) (D s : ℕ) : RHWFiniteAngle :=
  let r := rhwAtanRaw a D s
  let b := s+2
  ⟨b,(gaussianScanIntDiv (r.numerator*(2:ℤ)^b) r.denominator).value⟩

/-- Convert the already computed numerical first/second words once each. -/
def rhwFiniteAtanArray {n : ℕ} (s : ℕ) (xs : Vector RHWDyadicPhaseWords n) : Vector RHWFiniteAngle n :=
  xs.map (fun x => rhwFiniteAtanRun x.second x.first.toNat s)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
