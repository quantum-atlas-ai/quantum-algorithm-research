import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWHankelBounds
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedArithmetic
set_option backward.isDefEq.respectTransparency false
/-! Executable fraction-free stationary iteration for the SAME real Hankel
system. Only finite integer arrays, sums, products and final binary division
execute. Exact rational states grow with the iteration count; this is NOT a
fixed-word-length iteration or a fast/optimal solver. Real decoders, the old
solution and arctangent occur only in mathematical observations. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

abbrev RHWDyadicWords (d k : ℕ) := Vector ℤ (d-k+1) × Vector ℤ (d-k+1)

def rhwDyadicPack (d k : ℕ) (v : RHWHankelIndex d k → ℤ) : RHWDyadicWords d k :=
  (Vector.ofFn (fun i => v (Sum.inl i)),Vector.ofFn (fun i => v (Sum.inr i)))

def rhwDyadicWord {d k : ℕ} (v : RHWDyadicWords d k) : RHWHankelIndex d k → ℤ :=
  Sum.elim (fun i => v.1[i.val]) (fun i => v.2[i.val])

noncomputable def rhwDyadicDecode {d k : ℕ} (D : ℕ) (v : RHWDyadicWords d k) : RHWHankelSpace d k :=
  WithLp.toLp 2 (fun i => (rhwDyadicWord v i:ℝ)/(D:ℝ))

noncomputable def rhwDyadicCoefficients {d : ℕ} (a : GaussianDyadicArray d) : Fin (d+1) → ℝ :=
  fun i => (a.coefficients[i.val].2:ℝ)/(2:ℝ)^a.precision

def rhwDyadicHankel (d k : ℕ) (a : GaussianDyadicArray d) :
    Matrix (Fin (d-k+1)) (Fin (d-k+1)) ℤ := fun i j =>
  if h : i.val+j.val+k≤d then a.coefficients[i.val+j.val+k].2 else 0

def rhwDyadicBlock (d k : ℕ) (a : GaussianDyadicArray d) :
    Matrix (RHWHankelIndex d k) (RHWHankelIndex d k) ℤ :=
  Matrix.fromBlocks 0 (rhwDyadicHankel d k a) (-rhwDyadicHankel d k a) 0

/-- Ceiling bounds inspect finite words; the true inverse is not an input. -/
def rhwDyadicCondition (d : ℕ) (a : GaussianDyadicArray d) : ℕ :=
  1+4*(d+1)^2*(∑ i : Fin (d+1), (a.coefficients[i.val].2.natAbs / 2^a.precision+1))

structure RHWDyadicState (d k : ℕ) where
  words : RHWDyadicWords d k
  denominator : ℕ

/-- v <- v + K^-2 (e - (I+M)v), represented without any rational reduction. -/
def rhwDyadicStep (d k : ℕ) (a : GaussianDyadicArray d) (K : ℕ)
    (x : RHWDyadicState d k) : RHWDyadicState d k :=
  let D : ℕ := 2^a.precision
  let next := fun i : RHWHankelIndex d k =>
    (((K:ℤ)^2-1)*(D:ℤ))*rhwDyadicWord x.words i -
      ∑ j, rhwDyadicBlock d k a i j*rhwDyadicWord x.words j +
      if i=Sum.inl ⟨0,by omega⟩ then (D:ℤ)*(x.denominator:ℤ) else 0
  ⟨rhwDyadicPack d k next,K^2*D*x.denominator⟩

def rhwDyadicLoop (d k : ℕ) (a : GaussianDyadicArray d) (K : ℕ) : ℕ → RHWDyadicState d k
  | 0 => ⟨rhwDyadicPack d k (fun _ => 0),1⟩
  | n+1 => rhwDyadicStep d k a K (rhwDyadicLoop d k a K n)

def rhwDyadicRound (d k p : ℕ) (x : RHWDyadicState d k) : RHWDyadicWords d k :=
  rhwDyadicPack d k (fun i =>
    (gaussianScanIntDiv ((2:ℤ)^p*rhwDyadicWord x.words i) x.denominator).value)

def rhwDyadicPrecision (d k r : ℕ) : ℕ := r+(2*(d-k+1)).size+2

def rhwDyadicIterations (d r : ℕ) (a : GaussianDyadicArray d) : ℕ :=
  2*(rhwDyadicCondition d a)^2*(r+2)

structure RHWDyadicResult (d k : ℕ) where
  condition : ℕ
  iterations : ℕ
  precision : ℕ
  exactState : RHWDyadicState d k
  words : RHWDyadicWords d k

def rhwDyadicRun (d k r : ℕ) (a : GaussianDyadicArray d) : RHWDyadicResult d k :=
  let K := rhwDyadicCondition d a
  let n := rhwDyadicIterations d r a
  let p := rhwDyadicPrecision d k r
  let x := rhwDyadicLoop d k a K n
  ⟨K,n,p,x,rhwDyadicRound d k p x⟩

noncomputable def rhwDyadicValue {d k : ℕ} (r : RHWDyadicResult d k) : RHWHankelSpace d k :=
  rhwDyadicDecode (2^r.precision) r.words

def rhwDyadicGuard (d s : ℕ) (a : GaussianDyadicArray d) : ℕ :=
  s+4*(rhwDyadicCondition d a).size+8

def rhwDyadicGuardedRun (d k s : ℕ) (a : GaussianDyadicArray d) : RHWDyadicResult d k :=
  rhwDyadicRun d k (rhwDyadicGuard d s a) a

noncomputable def rhwDyadicResultAngle {d k : ℕ} (r : RHWDyadicResult d k) : ℝ :=
  Real.arctan (rhwDyadicValue r (Sum.inr ⟨0,by omega⟩)/
    rhwDyadicValue r (Sum.inl ⟨0,by omega⟩))

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
