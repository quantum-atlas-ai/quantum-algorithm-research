import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWDyadicSolveModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWDyadicSourceModel
set_option backward.isDefEq.respectTransparency false
/-! Fixed-precision stationary iteration. Each actual integer affine child is
rounded by the existing binary divisions before the next iteration. Only two
integer vectors survive a step; there is no growing common-denominator state.
This does not assert host allocation bounds or a total bit-time bound. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

def rhwFixedStep (d k : ℕ) (a : GaussianDyadicArray d) (K p : ℕ)
    (v : RHWDyadicWords d k) : RHWDyadicWords d k :=
  rhwDyadicRound d k p (rhwDyadicStep d k a K ⟨v,2^p⟩)

def rhwFixedLoop (d k : ℕ) (a : GaussianDyadicArray d) (K p : ℕ) : ℕ → RHWDyadicWords d k
  | 0 => rhwDyadicPack d k (fun _ => 0)
  | n+1 => rhwFixedStep d k a K p (rhwFixedLoop d k a K p n)

/-- The extra logarithmic guard pays geometric accumulation, not n roundoffs. -/
def rhwFixedPrecision (d k r : ℕ) (a : GaussianDyadicArray d) : ℕ :=
  r+(2*(d-k+1)).size+2*(rhwDyadicCondition d a).size+4

structure RHWFixedResult (d k : ℕ) where
  condition : ℕ
  iterations : ℕ
  precision : ℕ
  words : RHWDyadicWords d k

def rhwFixedRun (d k r : ℕ) (a : GaussianDyadicArray d) : RHWFixedResult d k :=
  let K := rhwDyadicCondition d a
  let n := rhwDyadicIterations d r a
  let p := rhwFixedPrecision d k r a
  ⟨K,n,p,rhwFixedLoop d k a K p n⟩

noncomputable def rhwFixedValue {d k : ℕ} (r : RHWFixedResult d k) : RHWHankelSpace d k :=
  rhwDyadicDecode (2^r.precision) r.words

def rhwFixedGuardedRun (d k s : ℕ) (a : GaussianDyadicArray d) : RHWFixedResult d k :=
  rhwFixedRun d k (rhwDyadicGuard d s a) a

def rhwFixedPhaseWords {d k : ℕ} (r : RHWFixedResult d k) : RHWDyadicPhaseWords :=
  ⟨r.precision,rhwDyadicWord r.words (Sum.inl ⟨0,by omega⟩),
    rhwDyadicWord r.words (Sum.inr ⟨0,by omega⟩),r.iterations⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
