import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFixedSolveEndpoint
set_option backward.isDefEq.respectTransparency false
/-! A genuine binary/declared-scan interpreter for the fixed iteration kernel.
Each computed product, partial sum and rounded row supplies its next consumer.
The fee includes numerical setup inside each step, dense indexed input reads,
row materialization and loop counters. Selection of K/N/p, atan, source setup,
observer execution, allocation and host timing are deliberately not this fee. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

def rhwKernelDot : List (ℤ × ℤ) → GaussianScanResult ℤ
  | [] => ⟨0,1⟩
  | x::xs =>
    let r := rhwKernelDot xs
    let m := gaussianScanIntMul x.1 x.2
    let z := gaussianScanIntAdd m.value r.value
    ⟨z.value,r.charge+m.charge+z.charge+
      8*(x.1.natAbs.size+x.2.natAbs.size+m.value.natAbs.size+r.value.natAbs.size+z.value.natAbs.size+1)⟩

structure RHWKernelSetup where
  factor : ℤ
  rhs : ℤ
  denominator : ℕ
  scale : ℕ
  deriving Repr, DecidableEq

def rhwKernelPrepare (e K p : ℕ) : GaussianScanResult RHWKernelSetup :=
  let kk := gaussianScanNatMul K K
  let dd := gaussianScanNatPow2 e
  let pp := gaussianScanNatPow2 p
  let kc := gaussianScanNatCast kk.value
  let dc := gaussianScanNatCast dd.value
  let sub := gaussianScanIntSub kc.value 1
  let factor := gaussianScanIntMul sub.value dc.value
  let rhs := gaussianScanNatMul dd.value pp.value
  let den := gaussianScanNatMul kk.value rhs.value
  let rc := gaussianScanNatCast rhs.value
  ⟨⟨factor.value,rc.value,den.value,pp.value⟩,
    kk.charge+dd.charge+pp.charge+kc.charge+dc.charge+sub.charge+factor.charge+
    rhs.charge+den.charge+rc.charge+
    16*(e.size+K.size+p.size+factor.value.natAbs.size+rhs.value.size+den.value.size+pp.value.size+8)⟩

def rhwKernelRow (b : RHWKernelSetup) (rhs v : ℤ) (xs : List (ℤ × ℤ)) : GaussianScanResult ℤ :=
  let dot := rhwKernelDot xs
  let mul := gaussianScanIntMul b.factor v
  let sub := gaussianScanIntSub mul.value dot.value
  let add := gaussianScanIntAdd sub.value rhs
  let sc := gaussianScanNatCast b.scale
  let num := gaussianScanIntMul sc.value add.value
  let out := gaussianScanIntDiv num.value b.denominator
  ⟨out.value,dot.charge+mul.charge+sub.charge+add.charge+sc.charge+num.charge+out.charge+
    16*(b.factor.natAbs.size+rhs.natAbs.size+v.natAbs.size+b.scale.size+b.denominator.size+
      dot.value.natAbs.size+mul.value.natAbs.size+sub.value.natAbs.size+add.value.natAbs.size+
      num.value.natAbs.size+out.value.natAbs.size+xs.length.size+8)⟩

def rhwKernelRowPairs (d k : ℕ) (a : GaussianDyadicArray d) (v : RHWDyadicWords d k)
    (i : RHWHankelIndex d k) : List (ℤ × ℤ) :=
  List.ofFn (fun j : Fin (d-k+1) => (rhwDyadicBlock d k a i (Sum.inl j),v.1[j.val])) ++
  List.ofFn (fun j : Fin (d-k+1) => (rhwDyadicBlock d k a i (Sum.inr j),v.2[j.val]))

/-- The indexed-read/control allowance is a declared scan, not an allocator model. -/
def rhwKernelAccess (d k : ℕ) : ℕ := 64*(2*(d-k+1)+1)^2*(d.size+k.size+8)

def rhwKernelStep (d k : ℕ) (a : GaussianDyadicArray d) (K p : ℕ)
    (v : RHWDyadicWords d k) : GaussianScanResult (RHWDyadicWords d k) :=
  let setup := rhwKernelPrepare a.precision K p
  let row := fun i : RHWHankelIndex d k => rhwKernelRow setup.value
    (if i=Sum.inl ⟨0,by omega⟩ then setup.value.rhs else 0)
    (rhwDyadicWord v i) (rhwKernelRowPairs d k a v i)
  let left := Vector.ofFn (fun i : Fin (d-k+1) => row (Sum.inl i))
  let right := Vector.ofFn (fun i : Fin (d-k+1) => row (Sum.inr i))
  ⟨(left.map GaussianScanResult.value,right.map GaussianScanResult.value),
    setup.charge+(∑ i : Fin (d-k+1),left[i.val].charge)+
      (∑ i : Fin (d-k+1),right[i.val].charge)+rhwKernelAccess d k⟩

def rhwKernelLoop (d k : ℕ) (a : GaussianDyadicArray d) (K p : ℕ) :
    ℕ → GaussianScanResult (RHWDyadicWords d k)
  | 0 => ⟨rhwDyadicPack d k (fun _ => 0),16*(2*(d-k+1)+1)*(p+p.size+1)⟩
  | n+1 =>
    let r := rhwKernelLoop d k a K p n
    let next := rhwKernelStep d k a K p r.value
    ⟨next.value,r.charge+next.charge+16*(n.size+1)⟩

/-- K/N/p selection is executable but is NOT included in this kernel-only fee. -/
def rhwKernelRun (d k r : ℕ) (a : GaussianDyadicArray d) : GaussianScanResult (RHWFixedResult d k) :=
  let K := rhwDyadicCondition d a
  let n := rhwDyadicIterations d r a
  let p := rhwFixedPrecision d k r a
  let run := rhwKernelLoop d k a K p n
  ⟨⟨K,n,p,run.value⟩,run.charge⟩

def rhwKernelGuardedRun (d k s : ℕ) (a : GaussianDyadicArray d) : GaussianScanResult (RHWFixedResult d k) :=
  rhwKernelRun d k (rhwDyadicGuard d s a) a

/-- An explicit envelope from the original finite input, never a caller work oracle. -/
def rhwKernelWidth (d k r : ℕ) (a : GaussianDyadicArray d) : ℕ :=
  a.precision+rhwFixedPrecision d k r a+(rhwDyadicCondition d a).size+d.size+k.size+
    (∑ j : Fin (d+1),a.coefficients[j.val].2.natAbs.size)+8

def rhwKernelStepBound (d k W : ℕ) : ℕ := (2:ℕ)^32*(2*(d-k+1)+1)^4*(W+1)^2

def rhwKernelLoopBound (d k r n : ℕ) (a : GaussianDyadicArray d) : ℕ :=
  (n+1)*(rhwKernelStepBound d k (rhwKernelWidth d k r a)+32*((n+1).size+1))

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
