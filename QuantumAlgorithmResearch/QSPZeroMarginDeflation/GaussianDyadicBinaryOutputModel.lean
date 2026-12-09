module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryPointwiseModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Direct extraction from the fourth FFT vector. No arbitrary coefficient
function is called by this operation. Copy/address charges are declared scans;
they do not model heap sharing, GC, or peak working storage. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

/-- A legal read copies both signed magnitudes. Out-of-range indices return
zero without reading; the correctness theorem separately requires padding. -/
def gaussianBinaryOutputEntry (k j : ℕ) (xs : Vector GaussianDyadicScalar (2 ^ k)) :
    GaussianDyadicScalar × ℕ :=
  let address := 8 * (j.size + k + 1)
  if h : j < 2 ^ k then
    let x := xs[j]
    (x, address + 2 * (x.1.natAbs.size + x.2.natAbs.size + 2))
  else ((0, 0), address + 2)

structure GaussianBinaryOutputRun (d : ℕ) where
  output : GaussianDyadicArray d
  charge : ℕ

/-- Compute each selected entry once, then retain just its d+1 pairs.
Exponent/length setup and per-entry address/read/write scans are all included. -/
def gaussianBinaryExtract (d k E : ℕ) (xs : Vector GaussianDyadicScalar (2 ^ k)) : GaussianBinaryOutputRun d :=
  let runs := Vector.ofFn (fun j : Fin (d + 1) => gaussianBinaryOutputEntry k j.val xs)
  ⟨⟨E, runs.map Prod.fst⟩,
    E.size + (d + 1).size + k + 4 + (∑ j : Fin (d + 1), runs[j.val].2)⟩

structure GaussianBinaryOutputFiniteRun (d : ℕ) where
  output : GaussianDyadicArray d
  sourceCharge : ℕ
  fftCharge : ℕ
  pointCharge : ℕ
  outputCharge : ℕ

/-- Read the actual last transform directly, rather than evaluating the
intermediate coefficient-function representation. No reference run executes. -/
def generalFloorBinaryOutputFiniteRun (d t : ℕ) (input : GaussianDyadicArray d) : GaussianBinaryOutputFiniteRun d :=
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorBinaryPointwiseRun d k s v input
  let out := gaussianBinaryExtract d k ((gaussianOptimizedPrecisions k s v).last + k)
    r.stage.kernel.fourth.run.values
  ⟨out.output, r.source.charge, r.stage.kernel.fftCharge, r.stage.pointCharge, out.charge⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
