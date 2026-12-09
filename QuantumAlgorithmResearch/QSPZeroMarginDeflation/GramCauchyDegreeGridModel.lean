module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyFFTModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedScanModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Deterministic integer grid and unchanged finite kernels at that grid.
Only d/s feed the selector. The finite outputs generate their own precision,
source encoding and four tables; no complex polynomial or tail oracle executes.
The last run charges source materialization and four FFTs only, not total time. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Pure Nat selector: no coefficients, mass, real sqrt/log/ceil or unknown roots. -/
def gramCauchyDegreeGrid (d s : ℕ) : ℕ :=
  18 + (d + 1).size + (s + 1) / 2 + (3 * (d + 1).size + s + 4).size

/-- Existing finite Gaussian kernels/tables, selecting the new integer grid. -/
def gramCauchyDegreeFiniteOutput (d t : ℕ) (input : GaussianDyadicInput d) : GaussianDyadicInput d :=
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianFourierPrecisions k s v
  generalFloorIntegerOutput d k s v (gaussianComputedTwiddles P.first k)
    (gaussianComputedTwiddles P.log k) (gaussianComputedTwiddles P.half k)
    (gaussianComputedTwiddles P.last k) (gaussianReencode input P.first)

/-- Same efficient split-exp finite kernels, actually using the selected grid. -/
def gramCauchyDegreeOptimizedOutput (d t : ℕ) (input : GaussianDyadicInput d) : GaussianDyadicInput d :=
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianOptimizedPrecisions k s v
  generalFloorOptimizedOutput d k s v (gaussianDirectTwiddles P.first k)
    (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
    (gaussianDirectTwiddles P.last k) (gaussianShortShiftReencode input P.first)

/-- One original encoded-source conversion feeding these four binary FFTs.
The charge intentionally excludes tables/log/exp/setup/control and peak space. -/
def gramCauchyDegreeSourceRun (d t : ℕ) (input : GaussianDyadicArray d) :
    GaussianOptimizedSourceKernelRun d (gramCauchyDegreeGrid d (t + 5)) :=
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  generalFloorOptimizedSourceKernelRun d k s v input

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
