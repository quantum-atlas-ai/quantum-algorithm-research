module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicPrimitiveLifetimeModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Actual four live products and two live divmods. Completed results and
radix counters remain while later calls run; only one primitive scratch scope
is active at a time. Sign/data words are measured, not fee instrumentation. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

def gaussianMulResultWords (r : GaussianBinaryMulRun) : ℕ :=
  r.value.natAbs.size + r.rounds.size + 2

def gaussianDivResultWords (r : GaussianSignedDivisionCharged) : ℕ :=
  r.value.quotient.natAbs.size + r.value.remainder.natAbs.size + r.value.rounds.size + 3

def gaussianComplexLivePeak (inputs a b c d re im out p1 p2 p3 p4 p5 p6 : ℕ) : ℕ :=
  let h1 := inputs + a
  let h2 := h1 + b
  let h3 := h2 + c
  let h4 := h3 + d
  max (inputs + p1) (max (h1 + p2) (max (h2 + p3)
    (max (h3 + p4) (max (h4 + p5) (max (h4 + re + p6) (h4 + re + im + out))))))

def gaussianComplexMulLive (D : ℕ) (x y : GaussianDyadicScalar) :
    GaussianPrimitiveLiveRun GaussianBinaryScalarRun :=
  let ac := gaussianSignedMulLive x.1 y.1
  let bd := gaussianSignedMulLive x.2 y.2
  let ad := gaussianSignedMulLive x.1 y.2
  let bc := gaussianSignedMulLive x.2 y.1
  let re := gaussianSignedDivisionLive (ac.previous.value - bd.previous.value) D
  let im := gaussianSignedDivisionLive (ad.previous.value + bc.previous.value) D
  let adds := 2 * (max ac.previous.value.natAbs.size bd.previous.value.natAbs.size + 1) +
    2 * (max ad.previous.value.natAbs.size bc.previous.value.natAbs.size + 1)
  let value : GaussianDyadicScalar := (re.previous.value.quotient, im.previous.value.quotient)
  let previous : GaussianBinaryScalarRun := ⟨value,
    ac.previous.charge + bd.previous.charge + ad.previous.charge + bc.previous.charge + adds +
      re.previous.charge + im.previous.charge⟩
  let inputs := D.size + x.1.natAbs.size + x.2.natAbs.size + y.1.natAbs.size + y.2.natAbs.size + 8
  ⟨previous, gaussianComplexLivePeak inputs (gaussianMulResultWords ac.previous)
    (gaussianMulResultWords bd.previous) (gaussianMulResultWords ad.previous) (gaussianMulResultWords bc.previous)
    (gaussianDivResultWords re.previous) (gaussianDivResultWords im.previous)
    (value.1.natAbs.size + value.2.natAbs.size + 2) ac.peak bd.peak ad.peak bc.peak re.peak im.peak⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
