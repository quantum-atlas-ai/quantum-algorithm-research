module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicReductionModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Integer complex exp separated into a bounded-real exponential and an
arbitrary-angle phase. This module does not change the old FFT driver. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Guard bits pay for amplification of phase error by the real exponential. -/
def gaussianSplitPrecision (B b : ℕ) : ℕ := b + 2 * B + 4

/-- The real exponential uses only the real input. The phase reducer accepts
an arbitrary signed imaginary numerator. Multiplication is exact at precision
2*p, followed by two signed downward divisions; no unit-disk clipping occurs. -/
def gaussianSplitExp (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) : GaussianDyadicScalar :=
  let p := gaussianSplitPrecision B b
  let realExp := gaussianIntegerDyadicExp a (x.1, 0) B p
  let phase := gaussianReducedPhase a x.2 p
  let product := gaussianIntegerMul realExp phase
  (gaussianShiftScalar (p + p) b product.1, gaussianShiftScalar (p + p) b product.2)


/-- Loop lengths are returned with the actual computed value. They are not
a bit-operation or allocation ledger. Pi terms are read from its two loops. -/
structure GaussianSplitExpRun where
  value : GaussianDyadicScalar
  realTerms : ℕ
  phaseTerms : ℕ
  piTerms : ℕ

/-- A counted execution of the same split exponential. The Machin fraction
is computed once, then reused by quotient/remainder reduction. -/
def gaussianCountedSplitExp (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) : GaussianSplitExpRun :=
  let p := gaussianSplitPrecision B b
  let realExp := gaussianCountedIntegerExp a (x.1, 0) B p
  let pi := gaussianCountedPi (p + x.2.natAbs.size + 2)
  let r := gaussianPhaseReduction a x.2 pi.value
  let angle := ((2 : ℤ) ^ (p + 3) * r.remainder) / r.denominator
  let phaseExp := gaussianCountedIntegerExp (p + 3) (0, angle) 8 (p + 3)
  let phase := gaussianClampPair p
    (gaussianShiftScalar (p + 3) p phaseExp.value.1, gaussianShiftScalar (p + 3) p phaseExp.value.2)
  let product := gaussianIntegerMul realExp.value phase
  ⟨(gaussianShiftScalar (p + p) b product.1, gaussianShiftScalar (p + p) b product.2),
    realExp.terms, phaseExp.terms, pi.arithmetic.additions - 1⟩


/-- Proof-only data list for the actual Euclidean phase reduction, including
pre-division products. Pi generation and power-construction internals are separate. -/
def gaussianPhaseReductionWork (a K : ℕ) (y : ℤ) : List ℤ :=
  let pi := gaussianIntegerPi K
  let r := gaussianPhaseReduction a y pi
  [y, pi.numerator, (pi.denominator : ℤ), (2 : ℤ) ^ a, (2 : ℤ) ^ (a + 1),
    y * pi.denominator, (2 : ℤ) ^ (a + 1) * pi.numerator,
    r.quotient, r.remainder, (r.denominator : ℤ)]

/-- Proof-only audit of the returned local-exp operands, all four raw products,
complex sums and the two executed precision drops. This excludes exp internals. -/
def gaussianSplitProductWork (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) : List ℤ :=
  let p := gaussianSplitPrecision B b
  let r := gaussianIntegerDyadicExp a (x.1, 0) B p
  let q := gaussianReducedPhase a x.2 p
  let z := gaussianIntegerMul r q
  [r.1, r.2, q.1, q.2, r.1 * q.1, r.2 * q.2, r.1 * q.2, r.2 * q.1, z.1, z.2] ++
    gaussianShiftWork (p + p) b z.1 ++ gaussianShiftWork (p + p) b z.2

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
