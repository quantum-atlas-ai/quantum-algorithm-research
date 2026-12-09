module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitExpModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicResourceModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Exposed arithmetic data of the same split-exp execution, including the
angle rescaling and phase precision drops missing from earlier partial audits.
These proof-only descriptions do not allocate traces in production and do not
model integer primitive internals, control metadata or peak allocation. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Operands of the executed post-reduction angle rounding, including its
scaled numerator before division. Pi generation and reduction are separate. -/
def gaussianReducedAngleWork (a : ℕ) (y : ℤ) (b : ℕ) : List ℤ :=
  let pi := gaussianIntegerPi (b + y.natAbs.size + 2)
  let r := gaussianPhaseReduction a y pi
  [r.remainder, (r.denominator : ℤ), (2 : ℤ) ^ (b + 3),
    (2 : ℤ) ^ (b + 3) * r.remainder, gaussianReducedAngle a y b]

/-- Both executed phase precision drops and the min/max clamp data, not
just the returned clipped pair. Comparisons are not an operation ledger. -/
def gaussianPhaseFinishWork (a : ℕ) (y : ℤ) (b : ℕ) : List ℤ :=
  let p := b + 3
  let e := gaussianIntegerDyadicExp p (0, gaussianReducedAngle a y b) 8 p
  let v := (gaussianShiftScalar p b e.1, gaussianShiftScalar p b e.2)
  gaussianShiftWork p b e.1 ++ gaussianShiftWork p b e.2 ++
    [-(2 : ℤ) ^ b, (2 : ℤ) ^ b, min ((2 : ℤ) ^ b) v.1, min ((2 : ℤ) ^ b) v.2,
      (gaussianClampPair b v).1, (gaussianClampPair b v).2]

/-- Every named numerical-data stage of split-exp. Each list follows the
same finite values as gaussianSplitExp/gaussianCountedSplitExp; neither
stage accuracy nor an output size certificate is assumed by this predicate. -/
def GaussianSplitAllWorkBounded (a : ℕ) (x : GaussianDyadicScalar) (B b W : ℕ) : Prop :=
  let p := gaussianSplitPrecision B b
  let K := p + x.2.natAbs.size + 2
  GaussianExpWorkBounded a (x.1, 0) B p W ∧
  (∀ i : ℕ, i < K + 3 → ∀ z ∈ gaussianAtanIntegerWork 5 i, z.natAbs.size ≤ W) ∧
  (∀ i : ℕ, i < K + 3 → ∀ z ∈ gaussianAtanIntegerWork 239 i, z.natAbs.size ≤ W) ∧
  (∀ z ∈ gaussianPiWork K, z.natAbs.size ≤ W) ∧
  (∀ z ∈ gaussianPhaseReductionWork a K x.2, z.natAbs.size ≤ W) ∧
  (∀ z ∈ gaussianReducedAngleWork a x.2 p, z.natAbs.size ≤ W) ∧
  GaussianExpWorkBounded (p + 3) (0, gaussianReducedAngle a x.2 p) 8 (p + 3) W ∧
  (∀ z ∈ gaussianPhaseFinishWork a x.2 p, z.natAbs.size ≤ W) ∧
  (∀ z ∈ gaussianSplitProductWork a x B b, z.natAbs.size ≤ W)

/-- A numerical-work parameter, including the input imaginary numerator's
binary length. The exponent a is a numerical precision, not its bit length. -/
def gaussianSplitSize (a B b : ℕ) (x : GaussianDyadicScalar) : ℕ :=
  a + b + B + x.2.natAbs.size + 80

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
