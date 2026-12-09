import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicAssemblyIntegrationModel
set_option backward.isDefEq.respectTransparency false
/-! Paid split precision selection and production-record assembly.
Values come from the charged calls. Fee metadata and peak storage are separate. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

def gaussianArithmeticMass (r : GaussianFFTArithmetic) : ℕ :=
  r.multiplications + r.additions + r.divisions

def gaussianArithmeticBits (r : GaussianFFTArithmetic) : ℕ :=
  r.multiplications.size + r.additions.size + r.divisions.size

/-- Three real counter additions, followed by the copied record. -/
def gaussianScanArithmeticAdd (x y : GaussianFFTArithmetic) : GaussianScanResult GaussianFFTArithmetic :=
  let m := gaussianScanNatAdd x.multiplications y.multiplications
  let a := gaussianScanNatAdd x.additions y.additions
  let d := gaussianScanNatAdd x.divisions y.divisions
  let out : GaussianFFTArithmetic := ⟨m.value, a.value, d.value⟩
  ⟨out, m.charge + a.charge + d.charge + 8 * (gaussianArithmeticBits out + 8)⟩

/-- The two returned words really control the subsequent scalar calls. -/
def gaussianScanSplitSetup (B b : ℕ) : GaussianScanResult (ℕ × ℕ) :=
  let twice := gaussianScanNatAdd B B
  let base := gaussianScanNatAdd b twice.value
  let p := gaussianScanNatAdd base.value 4
  let phase := gaussianScanNatAdd p.value 3
  ⟨(p.value, phase.value), twice.charge + base.charge + p.charge + phase.charge +
    8 * (B.size + b.size + p.value.size + phase.value.size + 8)⟩

/-- Nine actual additions and the pi-term subtraction supply every counter.
All returned numerical fields, loop lengths and the reduction are copied. -/
def gaussianScanSplitRecord (value : GaussianDyadicScalar) (re ph : GaussianCountedExpResult)
    (pi : GaussianCountedPi) (red : GaussianPhaseReduction) : GaussianScanResult GaussianOptimizedSplitCoreRun :=
  let phasePi := gaussianScanArithmeticAdd ph.arithmetic pi.arithmetic
  let both := gaussianScanArithmeticAdd re.arithmetic phasePi.value
  let arithmetic := gaussianScanArithmeticAdd both.value ⟨8, 2, 6⟩
  let terms := gaussianScanNatSub pi.arithmetic.additions 1
  let out : GaussianOptimizedSplitCoreRun :=
    ⟨value, arithmetic.value, re.terms, ph.terms, terms.value, red, 1⟩
  ⟨out, phasePi.charge + both.charge + arithmetic.charge + terms.charge +
    8 * (value.1.natAbs.size + value.2.natAbs.size + gaussianArithmeticBits arithmetic.value +
      re.terms.size + ph.terms.size + terms.value.size + red.quotient.natAbs.size +
      red.remainder.natAbs.size + red.denominator.size + 16)⟩

structure GaussianSplitControlExtension (α : Type) where
  previous : α
  setupCharge : ℕ

/-- No uncharged precision selector or counter assembly supplies output. -/
def gaussianControlledSplitCore (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) :
    GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianScanResult GaussianOptimizedSplitCoreRun))))) :=
  let setup := gaussianScanSplitSetup B b
  let p := setup.value.1
  let realExp := gaussianExtendedIntegerExp a (x.1, 0) B p
  let paid := gaussianExtendedReducedAngle a x.2 p
  let phaseExp := gaussianExtendedIntegerExp setup.value.2 (0, paid.value) 8 setup.value.2
  let finish := gaussianScanSplitAssembly p b realExp.previous.value.value phaseExp.previous.value.value
  let record := gaussianScanSplitRecord finish.value realExp.previous.value phaseExp.previous.value paid.pi paid.reduction
  ⟨⟨⟨⟨⟨⟨record.value, realExp.previous.charge + phaseExp.previous.charge⟩,
    realExp.extraCharge + phaseExp.extraCharge⟩, paid.piCharge⟩, paid.reductionCharge⟩,
    finish.charge⟩, setup.charge + record.charge⟩

/-- Every old array fee remains attached to its one executed split call. -/
def gaussianControlledSplitArray (a B b : ℕ) {m : ℕ} (xs : Vector GaussianDyadicScalar m) :
    GaussianSplitControlExtension (GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianScanLogArrayRun m))))) :=
  let runs := xs.map (fun x => gaussianControlledSplitCore a x B b)
  ⟨⟨⟨⟨⟨⟨runs.map (fun r => r.previous.previous.previous.previous.previous.value.value),
    a.size + B.size + b.size + m.size + 8 + ∑ j : Fin m,
    (runs[j.val].previous.previous.previous.previous.previous.charge + 8 * (j.val.size + a.size + B.size + b.size +
      xs[j.val].1.natAbs.size + xs[j.val].2.natAbs.size +
      runs[j.val].previous.previous.previous.previous.previous.value.value.1.natAbs.size +
      runs[j.val].previous.previous.previous.previous.previous.value.value.2.natAbs.size + 8))⟩,
    ∑ j : Fin m, runs[j.val].previous.previous.previous.previous.extraCharge⟩,
    ∑ j : Fin m, runs[j.val].previous.previous.previous.piCharge⟩,
    ∑ j : Fin m, runs[j.val].previous.previous.reductionCharge⟩,
    ∑ j : Fin m, runs[j.val].previous.assemblyCharge⟩,
    ∑ j : Fin m, runs[j.val].setupCharge⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
