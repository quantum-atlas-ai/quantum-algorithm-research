import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRawGeneratedPhaseModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleModel
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Source-only bounds for the real raw-input phase backend. The precision
shape is the original LCHS schedule, not the different DenseHistory selector.
Lengths include physical padding; decoded p/s are output-sensitive parameters.
No record, orbit width or free machine-produced quantity occurs in the bound. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

/-- The same square/writeback cost with the actual precision-tape length. -/
def rawPhaseSquareStepBudget (p L : ℕ) : ℕ :=
  1024*(2*p+5)^2+8*(p+1)*(L+1)+5*L+179*p+457

/-- Total source-based instruction bound: physical lengths n/d/l/e and decoded
precision p/scale s. Includes denominator generation, both transfers, the
complete Taylor producer and the complete rounding/squaring backend. -/
def rawPhaseSourceBudget (n d l e p s : ℕ) : ℕ :=
  let m := p-1
  let W := n+(d+s)+m.size+(m+1)*(d+s+(m+1).size)+3
  let B := p*(d+s+p.size)+2
  let shift := 5*d+5*e+8*(s+1)*(e+1)+2*s+16
  let taylor := 12*l+5*max l 1+34+5*m.size+
    8*(m+1)*(m.size+1)+m*(1024*(6*W+1)^2+2)
  let phase := 2048*(B+p+2)^2+8*(p+1)*(l+1)+5*l+3*p+
    8*(s+1)*(e+1)+5*e+s*(rawPhaseSquareStepBudget p l+2)+37
  shift+1+taylor+1+phase

/-- Original-schedule shape on arbitrary raw positive-denominator input.
The actual run has both the source-based total budget and the original phase
error. Original LCHS consumers must discharge these checks, not add promises. -/
def RawPhaseSourceCostContract : Prop :=
  ∀ (nn : Bool) (ns ds ps ks : List Bool) (h : ℕ),
    0 < binaryLSBValue ds →
    |(binarySignedValue nn ns : ℚ)/(binaryLSBValue ds : ℚ)| ≤
      (2 : ℚ)^(binaryLSBValue ks)/2 →
    binaryLSBValue ps = 2*binaryLSBValue ks+2+h →
    let p := binaryLSBValue ps
    let s := binaryLSBValue ks
    let fuel := binaryRawGeneratedPhaseBudget nn ns ds ps ks
    let run := bitStackRun binaryRawGeneratedPhaseProgram fuel
      (binaryRawGeneratedPhaseInput nn ns ds ps ks)
    fuel ≤ rawPhaseSourceBudget ns.length ds.length ps.length ks.length p s ∧
    ‖gaussianRatComplex (integerDyadicValue p
        (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7))) -
      Complex.exp (Complex.I*((binarySignedValue nn ns : ℚ)/(binaryLSBValue ds : ℚ) : ℂ))‖ ≤
      1/(2 : ℝ)^h


/-- All phase-domain checks are discharged for the original raw LCHS schedule.
This input boundary supplies those schedule fields; their production remains
an upstream machine obligation. -/
def RawLCHSPhaseCostContract : Prop :=
  ∀ (A Ω T E Z : BinaryRationalInput),
    let r := (computedRawSchedule A Ω T E Z).value
    let nn := decide (r.phaseArgument.num<0)
    let ns := r.phaseArgument.num.natAbs.bits
    let ds := r.phaseArgument.den.natAbs.bits
    let ps := r.phasePrecision.bits
    let ks := r.phaseScale.bits
    let h := rationalPrecisionBits (16*(rationalFamilyRadius A.value Ω.value)^2/E.value)
    let fuel := binaryRawGeneratedPhaseBudget nn ns ds ps ks
    let run := bitStackRun binaryRawGeneratedPhaseProgram fuel
      (binaryRawGeneratedPhaseInput nn ns ds ps ks)
    fuel ≤ rawPhaseSourceBudget r.phaseArgument.num.natAbs.size
      r.phaseArgument.den.natAbs.size r.phasePrecision.size r.phaseScale.size
      r.phasePrecision r.phaseScale ∧
    ‖gaussianRatComplex (integerDyadicValue r.phasePrecision
        (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7))) -
      Complex.exp (Complex.I*((rationalCoefficientFrequency A.value Ω.value T.value E.value*
        T.value : ℚ) : ℂ))‖ ≤ 1/(2 : ℝ)^h

def RawPhaseSourceCostPackage : Prop :=
  RawPhaseSourceCostContract ∧ RawLCHSPhaseCostContract

end QuantumAlgorithmResearch.LCHSCommutatorScaling
