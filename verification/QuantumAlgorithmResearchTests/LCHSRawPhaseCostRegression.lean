import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRawPhaseCost
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Qatlib.Tests.LCHSRawPhaseCost
open QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

/-- Independent complete generic and original-input expectations. -/
def G85Generic : Prop :=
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


def G85Original : Prop :=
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


example : G85Generic ∧ G85Original := by
  unfold G85Generic G85Original
  have h := binary_raw_phase_source_cost_complete
  unfold RawPhaseSourceCostPackage RawPhaseSourceCostContract RawLCHSPhaseCostContract at h
  with_reducible exact h

/-- Arbitrary source padding is charged by physical length; negative zero is
allowed without replacing the literal source tapes with canonical inputs. -/
example :
    let fuel := binaryRawGeneratedPhaseBudget true [false,false] [true,false]
      [false,true,true,false] [false,true,false]
    fuel ≤ rawPhaseSourceBudget 2 2 4 3 6 2 := by
  exact (binary_raw_phase_source_cost true [false,false] [true,false]
    [false,true,true,false] [false,true,false] 0 (by decide) (by norm_num [binarySignedValue,
      binaryLSBValue]) (by decide)).1

/-- Exact original-rational phase error for a real nontrivial raw run. -/
example :
    let run := rawGeneratedPhaseMachineRun (-2) 3 6 1
    ‖gaussianRatComplex (integerDyadicValue 6
        (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7))) -
      Complex.exp (Complex.I*((-2 : ℚ)/3 : ℂ))‖ ≤ (1 : ℝ)/4 := by
  have hc := raw_phase_source_cost_all_int (-2) 3 6 1 2
    (by decide) (by norm_num) (by decide)
  simpa only [Int.cast_neg,Int.cast_ofNat,Rat.cast_neg,Rat.cast_ofNat,Nat.cast_ofNat,
    show (2 : ℝ)^2 = 4 by norm_num] using hc.2

/-- The magnitude check cannot silently accept an insufficient scale. -/
example : ¬ |(2 : ℚ)/3| ≤ (2 : ℚ)^0/2 := by norm_num

/-- Zero precision remains a G84 execution case, outside the scheduled G85
small-error condition. It is not removed from the original execution contract. -/
example (s h : ℕ) : ¬ (0 = 2*s+2+h) := by omega

end Qatlib.Tests.LCHSRawPhaseCost
