import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackPhaseCoefficientModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalWordModel
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! The integer table actually produced by the phase/coefficient program feeds
an unchanged finite physical word. The six fraction fields are supplied at this
boundary. This semantic readout does not produce schedule or rotation data. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix
open QuantumAlgorithmResearch.DenseHistory

/-- Canonical source encodings for the existing single phase/table program. -/
def phaseCoefficientMachineRun (N : ℤ) (D k s : ℕ) (v : Fin 6 → ℤ) :
    BitStackConfig 4560 43 :=
  bitStackRun binaryPhaseCoefficientProgram
    (binaryPhaseCoefficientBudget (decide (N<0)) N.natAbs.bits D.bits k.bits s.bits
      (fun i => (v i).natAbs.bits))
    (binaryPhaseCoefficientInput (decide (N<0)) N.natAbs.bits D.bits k.bits s.bits
      (fun i => decide (v i<0)) (fun i => (v i).natAbs.bits))

def phaseCoefficientReadPhase (k : ℕ) (run : BitStackConfig 4560 43) : GaussianRat :=
  integerDyadicValue k (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7))

def phaseCoefficientReadTable (run : BitStackConfig 4560 43) : ℚ × ℚ × ℚ :=
  ((binarySignedTapeValue (run.tapes 17) : ℚ),(binarySignedTapeValue (run.tapes 18) : ℚ),
    (binarySignedTapeValue (run.tapes 19) : ℚ))

def phaseCoefficientReference (z : GaussianRat) (v : Fin 6 → ℤ) : ℚ × ℚ × ℚ :=
  (z.1,((v 2 : ℚ)/(v 3 : ℚ))*z.2/((v 4 : ℚ)/(v 5 : ℚ)),
    ((v 0 : ℚ)/(v 1 : ℚ))*z.2/((v 4 : ℚ)/(v 5 : ℚ)))

/-- No runtime multiplication by this semantic common factor is required. -/
def phaseCoefficientCommonScale (k : ℕ) (v : Fin 6 → ℤ) : ℚ :=
  (2 : ℚ)^k*(v 1 : ℚ)*(v 3 : ℚ)*(v 4 : ℚ)

def rawScheduleCoefficientFields (A Ω : BinaryRationalInput) (r : RawGeneratedSchedule) : Fin 6 → ℤ :=
  ![(A.numerator : ℤ),(A.denominator : ℤ),(Ω.numerator : ℤ),(Ω.denominator : ℤ),
    r.frequency.num,r.frequency.den]

/-- Complete finite-word consumer of the actual program, without supplying its
phase or integer table as free initial data. -/
def PhaseCoefficientWordContract : Prop :=
  ∀ (N : ℤ) (D k s : ℕ) (v : Fin 6 → ℤ),
    0 < D → 0 < v 1 → 0 < v 3 → 0 < v 4 → 0 < v 5 →
    let run := phaseCoefficientMachineRun N D k s v
    let c := phaseCoefficientReadTable run
    let z := phaseCoefficientReadPhase k run
    let d := phaseCoefficientReference z v
    let u := phaseCoefficientCommonScale k v
    0 < u ∧ c = (u*d.1,u*d.2.1,u*d.2.2) ∧
    ∀ (n : ℕ) (P Q : Fin n → Fin 4) (b : ℕ) (i₀ : Reg n) (r : ℕ),
      let actual := localPhysicalAAWord n P Q c.1 c.2.1 c.2.2 b i₀ r
      let plain := localPhysicalAAWord n P Q d.1 d.2.1 d.2.2 b i₀ r
      actual = plain ∧
      adjointQueryCount actual = adjointQueryCount plain ∧
      adjointGateCount actual = adjointGateCount plain ∧
      (∀ (O : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ)
        (ψ : Qatlib.Foundations.PureStateMath.QState (LocalPhysicalRegister n)), evaluate O actual *ᵥ ψ = evaluate O plain *ᵥ ψ)

/-- Original inputs automatically supply the positive scaling domain. All word
precisions and amplification rounds remain the same on the two sides. -/
def RawLchsCoefficientWordContract : Prop :=
  ∀ (A Ω T E Z : BinaryRationalInput), 0 < A.value → A.value < Ω.value →
    let schedule := (computedRawSchedule A Ω T E Z).value
    let v := rawScheduleCoefficientFields A Ω schedule
    let run := phaseCoefficientMachineRun schedule.phaseArgument.num schedule.phaseArgument.den.natAbs
      schedule.phasePrecision schedule.phaseScale v
    let c := phaseCoefficientReadTable run
    let d := rationalGeneratedCoefficients A.value Ω.value T.value E.value
    let u := phaseCoefficientCommonScale schedule.phasePrecision v
    phaseCoefficientReadPhase schedule.phasePrecision run =
      rationalGeneratedPhase A.value Ω.value T.value E.value ∧
    0 < u ∧ c = (u*d.1,u*d.2.1,u*d.2.2) ∧
    ∀ (n : ℕ) (P Q : Fin n → Fin 4) (b : ℕ) (i₀ : Reg n) (r : ℕ),
      let actual := localPhysicalAAWord n P Q c.1 c.2.1 c.2.2 b i₀ r
      let plain := localPhysicalAAWord n P Q d.1 d.2.1 d.2.2 b i₀ r
      actual = plain ∧
      adjointQueryCount actual = adjointQueryCount plain ∧
      adjointGateCount actual = adjointGateCount plain ∧
      (∀ (O : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ)
        (ψ : Qatlib.Foundations.PureStateMath.QState (LocalPhysicalRegister n)), evaluate O actual *ᵥ ψ = evaluate O plain *ᵥ ψ)

def PhaseCoefficientWordPackage : Prop := PhaseCoefficientWordContract ∧ RawLchsCoefficientWordContract

end QuantumAlgorithmResearch.LCHSCommutatorScaling
