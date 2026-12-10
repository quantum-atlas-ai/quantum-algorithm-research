import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWordModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackPreparedWord
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA

/-! Existing G96 data and word theorems on the exact original schedule.
The complete producer theorem connects these reference values to its own run. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWord
open Matrix
attribute [local irreducible] computedRawSchedule

theorem reference_denominator_pos (A Ω T E Z : BinaryRationalInput) :
    0<binaryLSBValue (parameters A Ω T E Z).denominator := by
  change 0<binaryLSBValue
    (computedRawSchedule A Ω T E Z).value.phaseArgument.den.natAbs.bits
  rw [binary_lsb_value_bits]
  have hsem := raw_generated_schedule_semantics A Ω T E Z
  dsimp only at hsem
  have hd := hsem.1 (computedRawSchedule A Ω T E Z).value.phaseArgument
    (by simp [RawGeneratedSchedule.fractions])
  exact Int.natAbs_pos.mpr hd.ne'

theorem reference_execution (A Ω T E Z : BinaryRationalInput) :
    bitStackRun binaryPreparedWordProgram (backendBudget A Ω T E Z)
      (referenceInput A Ω T E Z)=referenceOutput A Ω T E Z := by
  let p := parameters A Ω T E Z
  have h := binary_prepared_word_execution p.negative p.numerator p.denominator
    p.precision p.scale p.prepare p.signs p.magnitudes (reference_denominator_pos A Ω T E Z)
  exact h.1

theorem reference_halt (A Ω T E Z : BinaryRationalInput) :
    binaryPreparedWordProgram (referenceOutput A Ω T E Z).pc=.halt := by
  let p := parameters A Ω T E Z
  have h := binary_prepared_word_execution p.negative p.numerator p.denominator
    p.precision p.scale p.prepare p.signs p.magnitudes (reference_denominator_pos A Ω T E Z)
  have hh := h.2.2.2.2.2.2.1
  change binaryPreparedWordProgram
    (bitStackRun binaryPreparedWordProgram (backendBudget A Ω T E Z)
      (referenceInput A Ω T E Z)).pc=.halt at hh
  rw [reference_execution] at hh
  exact hh

theorem reference_data_view (A Ω T E Z : BinaryRationalInput) :
    preparedWordDataView (referenceOutput A Ω T E Z)=(
      let p := parameters A Ω T E Z
      binaryPhaseWeightPrepareOutput p.negative p.numerator p.denominator
        p.precision p.scale p.prepare p.signs p.magnitudes) := by
  let p := parameters A Ω T E Z
  have h := binary_prepared_word_execution p.negative p.numerator p.denominator
    p.precision p.scale p.prepare p.signs p.magnitudes (reference_denominator_pos A Ω T E Z)
  have hd := h.2.1
  change preparedWordDataView
    (bitStackRun binaryPreparedWordProgram (backendBudget A Ω T E Z)
      (referenceInput A Ω T E Z))=_ at hd
  rw [reference_execution] at hd
  exact hd

theorem reference_select_view (A Ω T E Z : BinaryRationalInput) :
    preparedWordSelectView (referenceOutput A Ω T E Z)=(
      let p := parameters A Ω T E Z
      binarySelectPhaseOutput (phaseWeightCoefficients p.negative p.numerator
        p.denominator p.precision p.scale p.signs p.magnitudes)) := by
  let p := parameters A Ω T E Z
  have h := binary_prepared_word_execution p.negative p.numerator p.denominator
    p.precision p.scale p.prepare p.signs p.magnitudes (reference_denominator_pos A Ω T E Z)
  have hs := h.2.2.1
  change preparedWordSelectView
    (bitStackRun binaryPreparedWordProgram (backendBudget A Ω T E Z)
      (referenceInput A Ω T E Z))=_ at hs
  rw [reference_execution] at hs
  exact hs

theorem reference_word (A Ω T E Z : BinaryRationalInput)
    (ha : 0<A.value) (haw : A.value<Ω.value) :
    let r := (computedRawSchedule A Ω T E Z).value
    let c := rationalGeneratedCoefficients A.value Ω.value T.value E.value
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ),
      let actual := preparedPhysicalAAWord n p q (referenceOutput A Ω T E Z) i₀ rounds
      let plain := localPhysicalAAWord n p q c.1 c.2.1 c.2.2 r.prepareBits i₀ rounds
      actual=plain ∧ adjointQueryCount actual=2*rounds+1 ∧
      adjointGateCount actual=(2*rounds+1)*(2*n+5)+rounds*
        ((localSourceSteps (2+n) (localDataJoin n (explicitThreeLabelCode none,i₀))).length+1) ∧
      (∀ (O : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ)
        (ψ : Qatlib.Foundations.PureStateMath.QState (LocalPhysicalRegister n)),
        evaluate O actual *ᵥ ψ=evaluate O plain *ᵥ ψ) := by
  have hw := raw_lchs_prepared_word A Ω T E Z ha haw
  have hr := reference_execution A Ω T E Z
  dsimp only [backendBudget,referenceInput,parameters] at hr
  dsimp (config := {proj := false}) only at hw ⊢
  rw [hr] at hw
  intro n p q i₀ rounds
  have hh := hw n p q i₀ rounds
  have hc := localPhysicalAAWord_counts n p q
    (rationalGeneratedCoefficients A.value Ω.value T.value E.value).1
    (rationalGeneratedCoefficients A.value Ω.value T.value E.value).2.1
    (rationalGeneratedCoefficients A.value Ω.value T.value E.value).2.2
    (computedRawSchedule A Ω T E Z).value.prepareBits i₀ rounds
  exact ⟨hh.1,hh.2.1.trans hc.1,hh.2.2.1.trans hc.2,hh.2.2.2⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWord
