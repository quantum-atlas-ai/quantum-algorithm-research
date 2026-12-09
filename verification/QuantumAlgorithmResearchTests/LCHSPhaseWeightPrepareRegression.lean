import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackPhaseWeightPrepare
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! The complete independent G95, empty generated slots, same-run nonzero
phase/table/prepare data and literal negative-zero source preservation. -/
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
noncomputable section
namespace Qatlib.Tests.LCHSPhaseWeightPrepare
open QuantumAlgorithmResearch.LCHSCommutatorScaling
open scoped Classical

attribute [local instance] phaseWeightPrepareStacks_neZero weightPrepareStacks_neZero

def G95 : Prop :=
  (∀ (nn : Bool) (ns ds ps ss qs : List Bool) (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool),
    0 < binaryLSBValue ds →
    let fuel := binaryPhaseWeightPrepareBudget nn ns ds ps ss qs fn fs
    let input := binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs
    let run := bitStackRun binaryPhaseWeightPrepareProgram fuel input
    run = binaryPhaseWeightPrepareOutput nn ns ds ps ss qs fn fs ∧
    phaseWeightPhaseView run = phaseWeightPhaseOutput nn ns ds ps ss fn fs ∧
    phaseWeightPrepareView run = phaseWeightPrepareOutput nn ns ds ps ss qs fn fs ∧
    run.tapes 43 = qs ∧
    0 < binaryLSBValue ((phaseWeightPrepareView run).tapes 19) ∧
    0 < binaryLSBValue ((phaseWeightPrepareView run).tapes 30) ∧
    (∀ i : Fin 91, i.val=5 ∨ i.val=8 ∨ (12  ≤  i.val ∧ i.val<17) ∨
      (20  ≤  i.val ∧ i.val<36) ∨ i.val=42 ∨ 71  ≤  i.val → run.tapes i = []) ∧
    binaryPhaseWeightPrepareProgram run.pc = .halt ∧
    (∀ extra, bitStackRun binaryPhaseWeightPrepareProgram (fuel+extra) input =
      binaryPhaseWeightPrepareOutput nn ns ds ps ss qs fn fs) ∧
    (∀ j, (bitStackRun binaryPhaseWeightPrepareProgram j input).tapes 90 = []) ∧
    (∀ j, j  ≤  fuel → bitStackStoredBits (bitStackRun binaryPhaseWeightPrepareProgram j input)   ≤
      ns.length+ds.length+ps.length+ss.length+qs.length+phaseCoefficientFieldWidth fs+7+fuel)) ∧
  (∀ (nn : Bool) (ns ds ps ss qs : List Bool) (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool),
    0 < binaryLSBValue ds →
    let C := phaseWeightCoefficients nn ns ds ps ss fn fs
    let w := rationalRescaledWeights (C 0 : ℚ) (C 1 : ℚ) (C 2 : ℚ)
    let run := bitStackRun binaryPhaseWeightPrepareProgram
      (binaryPhaseWeightPrepareBudget nn ns ds ps ss qs fn fs)
      (binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs)
    ∀ j : Fin 2,
      let cs := weightPrepareReadCS (phaseWeightPrepareView run) j
      cs = rationalPayoffCS (rationalWeightRatio w j) (binaryLSBValue qs) ∧
      rationalThreeLabelRotationData j cs.1 cs.2 = rationalThreeLabelGateData w (binaryLSBValue qs) j) ∧
  (∀ (nn : Bool) (ns ds ps ss qs : List Bool) (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) (h : ℕ),
    0 < binaryLSBValue ds →
    |(binarySignedValue nn ns : ℚ)/(binaryLSBValue ds : ℚ)|   ≤   (2 : ℚ)^(binaryLSBValue ss)/2 →
    binaryLSBValue ps = 2*binaryLSBValue ss+2+h →
    let v := phaseWeightMagnitudes nn ns ds ps ss fn fs
    let fuel := binaryPhaseWeightPrepareBudget nn ns ds ps ss qs fn fs
    let run := bitStackRun binaryPhaseWeightPrepareProgram fuel
      (binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs)
    (v 0).length+(v 1).length+(v 2).length   ≤   3*(binaryLSBValue ps+phaseCoefficientFieldWidth fs+2) ∧
    fuel   ≤   phaseWeightPrepareSourceBudget ns ds ps ss qs fs ∧
    ‖gaussianRatComplex (phaseCoefficientReadPhase (binaryLSBValue ps) (phaseWeightPhaseView run)) -
      Complex.exp (Complex.I*((binarySignedValue nn ns : ℚ)/(binaryLSBValue ds : ℚ) : ℂ))‖   ≤   1/(2 : ℝ)^h) ∧
  (∀ (A Ω T E Z : BinaryRationalInput), 0<A.value → A.value<Ω.value →
    let r := (computedRawSchedule A Ω T E Z).value
    let v := rawScheduleCoefficientFields A Ω r
    let nn := decide (r.phaseArgument.num<0)
    let fn := fun i => decide (v i<0)
    let fs := fun i => (v i).natAbs.bits
    let run := bitStackRun binaryPhaseWeightPrepareProgram
      (binaryPhaseWeightPrepareBudget nn r.phaseArgument.num.natAbs.bits r.phaseArgument.den.natAbs.bits
        r.phasePrecision.bits r.phaseScale.bits r.prepareBits.bits fn fs)
      (binaryPhaseWeightPrepareInput nn r.phaseArgument.num.natAbs.bits r.phaseArgument.den.natAbs.bits
        r.phasePrecision.bits r.phaseScale.bits r.prepareBits.bits fn fs)
    let c := phaseCoefficientReadTable (phaseWeightPhaseView run)
    let d := rationalGeneratedCoefficients A.value Ω.value T.value E.value
    let u := phaseCoefficientCommonScale r.phasePrecision v
    phaseCoefficientReadPhase r.phasePrecision (phaseWeightPhaseView run) =
      rationalGeneratedPhase A.value Ω.value T.value E.value ∧
    0<u ∧ c=(u*d.1,u*d.2.1,u*d.2.2) ∧
    ∀ j : Fin 2,
      let cs := weightPrepareReadCS (phaseWeightPrepareView run) j
      rationalThreeLabelRotationData j cs.1 cs.2 =
        rationalThreeLabelGateData (rationalRescaledWeights d.1 d.2.1 d.2.2) r.prepareBits j)


private theorem data_of_execution (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) (hD : 0 < binaryLSBValue ds)
    (result : BitStackConfig 7457 91)
    (hr : bitStackRun binaryPhaseWeightPrepareProgram
      (binaryPhaseWeightPrepareBudget nn ns ds ps ss qs fn fs)
      (binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs) = result) :
    result = binaryPhaseWeightPrepareOutput nn ns ds ps ss qs fn fs ∧
    phaseWeightPhaseView result = phaseWeightPhaseOutput nn ns ds ps ss fn fs ∧
    phaseWeightPrepareView result = phaseWeightPrepareOutput nn ns ds ps ss qs fn fs ∧
    result.tapes 43 = qs ∧
    0 < binaryLSBValue ((phaseWeightPrepareView result).tapes 19) ∧
    0 < binaryLSBValue ((phaseWeightPrepareView result).tapes 30) ∧
    (∀ i : Fin 91, i.val=5 ∨ i.val=8 ∨ (12 ≤ i.val ∧ i.val<17) ∨
      (20 ≤ i.val ∧ i.val<36) ∨ i.val=42 ∨ 71 ≤ i.val → result.tapes i = []) ∧
    binaryPhaseWeightPrepareProgram result.pc = .halt ∧
    (∀ extra, bitStackRun binaryPhaseWeightPrepareProgram
      (binaryPhaseWeightPrepareBudget nn ns ds ps ss qs fn fs+extra)
      (binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs) =
      binaryPhaseWeightPrepareOutput nn ns ds ps ss qs fn fs) ∧
    (∀ j, (bitStackRun binaryPhaseWeightPrepareProgram j
      (binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs)).tapes 90 = []) ∧
    (∀ j, j ≤ binaryPhaseWeightPrepareBudget nn ns ds ps ss qs fn fs →
      bitStackStoredBits (bitStackRun binaryPhaseWeightPrepareProgram j
        (binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs)) ≤
      ns.length+ds.length+ps.length+ss.length+qs.length+phaseCoefficientFieldWidth fs+7+
        binaryPhaseWeightPrepareBudget nn ns ds ps ss qs fn fs) := by
  have h := binary_phase_weight_prepare_execution
  unfold BinaryPhaseWeightPrepareContract at h
  have h' := h nn ns ds ps ss qs fn fs hD
  dsimp (config := {proj := false}) only at h'
  rw [hr] at h'
  exact h'

example : G95 := by
  unfold G95
  refine ⟨?_,?_,?_,?_⟩
  · intro nn ns ds ps ss qs fn fs hD fuel input run
    exact data_of_execution nn ns ds ps ss qs fn fs hD run rfl
  · have h := phase_weight_prepare_machine_data
    unfold PhaseWeightPrepareDataConsumer at h
    exact h
  · have h := phase_weight_prepare_machine_source_cost
    unfold PhaseWeightPrepareSourceCostConsumer at h
    exact h
  · have h := raw_lchs_phase_weight_prepare_data
    unfold RawLchsPhaseWeightPrepareConsumer at h
    exact h

/-- No integer coefficient, weight, tail, clock or rotation record is supplied. -/
example (nn : Bool) (ns ds ps ss qs : List Bool) (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) :
    ∀ i : Fin 91, i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ 44 ≤ i.val →
      (binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs).tapes i = [] := by
  intro i hi
  fin_cases i <;> first | rfl | (dsimp only at hi; omega)

private theorem actual_pair (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) (j : Fin 2) (expected : ℚ × ℚ)
    (hD : 0<binaryLSBValue ds)
    (he : let C := phaseWeightCoefficients nn ns ds ps ss fn fs
      rationalPayoffCS (rationalWeightRatio (rationalRescaledWeights (C 0 : ℚ) (C 1 : ℚ) (C 2 : ℚ)) j)
        (binaryLSBValue qs) = expected) :
    weightPrepareReadCS (phaseWeightPrepareView (bitStackRun binaryPhaseWeightPrepareProgram
      (binaryPhaseWeightPrepareBudget nn ns ds ps ss qs fn fs)
      (binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs))) j = expected := by
  have h := phase_weight_prepare_machine_data
  unfold PhaseWeightPrepareDataConsumer at h
  have hd := h nn ns ds ps ss qs fn fs hD
  dsimp (config := {proj := false}) only at hd
  exact (hd j).1.trans he

private def fields : Fin 6 → ℤ := ![1,2,2,1,3,2]
private def signs : Fin 6 → Bool := fun i => decide (fields i<0)
private def mags : Fin 6 → List Bool := fun i => (fields i).natAbs.bits

private theorem actual_reference_table :
    phaseWeightCoefficients true (2 : ℕ).bits (3 : ℕ).bits (3 : ℕ).bits (1 : ℕ).bits signs mags =
      ![30,-48,-12] := by
  funext i; fin_cases i <;> decide

/-- The same nonzero phase/table run produces |C|=(30,48,12), not an input table. -/
example : weightPrepareReadCS (phaseWeightPrepareView (bitStackRun binaryPhaseWeightPrepareProgram
    (binaryPhaseWeightPrepareBudget true (2 : ℕ).bits (3 : ℕ).bits (3 : ℕ).bits (1 : ℕ).bits
      (2 : ℕ).bits signs mags)
    (binaryPhaseWeightPrepareInput true (2 : ℕ).bits (3 : ℕ).bits (3 : ℕ).bits (1 : ℕ).bits
      (2 : ℕ).bits signs mags))) 0 = (4/5,3/5) := by
  exact actual_pair true (2 : ℕ).bits (3 : ℕ).bits (3 : ℕ).bits (1 : ℕ).bits
    (2 : ℕ).bits signs mags 0 (4/5,3/5) (by decide) (by
      dsimp (config := {proj := false}) only
      rw [actual_reference_table]
      simp [rationalWeightRatio,rationalWeightTail,rationalRescaledWeights,Fin.sum_univ_two,binary_lsb_value_bits]
      norm_num [rationalPayoffCS,rationalPayoffParameter,rationalSqrtBracket])

example : weightPrepareReadCS (phaseWeightPrepareView (bitStackRun binaryPhaseWeightPrepareProgram
    (binaryPhaseWeightPrepareBudget true (2 : ℕ).bits (3 : ℕ).bits (3 : ℕ).bits (1 : ℕ).bits
      (2 : ℕ).bits signs mags)
    (binaryPhaseWeightPrepareInput true (2 : ℕ).bits (3 : ℕ).bits (3 : ℕ).bits (1 : ℕ).bits
      (2 : ℕ).bits signs mags))) 1 = (45/53,28/53) := by
  exact actual_pair true (2 : ℕ).bits (3 : ℕ).bits (3 : ℕ).bits (1 : ℕ).bits
    (2 : ℕ).bits signs mags 1 (45/53,28/53) (by decide) (by
      dsimp (config := {proj := false}) only
      rw [actual_reference_table]
      simp [rationalWeightRatio,rationalWeightTail,rationalRescaledWeights,Fin.sum_univ_two,binary_lsb_value_bits]
      norm_num [rationalPayoffCS,rationalPayoffParameter,rationalSqrtBracket])

private theorem zero_reference_table :
    phaseWeightCoefficients true [false,false] [true,false] [false,false] [false]
      (fun _ => true) (fun _ => [false,false]) = ![0,0,0] := by
  funext i; fin_cases i <;> decide

/-- Padded negative zero needs no positive-mass promise. -/
example : weightPrepareReadCS (phaseWeightPrepareView (bitStackRun binaryPhaseWeightPrepareProgram
    (binaryPhaseWeightPrepareBudget true [false,false] [true,false] [false,false] [false] [true,false]
      (fun _ => true) (fun _ => [false,false]))
    (binaryPhaseWeightPrepareInput true [false,false] [true,false] [false,false] [false] [true,false]
      (fun _ => true) (fun _ => [false,false])))) 1 = (1,0) := by
  exact actual_pair true [false,false] [true,false] [false,false] [false] [true,false]
    (fun _ => true) (fun _ => [false,false]) 1 (1,0) (by decide) (by
      dsimp (config := {proj := false}) only
      rw [zero_reference_table]
      simp [rationalWeightRatio,rationalWeightTail,rationalRescaledWeights,Fin.sum_univ_two,binaryLSBValue]
      norm_num [rationalPayoffCS,rationalPayoffParameter,rationalSqrtBracket])

private theorem original_sources (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) (hD : 0<binaryLSBValue ds) :
    let run := bitStackRun binaryPhaseWeightPrepareProgram
      (binaryPhaseWeightPrepareBudget nn ns ds ps ss qs fn fs)
      (binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs)
    (phaseWeightPhaseView run).tapes 0 = nn::ns ∧ (phaseWeightPhaseView run).tapes 1 = ds ∧
      (∀ i : Fin 6, (phaseWeightPhaseView run).tapes ⟨36+i.val,by omega⟩ = fn i::fs i) ∧
      run.tapes 43 = qs := by
  intro run
  have hr := data_of_execution nn ns ds ps ss qs fn fs hD run rfl
  refine ⟨?_,?_,?_,hr.2.2.2.1⟩
  · rw [hr.2.1]; rfl
  · rw [hr.2.1]; rfl
  · rw [hr.2.1]; intro i; fin_cases i <;> rfl

/-- Literal padded sources are loaded exactly; retention is checked above for every raw source. -/
example :
    let input := binaryPhaseWeightPrepareInput true [false,false] [true,false] [false,false] [false] [true,false]
      (fun _ => true) (fun _ => [false,false])
    input.tapes 0 = [true,false,false] ∧ input.tapes 1 = [true,false] ∧
      (∀ i : Fin 6, input.tapes ⟨36+i.val,by omega⟩ = [true,false,false]) ∧
      input.tapes 43 = [true,false] := by
  refine ⟨rfl,rfl,?_,rfl⟩
  intro i; fin_cases i <;> rfl

end Qatlib.Tests.LCHSPhaseWeightPrepare
