module

import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochActualModes
import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochCutoffGenerator
import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochActualSchur
import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochCellPoincare
import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochTangentialFold
import Lean.Util.CollectAxioms
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open MeasureTheory
open QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

example : ∀ (term : ℕ → ℝ) (C : ℝ), 0 ≤ C → ∀ (K n : ℕ), 0 < K →
    (∀ i : ℕ, |term (K + i + 1)| ≤ C / ((K : ℝ) + i + 1)^4) →
    |∑ i ∈ Finset.range n, term (K + i + 1)| ≤ C / (3 * (K : ℝ)^3) :=
  marked_tail_bound

-- A signed block starting at mode 2 tests the indexing and absolute-value bound.
example : |∑ i ∈ Finset.range 2, -(1 / ((1 + i + 1 : ℕ) : ℝ)^4)| ≤ (1 : ℝ) / 3 := by
  have hbound := marked_tail_bound (fun k => -(1 / (k : ℝ)^4))
    1 zero_le_one 1 2 Nat.one_pos (by
      intro i
      simp only [abs_neg, Nat.cast_add, Nat.cast_one]
      exact le_of_eq (abs_of_nonneg (by positivity)))
  simpa only [Nat.cast_one, one_pow, mul_one] using hbound

run_cmd
  for decl in [``reciprocal_fourth_step, ``marked_tail_bound] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."

#print axioms reciprocal_fourth_step
#print axioms marked_tail_bound

example (eigenvalue massErr energyErr crossApprox massApprox energyApprox : ℝ)
    (hl : 0 ≤ eigenvalue) (hm : 0 ≤ massErr) (hv : 0 < massApprox)
    (hMass : massApprox = 1 + 2 * crossApprox + massErr)
    (hEnergy : energyApprox = eigenvalue + 2 * eigenvalue * crossApprox + energyErr) :
    energyApprox / massApprox - eigenvalue ≤ energyErr / massApprox :=
  bloch_ritz_gap eigenvalue massErr energyErr crossApprox massApprox energyApprox
    hl hm hv hMass hEnergy

example (truth atNode output distance speed sampleError horizon eps : ℝ)
    (hTime : 0 ≤ horizon) (hMod : |truth - atNode| ≤ speed * distance)
    (hNode : |atNode - output| ≤ sampleError)
    (hBudget : horizon * (speed * distance + sampleError) ≤ eps) :
    horizon * |truth - output| ≤ eps :=
  bloch_between_samples truth atNode output distance speed sampleError horizon eps
    hTime hMod hNode hBudget

-- The time budget transfers a signed node error across a sampling interval.
example (frequency : ℝ) (h : |frequency - (3 : ℝ) / 2| ≤ 1 / 64) :
    (32 : ℝ) * |frequency - 95 / 64| ≤ 1 := by
  refine bloch_between_samples frequency (3 / 2) (95 / 64) (1 / 64) 1 (1 / 64) 32 1 ?_ ?_ ?_ ?_
  · norm_num
  · simpa only [one_mul] using h
  · norm_num
  · norm_num

run_cmd
  for decl in [``bloch_ritz_gap, ``bloch_between_samples] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."

#print axioms bloch_ritz_gap
#print axioms bloch_between_samples

-- The infinite series includes mode zero and a signed summable tail.
example :
    |(∑' j : ℕ, if j = 0 then (3 : ℝ) else -(1 / (j : ℝ)^4)) -
      ∑ j ∈ Finset.range (4 + 1), (if j = 0 then (3 : ℝ) else -(1 / (j : ℝ)^4))| ≤
        1 / 192 := by
  have h := marked_series_truncation
    (fun j => if j = 0 then (3 : ℝ) else -(1 / (j : ℝ)^4)) 1 zero_le_one 4
    (by decide) (by
      intro j hj
      rw [ite_eq_right (Nat.ne_of_gt hj), abs_neg, abs_of_nonneg (by positivity)])
  norm_num at h ⊢
  exact h

-- Both the node and off-node frequencies use actual infima over trial states.
example :
    (8 : ℝ) * |trialFrequency (fun _ : Unit => (0 : ℝ)) (fun _ => (2 : ℝ)) (1 / 8) - 1 / 8| ≤
      1 := by
  have h := variational_band_phase (fun _ : Unit => (0 : ℝ)) (fun _ => (2 : ℝ))
    2 (1 / 8) (1 / 16) (1 / 8) 0 8
    (by intro u; norm_num) (by
      simp only [trialFrequency, ciInf_const, zero_add, smul_eq_mul]
      norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

run_cmd
  for decl in [``marked_series_truncation, ``trialFrequency, ``trialFrequency_lipschitz,
      ``variational_band_phase] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."

#print axioms marked_series_truncation
#print axioms trialFrequency
#print axioms trialFrequency_lipschitz
#print axioms variational_band_phase


-- The circuit emitter is executable and charges both reads in each Grover
-- block plus the validation query after measurement.
example :
    (blochSearchIR 4).countP SearchInstruction.isRaw = 7 ∧ (blochSearchIR 4).length = 97 := by
  decide +kernel

example :
    readRepresentative (some (15 : Fin 16)) 15 (readRepresentative (some (15 : Fin 16)) 15 4) = 4 ∧
      (readRepresentative (some (15 : Fin 16)) 15 0).testBit 13 = true := by
  decide +kernel

example (label : Option (Fin 32)) : staticSpeedSquared label = 4097 / 2731 :=
  staticSpeedSquared_common label

-- Over the continuous cell, the corrector attains the same energy that
-- bounds every periodic trial gradient on the same material labeling.
example {M : ℕ} (label : Option (Fin M)) (tangent normal : ℝ → ℝ → ℝ)
    (slices : ∀ᵐ y ∂cellMeasure, Integrable (tangent y) cellMeasure ∧
      (∫ x, tangent y x ∂cellMeasure) = 0 ∧
      Integrable (fun x => tangentialProfile x * normalProfile label y *
        ((1 + tangent y x)^2 + (normal y x)^2)) cellMeasure)
    (energy : Integrable (fun y => ∫ x, tangentialProfile x * normalProfile label y *
      ((1 + tangent y x)^2 + (normal y x)^2) ∂cellMeasure) cellMeasure) :
    4097 / 2731 ≤ staticCellEnergy label tangent normal ∧
    staticCellEnergy label (fun _ => correctedGradient) (fun _ _ => 0) = 4097 / 2731 := by
  simpa only [staticSpeedSquared_common label] using staticCell_variational label tangent normal slices energy

run_cmd
  let names := [``normalProfile_integrable, ``normalProfile_nonnegative,
    ``staticCellEnergy, ``staticCell_variational, ``cellMeasure, ``strip, ``tangentialProfile, ``lowStart,
    ``exchangeWidth, ``normalProfile, ``normalProfile_integral, ``tangentialProfile_inverse_integral,
    ``tangentialInverse_integrable, ``correctedGradient, ``correctedGradient_zero_mean, ``static_slice_lower,
    ``static_slice_attained, ``cellCorrector, ``cellCorrector_seam, ``staticSpeedSquared,
    ``staticSpeedSquared_common, ``normalProfile_mark_mass, ``symmetric_schur_energy_bounds, ``sqrt_schur_fifth,
    ``cubic_phase_bound, ``modeKappa, ``modeFactor, ``modeAlpha,
    ``modeBeta, ``sourceMajorant, ``sourceMajorant_bound, ``SeparatedMode,
    ``zeroModeEnergy, ``modeDifference, ``separatedMode_quartic, ``separatedMode_fixed_cutoff,
    ``LowestSchur, ``LowestSchur.frequency_error, ``selected_band_phase, ``labeledEnergy,
    ``labeledCutoff, ``labeledCutoff_error, ``labeled_dispersion_error, ``single_exchange_band_certificate,
    ``SearchWire, ``SearchInstruction, ``SearchInstruction.isRaw, ``uniformIR,
    ``zeroPhaseIR, ``groverIR, ``SearchWire.offset, ``SearchInstruction.encode,
    ``searchRounds, ``blochSearchIR, ``zeroPhaseIR_counts, ``groverIR_counts,
    ``blochSearchIR_counts, ``representativeWord, ``readRepresentative, ``readRepresentative_mark,
    ``groverPlane, ``groverPlane_iterate, ``searchRounds_enclosure, ``searchRounds_success,
    ``modeSource, ``modeEnergy, ``modeCross, ``modeEnergy_cross_identity,
    ``modeCross_envelope, ``modeEnergy_envelope, ``modal_quartic_from_cross]
  for decl in names do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."
  Lean.logInfo m!"Bloch cell, mode, phase and query audit passed for {names.length} declarations."

-- The empty baseline uses the public rational layer calculation.
example : rationalZeroMode (none : Option (Fin 16)) = 2148532352 / 549957165057 := by
  decide +kernel

-- A zero denominator is rejected by executable rational replay.
example : (LayerInterval.inv ⟨1,1⟩).isNone = true := by
  decide +kernel

/-- This consumer pins the physical infimum, measured return value, common
accuracy window and shared randomized procedure in one machine-checked type. -/
private theorem strict_physical_query_separation {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (hM : 16 ≤ 2^m) (w : BlochWindow (2^m))
    (generator : SharedCutoffCertificate (2^m))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (algorithm : Ω → PhaseQueryTree)
    (hGood : ∀ label : Option (Fin (2^m)), Integrable (fun seed =>
      classicalEndpointGood (algorithm seed)
        (fun l => w.horizon / w.η^2 * (Real.sqrt (materialLowest l (w.η * w.band)) / w.η))
        w.eps label) μ)
    (hCost : Integrable (fun seed => (((algorithm seed).run
      (materialWord (none : Option (Fin (2^m))))).1.length : ℝ)) μ)
    (hCorrect : ∀ label : Option (Fin (2^m)), 2 / 3 ≤ ∫ seed,
      classicalEndpointGood (algorithm seed)
        (fun l => w.horizon / w.η^2 * (Real.sqrt (materialLowest l (w.η * w.band)) / w.η))
        w.eps label ∂μ) :
    (blochSearchIR m).countP SearchInstruction.isRaw = 2 * searchRounds (2^m) + 1 ∧
    (∀ label, 2 / 3 ≤ returnedProbability label
      (fun observed => ∀ k t : ℝ, 0 ≤ k → k ≤ w.band → 0 ≤ t → t ≤ w.horizon / w.η^2 →
        t * |Real.sqrt (materialLowest label (w.η*k)) / w.η -
          (Real.sqrt (4097 / 2731) * k + w.η^2 * ((generator.evaluate observed).coefficient : ℝ) * k^3)|
        ≤ w.eps)) ∧
    (((2^m : ℕ) : ℝ) / 3 ≤ ∫ seed, (((algorithm seed).run
      (materialWord (none : Option (Fin (2^m))))).1.length : ℝ) ∂μ) :=
  physical_query_separation (H := PhysicalEnergy) hM (actualPhysicalModeFamily (2^m)) w
    actualLowestSchur generator.evaluate μ algorithm hGood hCost hCorrect

/-- The old zero-function probe cannot witness the first normal weak mode. -/
private theorem strict_zero_mode_probe {M : ℕ} (i : Fin M) (S : SeparatedMode i 1) :
    S.empty ≠ (fun _ => 0) ∧ S.marked ≠ (fun _ => 0) := by
  constructor
  · intro hz
    exact firstMode_zero_rejected none S.emptyPeriodic (S.empty_value.trans hz) S.emptyWeak
  · intro hz
    exact firstMode_zero_rejected (some i) S.markedPeriodic (S.marked_value.trans hz) S.markedWeak

/-- Every actual odd mode rules out the zero witness without assuming any
modal data from the consumer. -/
private theorem strict_actual_odd_mode {M : ℕ} (label : Option (Fin M)) (j : ℕ)
    (hj : 0 < j) (odd : Odd j) :
    (actualNormalField label j hj).value ≠ (fun _ => 0) := by
  intro hz
  exact oddMode_zero_rejected label odd _ hz (actualNormalField_weak label j hj)

/-- The old energy-zero Schur probe cannot match the assigned empty energy. -/
private theorem strict_empty_schur_probe (M : ℕ) :
    materialModalEnergy (none : Option (Fin M)) ≠ 0 :=
  ne_of_gt (materialModalEnergy_empty_pos M)

open scoped InnerProductSpace in
/-- The constructed source of the empty material cannot vanish. -/
private theorem strict_zero_schur_source (M : ℕ) :
    physicalSchurSource (none : Option (Fin M)) ≠ 0 := by
  intro h
  exact strict_empty_schur_probe M
    (by simpa only [h,inner_zero_left] using (physicalSchurSource_energy (none : Option (Fin M))).symm)

example {m : ℕ} (hM : 16 ≤ 2^m) :
    let w := BlochWindow.unitBand (2^m) hM
    ∀ i : Fin (2^m), 2*w.eps < |physicalEndpoint w.η w.horizon w.band (some i) -
      physicalEndpoint w.η w.horizon w.band (none : Option (Fin (2^m)))| :=
  physical_endpoint_gap (H := PhysicalEnergy) (actualPhysicalModeFamily (2^m)) hM
    (BlochWindow.unitBand (2^m) hM) actualLowestSchur

open Qatlib.Foundations.PureStateMath in
/-- Changing the Z wire to a clean word bit leaves the basis state fixed,
where the published zero-address reflection changes its sign. -/
private theorem strict_wrong_wire_probe (m : ℕ) :
    let f : Reg m → ℂ := fun _ => 1
    let invert := (List.range m).map fun i => SearchInstruction.flip (.address i)
    let chain := (List.range m).map fun i =>
      SearchInstruction.toffoli (.scratch i) (.address i) (.scratch (i+1))
    coherentRun (none : Option (Fin (2^m))) (zeroPhaseIR m) (cleanLift f) ≠
      coherentRun (none : Option (Fin (2^m))) (invert ++ [.flip (.scratch 0)] ++ chain ++
        [.phase (.word 0)] ++ chain.reverse ++ [.flip (.scratch 0)] ++ invert) (cleanLift f) := by
  intro f invert chain
  rw [zeroPhaseIR_execute, zeroPhase_wrongWord_exec]
  intro he
  have ht := congrFun he (ZeroStr m, 0, fun _ => false)
  norm_num [cleanLift, wireSign, f] at ht

run_cmd
  let names := [``strict_physical_query_separation, ``strict_zero_mode_probe, ``strict_empty_schur_probe,
    ``strict_wrong_wire_probe, ``strict_actual_odd_mode, ``strict_zero_schur_source,
    ``materialLowest_eq_gauged, ``materialForm_zero_mean_coercive, ``oddTangentialMode_source,
    ``actualLowestSchur, ``physicalSchurSource_energy, ``actualPhysicalSchurCoordinates,
    ``PhysicalSchurCoordinates.toLowestSchur, ``publicCutoffInterval_sound,
    ``groverIR_execute, ``marked_return_law, ``returnedProbability_empty,
    ``labeled_dispersion_gap, ``physical_endpoint_gap, ``classical_endpoint_query_bound]
  for decl in names do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."
