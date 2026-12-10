module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochClassical
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochGap
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochSearchLaw
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochModalVariational

import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# From the returned label to the physical phase certificate

The weak solutions and the Schur representation of the variational infimum are
input obligations. The same material labels index the variational form, the
dynamic output of the tape, and the classical raw query transcript.
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

/-- The complete family uses one empty periodic weak solution per mode.
All pairwise cross tests refer to that same reference solution. -/
public structure PhysicalModeFamily (M : ℕ) where
  emptyMode : ℕ → PeriodicLineField ℝ
  emptyWeak : ∀ j, 0 < j → NormalModeEquation (none : Option (Fin M)) j (emptyMode j)
  separated : ∀ (i : Fin M) (j : ℕ), 0 < j → SeparatedMode i j
  sameEmpty : ∀ i j (hj : 0 < j), (separated i j hj).emptyPeriodic = emptyMode j

/-- Absolute empty energy is fixed by the actual weak mode solutions. -/
@[expose] public noncomputable def PhysicalModeFamily.baseline {M : ℕ} (F : PhysicalModeFamily M) : ℝ :=
  physicalEmptyBaseline (M := M) F.emptyMode

/-- The absolute zero-angle energy includes the signed perturbation from the
same weak modes on the material, in addition to the common empty baseline. -/
@[expose] public noncomputable def PhysicalModeFamily.energy {M : ℕ} (F : PhysicalModeFamily M)
    (label : Option (Fin M)) : ℝ :=
  labeledEnergy F.baseline F.separated label

/-- The energy for the evaluator keeps only the first four positive
perturbation modes and the actual zero-mode change. -/
@[expose] public noncomputable def PhysicalModeFamily.cutoff {M : ℕ} (F : PhysicalModeFamily M)
    (label : Option (Fin M)) : ℝ :=
  labeledCutoff F.baseline F.separated label

/-- Physical positive-mode pairing, padded by zero at mode zero. -/
@[expose] public noncomputable def PhysicalModeFamily.positiveEnergy {M : ℕ}
    (F : PhysicalModeFamily M) (label : Option (Fin M)) (j : ℕ) : ℝ :=
  if hj : 0 < j then
    let v := match label with
      | none => (F.emptyMode j).value
      | some i => (F.separated i j hj).marked
    modeEnergy (modeAlpha j) (modeBeta j) (normalProfile label) v
  else 0

/-- Each supplied weak solution realizes the fixed variational modal
energy for its physical coefficient. -/
public theorem PhysicalModeFamily.positiveEnergy_eq_variational {M : ℕ} (F : PhysicalModeFamily M)
    (label : Option (Fin M)) (j : ℕ) :
    F.positiveEnergy label j = if 0 < j then normalModeVariational label j else 0 := by
  by_cases hj : 0 < j
  · simp only [PhysicalModeFamily.positiveEnergy, dite_eq_left hj, ite_eq_left hj]
    cases label with
    | none => exact (normalModeVariational_eq_weak _ _ _ (F.emptyWeak j hj)).symm
    | some i =>
      change modeEnergy (modeAlpha j) (modeBeta j) (normalProfile (some i))
        (F.separated i j hj).marked = _
      rw [← (F.separated i j hj).marked_value]
      exact (normalModeVariational_eq_weak _ _ _ (F.separated i j hj).markedWeak).symm
  · simp only [PhysicalModeFamily.positiveEnergy, dite_eq_right hj, ite_eq_right hj]


/-- The positive-mode energies are summable on each actual material before
subtracting them to form the faster-decaying perturbation series. -/
public theorem PhysicalModeFamily.positiveEnergy_summable {M : ℕ} (F : PhysicalModeFamily M)
    (label : Option (Fin M)) : Summable (F.positiveEnergy label) := by
  let C : ℝ := 912 * (1/4096)^2
  have hm : Summable (fun j : ℕ => C / (j : ℝ)^4) := by
    simpa only [div_eq_mul_inv] using
      ((Real.summable_nat_pow_inv (p := 4)).2 (by decide)).mul_left C
  refine Summable.of_norm_bounded hm fun j => ?_
  rw [Real.norm_eq_abs]
  rw [F.positiveEnergy_eq_variational]
  by_cases hj : 0 < j
  · rw [ite_eq_left hj]
    exact normalModeVariational_quartic label j hj
  · rw [ite_eq_right hj, abs_zero]
    positivity

/-- The differential evaluator's represented energy is the absolute
continuous modal sum for that label. -/
public theorem PhysicalModeFamily.energy_eq_absolute {M : ℕ} (F : PhysicalModeFamily M)
    (label : Option (Fin M)) :
    F.energy label = zeroModeEnergy label + ∑' j, F.positiveEnergy label j := by
  cases label with
  | none =>
    unfold PhysicalModeFamily.energy PhysicalModeFamily.baseline labeledEnergy physicalEmptyBaseline
    congr 1
  | some i =>
    let zero := zeroModeEnergy (some i) - zeroModeEnergy (none : Option (Fin M))
    let pos := fun j => F.positiveEnergy (some i) j - F.positiveEnergy none j
    have hd (j : ℕ) :
        modeDifference i (F.separated i) j = (if j = 0 then zero else 0) + pos j := by
      by_cases hj : 0 < j
      · have hne : j ≠ 0 := Nat.ne_of_gt hj
        simp only [pos, PhysicalModeFamily.positiveEnergy, modeDifference, dite_eq_left hj,
          ite_eq_right hne, zero_add]
        rw [← (F.separated i j hj).empty_value, F.sameEmpty i j hj]
      · have hz : j = 0 := by omega
        subst j
        simp [pos, PhysicalModeFamily.positiveEnergy, modeDifference, zero]
    have hpos := (F.positiveEnergy_summable (some i)).sub (F.positiveEnergy_summable none)
    have hz : Summable (fun j : ℕ => if j = 0 then zero else 0) := (hasSum_ite_eq 0 zero).summable
    have he : F.baseline = zeroModeEnergy (none : Option (Fin M)) + ∑' j, F.positiveEnergy none j := rfl
    unfold PhysicalModeFamily.energy labeledEnergy
    simp only [he, hd]
    rw [hz.tsum_add hpos, tsum_ite_eq, show (∑' j, pos j) =
      (∑' j, F.positiveEnergy (some i) j) - ∑' j, F.positiveEnergy none j from
        (F.positiveEnergy_summable (some i)).tsum_sub (F.positiveEnergy_summable none)]
    unfold zero
    ring


/-- The weak solution data verify the modal energies, which are fixed by
the material through their variational definitions. -/
public theorem PhysicalModeFamily.energy_eq_material {M : ℕ} (F : PhysicalModeFamily M)
    (label : Option (Fin M)) : F.energy label = materialModalEnergy label := by
  rw [F.energy_eq_absolute, materialModalEnergy]
  simp only [F.positiveEnergy_eq_variational]


/-- Substitution of the weak solutions proves accuracy against the same
fixed cutoff used by the interval generator. -/
public theorem PhysicalModeFamily.cutoff_eq_material {M : ℕ} (F : PhysicalModeFamily M)
    (label : Option (Fin M)) : F.cutoff label = materialModalCutoff label := by
  have he : F.baseline = materialModalEnergy (none : Option (Fin M)) :=
    F.energy_eq_material none
  cases label with
  | none => exact he
  | some i =>
    simp only [PhysicalModeFamily.cutoff, labeledCutoff, materialModalCutoff, he]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : 0 < j
    · have hm := F.positiveEnergy_eq_variational (some i) j
      have hb := F.positiveEnergy_eq_variational none j
      simp only [PhysicalModeFamily.positiveEnergy, dite_eq_left hj, ite_eq_left hj] at hm hb
      simp only [modeDifference, materialModeDifference, dite_eq_left hj, ite_eq_left hj]
      rw [← (F.separated i j hj).empty_value, F.sameEmpty i j hj]
      exact congrArg₂ (· - ·) hm hb
    · simp only [modeDifference, materialModeDifference, dite_eq_right hj, ite_eq_right hj]


/-- Public common wave speed of the actual material family. -/
@[expose] public noncomputable def blochSpeed : ℝ := Real.sqrt (4097 / 2731)

/-- Complete long-time phase accuracy of the coefficient on the actual
periodic variational infimum, over the whole requested band and time range. -/
@[expose] public noncomputable def physicalPhaseGood {M : ℕ} (label : Option (Fin M))
    (η T₀ kmax eps : ℝ) (d : ℚ) : Prop :=
  ∀ k t : ℝ, 0 ≤ k → k ≤ kmax → 0 ≤ t → t ≤ T₀ / η^2 →
    t * |Real.sqrt (materialLowest label (η*k)) / η -
      (blochSpeed * k + η^2 * (d : ℝ) * k^3)| ≤ eps

/-- The terminal true phase used by the classical endpoint test. -/
@[expose] public noncomputable def physicalEndpoint {M : ℕ} (η T₀ kmax : ℝ)
    (label : Option (Fin M)) : ℝ :=
  T₀ / η^2 * (Real.sqrt (materialLowest label (η*kmax)) / η)

/-- A verified interval for the finite modal cutoff, plus a check on the
rational approximation to the inverse of twice the public speed. The
coefficient returned by the program is computed from these rational data. -/
public structure VerifiedCutoff {M : ℕ} (label : Option (Fin M)) where
  lo : ℚ
  hi : ℚ
  invSpeed : ℚ
  lower : (lo : ℝ) ≤ materialModalCutoff label
  upper : materialModalCutoff label ≤ (hi : ℝ)
  width : (hi : ℝ) - (lo : ℝ) ≤ 2 * (exchangeWidth M / 1048576)
  inverseError : |(((lo + hi) / 2 : ℚ) : ℝ)| * |(invSpeed : ℝ) - (2 * blochSpeed)⁻¹| ≤
    exchangeWidth M / 32768

/-- The uniform evaluator uses the midpoint of the supplied verified
interval, followed by rational arithmetic with the certified inverse speed. -/
@[expose] public def VerifiedCutoff.coefficient {M : ℕ}
    {label : Option (Fin M)} (data : VerifiedCutoff label) : ℚ :=
  -((data.lo + data.hi) / 2) * data.invSpeed

/-- The interval width and inverse-speed check give the two numerical error budgets. -/
private theorem verifiedCutoff_error {M : ℕ} {label : Option (Fin M)}
    (data : VerifiedCutoff label) :
    |materialModalCutoff label - (((data.lo + data.hi) / 2 : ℚ) : ℝ)| ≤ exchangeWidth M / 1048576 ∧
    |(data.coefficient : ℝ) + (((data.lo + data.hi) / 2 : ℚ) : ℝ) / (2 * blochSpeed)| ≤
      exchangeWidth M / 32768 := by
  constructor
  · push_cast
    exact abs_le.mpr ⟨by linarith only [data.lower, data.width], by linarith only [data.upper, data.width]⟩
  · unfold VerifiedCutoff.coefficient
    push_cast
    have h : -(((data.lo : ℝ) + (data.hi : ℝ)) / 2) * (data.invSpeed : ℝ) +
        (((data.lo : ℝ) + (data.hi : ℝ)) / 2) / (2 * blochSpeed) =
      -(((data.lo : ℝ) + (data.hi : ℝ)) / 2) * ((data.invSpeed : ℝ) - (2 * blochSpeed)⁻¹) := by
      rw [div_eq_mul_inv (((data.lo : ℝ) + (data.hi : ℝ)) / 2)]
      ring
    rw [h, abs_mul, abs_neg]
    exact_mod_cast data.inverseError

/-- The actual common static speed is at least one. -/
private theorem speed_ge_one : 1 ≤ blochSpeed := by
  unfold blochSpeed
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by norm_num)

/-- The material's baseline cannot be zero, even if every truncation
interval were computed exactly. -/
public theorem PhysicalModeFamily.baseline_pos {M : ℕ} (F : PhysicalModeFamily M) :
    0 < F.baseline := physicalEmptyBaseline_pos F.emptyMode F.emptyWeak

/-- The shared parameter window has positive horizon and band, a small-angle
constraint, and both bounds on the target phase tolerance. -/
public structure BlochWindow (M : ℕ) where
  η : ℝ
  horizon : ℝ
  band : ℝ
  eps : ℝ
  eta_pos : 0 < η
  horizon_pos : 0 < horizon
  band_pos : 0 < band
  angle : η * band ≤ 1/4
  scale : (η * band)^2 ≤ (exchangeWidth M / 512) / 256
  eps_lower : horizon * band^3 * (exchangeWidth M / 512) / 8 ≤ eps
  eps_upper : eps ≤ horizon * band^3 * (exchangeWidth M / 512) / 4

/-- Every admissible size has a nondegenerate window with unit band and
horizon and the lower endpoint of the allowed tolerance interval. -/
public noncomputable def BlochWindow.unitBand (M : ℕ) (hM : 16 ≤ M) : BlochWindow M := by
  let γ := exchangeWidth M / 512
  have hpos : 0 < M := by omega
  have hγ : 0 < γ := by unfold γ exchangeWidth; positivity
  have hγ' : γ ≤ 1 := by
    have hMR : (16 : ℝ) ≤ M := by exact_mod_cast hM
    unfold γ exchangeWidth
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 512), one_mul]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 16 * M)).2 (by linarith)
  refine ⟨Real.sqrt γ / 16, 1, 1, γ/8, by positivity, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [mul_one, div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
    have hs := Real.sqrt_le_sqrt hγ'
    rw [Real.sqrt_one] at hs
    linarith
  · rw [mul_one, div_pow, Real.sq_sqrt hγ.le]
    norm_num
    rfl
  · norm_num [γ]
  · simp only [one_pow, mul_one, one_mul]
    change γ / 8 ≤ γ / 4
    linarith only [hγ]


/-- Translate a Schur block for the actual variational infimum and the
actual modal energy to an error on its cubic expansion. -/
public theorem material_frequency_error {M : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (label : Option (Fin M)) (θ : ℝ)
    (hθ : 0 ≤ θ) (hangle : θ ≤ 1/4)
    (schur : LowestSchur (H := H) blochSpeed θ (materialLowest label θ) (materialModalEnergy label)) :
    |Real.sqrt (materialLowest label θ) -
        (blochSpeed * θ + (-(materialModalEnergy label / (2 * blochSpeed))) * θ^3)| ≤ 8 * θ^5 := by
  simpa only [neg_mul, ← sub_eq_add_neg] using schur.frequency_error speed_ge_one hθ hangle

/-- The continuous endpoint separation uses the same positive horizon and
band as the quantum guarantee. It does not use any evaluated coefficient. -/
public theorem physical_endpoint_gap {M : ℕ} {H : Option (Fin M) → Type*}
    [∀ label, NormedAddCommGroup (H label)] [∀ label, InnerProductSpace ℝ (H label)]
    (F : PhysicalModeFamily M) (hM : 16 ≤ M) (w : BlochWindow M)
    (schur : ∀ (label : Option (Fin M)) θ, 0 ≤ θ → θ ≤ 1/4 →
      LowestSchur (H := H label) blochSpeed θ (materialLowest label θ) (materialModalEnergy label)) :
    ∀ i : Fin M, 2 * w.eps < |physicalEndpoint w.η w.horizon w.band (some i) -
      physicalEndpoint w.η w.horizon w.band (none : Option (Fin M))| := by
  have hγ : 0 < exchangeWidth M / 512 := by
    have h : 0 < M := by omega
    unfold exchangeWidth
    positivity
  have hθ : 0 ≤ w.η * w.band := mul_nonneg w.eta_pos.le w.band_pos.le
  exact actual_endpoint_gap blochSpeed w.η w.horizon w.band w.eps (exchangeWidth M/512)
    (fun label θ => Real.sqrt (materialLowest label θ))
    (fun label => -(F.energy label / (2 * blochSpeed)))
    w.eta_pos w.horizon_pos w.band_pos hγ w.scale w.eps_upper
    (fun i => labeled_dispersion_gap i hM F.baseline F.separated)
    (fun l => by simpa only [F.energy_eq_material l] using
      material_frequency_error l _ hθ w.angle (schur l _ hθ w.angle))

/-- The algorithm consumes the label actually returned by the tape. The
same interval generator is used for every prospective output label. -/
public theorem physical_tape_phase {m : ℕ} {H : Option (Fin (2^m)) → Type*}
    [∀ label, NormedAddCommGroup (H label)] [∀ label, InnerProductSpace ℝ (H label)]
    (hM : 16 ≤ 2^m) (F : PhysicalModeFamily (2^m)) (w : BlochWindow (2^m))
    (schur : ∀ (label : Option (Fin (2^m))) θ, 0 ≤ θ → θ ≤ 1/4 →
      LowestSchur (H := H label) blochSpeed θ (materialLowest label θ) (materialModalEnergy label))
    (evaluate : ∀ (label : Option (Fin (2^m))), VerifiedCutoff label) :
    (blochSearchIR m).countP SearchInstruction.isRaw = 2 * searchRounds (2^m) + 1 ∧
      ∀ label, 2 / 3 ≤ returnedProbability label
        (fun observed => physicalPhaseGood label w.η w.horizon w.band w.eps
          (evaluate observed).coefficient) := by
  refine ⟨(blochSearchIR_counts m).1, ?_⟩
  apply evaluated_tape_success hM (fun label => (evaluate label).coefficient)
  intro label
  obtain ⟨hEval, hRound⟩ := verifiedCutoff_error (evaluate label)
  rw [← F.cutoff_eq_material label] at hEval
  have hd := labeled_dispersion_error F.baseline F.separated label blochSpeed speed_ge_one
    (( (evaluate label).lo + (evaluate label).hi) / 2) (evaluate label).coefficient hEval hRound
  exact selected_band_phase blochSpeed w.η w.horizon w.band w.eps (exchangeWidth (2^m) / 512)
    (materialLowest label) (-(F.energy label / (2 * blochSpeed))) (evaluate label).coefficient
    w.eta_pos w.horizon_pos.le w.band_pos.le (by unfold exchangeWidth; positivity) w.scale w.eps_lower
    (fun θ hθ hr => by simpa only [F.energy_eq_material label] using
      material_frequency_error label θ hθ (hr.trans w.angle) (schur label θ hθ (hr.trans w.angle))) hd

/-- Compare the tape and any fixed adaptive randomized classical procedure
on the same physical material oracle. The classical correctness premise is
only at the endpoint, which follows from the full phase requirement. -/
public theorem physical_query_separation {m : ℕ} {H : Option (Fin (2^m)) → Type*} {Ω : Type*}
    [∀ label, NormedAddCommGroup (H label)] [∀ label, InnerProductSpace ℝ (H label)] [MeasurableSpace Ω]
    (hM : 16 ≤ 2^m) (F : PhysicalModeFamily (2^m)) (w : BlochWindow (2^m))
    (schur : ∀ (label : Option (Fin (2^m))) θ, 0 ≤ θ → θ ≤ 1/4 →
      LowestSchur (H := H label) blochSpeed θ (materialLowest label θ) (materialModalEnergy label))
    (evaluate : ∀ (label : Option (Fin (2^m))), VerifiedCutoff label)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (algorithm : Ω → PhaseQueryTree)
    (hGood : ∀ (label : Option (Fin (2^m))), Integrable (fun seed => classicalEndpointGood (algorithm seed)
      (physicalEndpoint w.η w.horizon w.band) w.eps label) μ)
    (hCost : Integrable (fun seed => (((algorithm seed).run
      (materialWord (none : Option (Fin (2^m))))).1.length : ℝ)) μ)
    (hCorrect : ∀ (label : Option (Fin (2^m))), 2 / 3 ≤ ∫ seed, classicalEndpointGood (algorithm seed)
      (physicalEndpoint w.η w.horizon w.band) w.eps label ∂μ) :
    (blochSearchIR m).countP SearchInstruction.isRaw = 2 * searchRounds (2^m) + 1 ∧
    (∀ label, 2 / 3 ≤ returnedProbability label
      (fun observed => physicalPhaseGood label w.η w.horizon w.band w.eps (evaluate observed).coefficient)) ∧
    (((2^m : ℕ) : ℝ) / 3 ≤ ∫ seed, (((algorithm seed).run
      (materialWord (none : Option (Fin (2^m))))).1.length : ℝ) ∂μ) := by
  obtain ⟨hReads, hQuantum⟩ := physical_tape_phase (H := H) hM F w schur evaluate
  exact ⟨hReads, hQuantum, classical_endpoint_query_bound μ algorithm _ _
    (physical_endpoint_gap (H := H) F hM w schur) hGood hCost hCorrect⟩

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
