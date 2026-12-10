import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePayloads
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleSearchExecution
set_option backward.isDefEq.respectTransparency false
/-! Exact unsigned and signed payload bridges for the fixed raw producer. -/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer

theorem valid_den_natAbs (x : RawScheduleFraction) (hx : x.Valid) :
    (x.den.natAbs : ℤ) = x.den := by
  rw [Int.natCast_natAbs, abs_of_pos hx]

theorem valid_den_toNat (x : RawScheduleFraction) (hx : x.Valid) :
    x.den.toNat = x.den.natAbs := by
  have h : (x.den.toNat : ℤ) = (x.den.natAbs : ℤ) :=
    (Int.toNat_of_nonneg hx.le).trans (valid_den_natAbs x hx).symm
  exact_mod_cast h

theorem valid_den_natAbs_pos (x : RawScheduleFraction) (hx : x.Valid) :
    0 < x.den.natAbs := by
  have h : (0 : ℤ) < (x.den.natAbs : ℤ) := by
    rw [valid_den_natAbs x hx]
    exact hx
  exact_mod_cast h

theorem precision_value_raw (x : RawScheduleFraction) (hx : x.Valid) :
    precisionValue x.num x.den.natAbs = (rawSchedulePrecision x).value := by
  rw [raw_schedule_precision_value x hx]
  have hd : (x.den.natAbs : ℚ) = (x.den : ℚ) := by
    have h := congrArg (fun z : ℤ => (z : ℚ)) (valid_den_natAbs x hx)
    simpa only [Int.cast_natCast] using h
  change rationalPrecisionBits ((x.num : ℚ) / (x.den.natAbs : ℚ)) =
    rationalPrecisionBits ((x.num : ℚ) / (x.den : ℚ))
  rw [hd]

def precisionFraction : Fin 6 → FractionRegister := ![32, 37, 40, 44, 51, 52]

theorem schedule_payloads_precision_value (A Ω T E Z : BinaryRationalInput) (j : Fin 6) :
    let s := schedulePayloads A Ω T E Z
    let x := s.fractions (precisionFraction j)
    precisionValue x.num x.den.natAbs = s.precisions j := by
  let s := schedulePayloads A Ω T E Z
  change precisionValue (s.fractions (precisionFraction j)).num
    (s.fractions (precisionFraction j)).den.natAbs = s.precisions j
  rw [precision_value_raw _ (schedule_payloads_valid A Ω T E Z (precisionFraction j))]
  fin_cases j
  · exact schedule_payloads_precision_0 A Ω T E Z
  · exact schedule_payloads_precision_1 A Ω T E Z
  · exact schedule_payloads_precision_2 A Ω T E Z
  · exact schedule_payloads_precision_3 A Ω T E Z
  · exact schedule_payloads_precision_4 A Ω T E Z
  · exact schedule_payloads_precision_5 A Ω T E Z

theorem schedule_payloads_ratio_nonneg (A Ω T E Z : BinaryRationalInput)
    (ha : 0 < A.value) (haw : A.value < Ω.value) :
    0 ≤ ((schedulePayloads A Ω T E Z).fractions 28).num := by
  let q := (schedulePayloads A Ω T E Z).fractions 28
  have hω : 0 < Ω.value := ha.trans haw
  have hq₀ : 0 ≤ A.value / Ω.value := (div_pos ha hω).le
  have hq₁ : A.value / Ω.value ≤ 1 := (div_le_one hω).mpr haw.le
  have hratio : 0 ≤ rationalFrequencyRatio A.value Ω.value := by
    dsimp only [rationalFrequencyRatio]
    nlinarith
  have he : q.value = rationalFrequencyRatio A.value Ω.value :=
    (raw_generated_schedule_semantics A Ω T E Z).2.1
  have hvalid : q.Valid := schedule_payloads_valid A Ω T E Z 28
  have hd : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast hvalid
  have hv : 0 ≤ (q.num : ℚ) / (q.den : ℚ) := by
    change 0 ≤ q.value
    rw [he]
    exact hratio
  have hn : 0 ≤ (q.num : ℚ) := by
    have hh := mul_nonneg hv hd.le
    rw [div_mul_cancel₀ _ (ne_of_gt hd)] at hh
    exact hh
  exact_mod_cast hn

theorem schedule_payloads_bracket_record (A Ω T E Z : BinaryRationalInput)
    (ha : 0 < A.value) (haw : A.value < Ω.value) :
    let s := schedulePayloads A Ω T E Z
    let q := s.fractions 28
    s.bracket = bracketRecord q.num.toNat q.den.toNat (s.precisions 0) := by
  let s := schedulePayloads A Ω T E Z
  let q := s.fractions 28
  have hn : (q.num.toNat : ℤ) = q.num :=
    Int.toNat_of_nonneg (schedule_payloads_ratio_nonneg A Ω T E Z ha haw)
  have hd : q.den.toNat = q.den.natAbs :=
    valid_den_toNat q (schedule_payloads_valid A Ω T E Z 28)
  change s.bracket = integerDyadicBisection (q.num.toNat : ℤ) q.den.toNat (s.precisions 0)
  rw [hn, hd]
  exact (schedule_payloads_bracket A Ω T E Z).symm

theorem schedule_payloads_bracket_properties (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    s.bracket.scale = (2 : ℤ) ^ (s.precisions 0) ∧
      0 ≤ s.bracket.low ∧ s.bracket.high = s.bracket.low + 1 ∧
      s.bracket.high ≤ s.bracket.scale := by
  let s := schedulePayloads A Ω T E Z
  let q := s.fractions 28
  have hv : q.Valid := schedule_payloads_valid A Ω T E Z 28
  have hb := integer_dyadic_generated_consumers.1 q.num q.den.natAbs
    (s.precisions 0) (valid_den_natAbs_pos q hv)
  have he : s.bracket = integerDyadicBisection q.num q.den.natAbs (s.precisions 0) :=
    (schedule_payloads_bracket A Ω T E Z).symm
  change s.bracket.scale = _ ∧ 0 ≤ s.bracket.low ∧
    s.bracket.high = s.bracket.low + 1 ∧ s.bracket.high ≤ s.bracket.scale
  rw [he]
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩

theorem schedule_payloads_bracket_nonneg (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    0 ≤ s.bracket.low ∧ 0 ≤ s.bracket.high ∧ 0 < s.bracket.scale := by
  have h := schedule_payloads_bracket_properties A Ω T E Z
  refine ⟨h.2.1, ?_, ?_⟩
  · omega
  · rw [h.1]
    positivity

theorem schedule_payloads_phase_nonneg (A Ω T E Z : BinaryRationalInput) :
    0 ≤ (schedulePayloads A Ω T E Z).phasePrecisionInt := by
  rw [schedule_payloads_phase A Ω T E Z]
  positivity

theorem schedule_payloads_retry_nonneg (A Ω T E Z : BinaryRationalInput) :
    0 ≤ (schedulePayloads A Ω T E Z).retryFuelInt := by
  rw [schedule_payloads_retry A Ω T E Z]
  positivity

theorem schedule_payloads_phase_output_cast (A Ω T E Z : BinaryRationalInput) :
    (((schedulePayloads A Ω T E Z).output.phasePrecision : ℕ) : ℤ) =
      (schedulePayloads A Ω T E Z).phasePrecisionInt :=
  Int.toNat_of_nonneg (schedule_payloads_phase_nonneg A Ω T E Z)

theorem schedule_payloads_retry_output_cast (A Ω T E Z : BinaryRationalInput) :
    (((schedulePayloads A Ω T E Z).output.retryFuel : ℕ) : ℤ) =
      (schedulePayloads A Ω T E Z).retryFuelInt :=
  Int.toNat_of_nonneg (schedule_payloads_retry_nonneg A Ω T E Z)

theorem schedule_payloads_output_fields (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    s.output.ratio = s.fractions 28 ∧ s.output.lower = s.fractions 17 ∧
    s.output.roughRadius = s.fractions 19 ∧ s.output.sensitivity = s.fractions 25 ∧
    s.output.frequency = s.fractions 34 ∧ s.output.phaseArgument = s.fractions 35 ∧
    s.output.tightLower = s.fractions 46 ∧ s.output.tightRadius = s.fractions 49 ∧
    s.output.frequencyBits = s.precisions 0 ∧ s.output.phaseScale = s.precisions 1 ∧
    s.output.prepareBits = s.precisions 3 ∧ s.output.windowBits = s.precisions 4 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
