import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedule
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleRepresentation
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerModel
set_option backward.isDefEq.respectTransparency false
/-! Proof-only names for all persistent values of the original writer DAG.
These snapshots are not machine instructions, inputs or uncharged reloads.
The actual producer is fixed independently in its frozen Model. -/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer

structure SchedulePayloads where
  fractions : Fin 53 → RawScheduleFraction
  precisions : Fin 6 → ℕ
  bracket : IntegerBisectionRecord
  phasePrecisionInt : ℤ
  retryFuelInt : ℤ
  output : RawGeneratedSchedule

def schedulePayloads (A Ω T E Z : BinaryRationalInput) :
    SchedulePayloads :=
  let a := binaryInputFraction A
  let omega := binaryInputFraction Ω
  let t := binaryInputFraction T
  let eps := binaryInputFraction E
  let zeta := binaryInputFraction Z
  let one := rawScheduleInteger 1
  let aAbs := (rawScheduleAbs a).value
  let omegaAbs := (rawScheduleAbs omega).value
  let tAbs := (rawScheduleAbs t).value
  let sumAbs := (rawScheduleAdd omegaAbs aAbs).value
  let omegaSquare := (rawScheduleMul omega omega).value
  let aSquare := (rawScheduleMul a a).value
  let gap := (rawScheduleSub omegaSquare aSquare).value
  let lower := (rawScheduleDiv gap omega).value
  let roughRatio := (rawScheduleDiv sumAbs lower).value
  let roughRadius := (rawScheduleAdd one roughRatio).value
  let timeRatio := (rawScheduleDiv tAbs lower).value
  let lowerSquare := (rawScheduleMul lower lower).value
  let inverseLowerSquare := (rawScheduleInv lowerSquare).value
  let sensitivityInner := (rawScheduleAdd timeRatio inverseLowerSquare).value
  let sensitivityProduct := (rawScheduleMul sumAbs sensitivityInner).value
  let sensitivity := (rawScheduleAdd tAbs sensitivityProduct).value
  let aOverOmega := (rawScheduleDiv a omega).value
  let ratioSquare := (rawScheduleMul aOverOmega aOverOmega).value
  let ratio := (rawScheduleSub one ratioSquare).value
  let f0 := (rawScheduleMul (rawScheduleInteger 16) omega).value
  let f1 := (rawScheduleMul f0 roughRadius).value
  let f2 := (rawScheduleMul f1 sensitivity).value
  let frequencyPrecisionArgument := (rawScheduleDiv f2 eps).value
  let frequencyBits := (rawSchedulePrecision frequencyPrecisionArgument).value
  let bracket := (rawScheduleBracket ratio frequencyBits).value
  let frequency := (rawScheduleMul omega ⟨bracket.high, bracket.scale⟩).value
  let phaseArgument := (rawScheduleMul frequency t).value
  let phaseAbs := (rawScheduleAbs phaseArgument).value
  let phaseScaleArgument := (rawScheduleMul (rawScheduleInteger 2) phaseAbs).value
  let phaseScale := (rawSchedulePrecision phaseScaleArgument).value
  let roughSquare := (rawScheduleMul roughRadius roughRadius).value
  let h0 := (rawScheduleMul (rawScheduleInteger 16) roughSquare).value
  let phaseRemainderArgument := (rawScheduleDiv h0 eps).value
  let phaseRemainder := (rawSchedulePrecision phaseRemainderArgument).value
  let twicePhaseScale := (rawScheduleCall .add (phaseScale : ℤ) phaseScale).value
  let phaseBase := (rawScheduleCall .add twicePhaseScale 2).value
  let phasePrecisionInt := (rawScheduleCall .add phaseBase phaseRemainder).value
  let roughPlusOne := (rawScheduleAdd roughRadius one).value
  let b0 := (rawScheduleMul (rawScheduleInteger 1024) roughRadius).value
  let b1 := (rawScheduleMul b0 roughPlusOne).value
  let prepareArgument := (rawScheduleDiv b1 eps).value
  let prepareBits := (rawSchedulePrecision prepareArgument).value
  let tightLower := (rawScheduleMul omega ⟨bracket.low, bracket.scale⟩).value
  let omegaPlusA := (rawScheduleAdd omega a).value
  let tightRatio := (rawScheduleDiv omegaPlusA tightLower).value
  let tightRadius := (rawScheduleAdd one tightRatio).value
  let tightSquare := (rawScheduleMul tightRadius tightRadius).value
  let windowArgument := (rawScheduleMul (rawScheduleInteger 4) tightSquare).value
  let windowBits := (rawSchedulePrecision windowArgument).value
  let retryArgument := (rawScheduleInv zeta).value
  let retryBits := (rawSchedulePrecision retryArgument).value
  let retryFuelInt := (rawScheduleCall .mul 8 retryBits).value
  let output : RawGeneratedSchedule := ⟨ratio, lower, roughRadius, sensitivity,
    frequencyBits, frequency, phaseArgument, phaseScale, phasePrecisionInt.toNat,
    prepareBits, tightLower, tightRadius, windowBits, retryFuelInt.toNat⟩
  ⟨![a, omega, t, eps, zeta, one, rawScheduleInteger 16,
    rawScheduleInteger 2, rawScheduleInteger 1024, rawScheduleInteger 4,
    aAbs, omegaAbs, tAbs, sumAbs, omegaSquare, aSquare, gap, lower,
    roughRatio, roughRadius, timeRatio, lowerSquare, inverseLowerSquare,
    sensitivityInner, sensitivityProduct, sensitivity, aOverOmega, ratioSquare,
    ratio, f0, f1, f2, frequencyPrecisionArgument, ⟨bracket.high, bracket.scale⟩,
    frequency, phaseArgument, phaseAbs, phaseScaleArgument, roughSquare,
    h0, phaseRemainderArgument, roughPlusOne, b0, b1, prepareArgument,
    ⟨bracket.low, bracket.scale⟩, tightLower, omegaPlusA, tightRatio, tightRadius,
    tightSquare, windowArgument, retryArgument],
    ![frequencyBits, phaseScale, phaseRemainder, prepareBits, windowBits, retryBits],
    bracket, phasePrecisionInt, retryFuelInt, output⟩

theorem schedule_payloads_output (A Ω T E Z : BinaryRationalInput) :
    (schedulePayloads A Ω T E Z).output =
      (computedRawSchedule A Ω T E Z).value := rfl


/-- One uniform coarse width bound for all persistent values. The
constant depends only on the fixed DAG, never on runtime inputs. -/
theorem schedule_payloads_widths :
  ∃ C : ℕ, 0 < C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    let s := (schedulePayloads A Ω T E Z)
    let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+s.output.frequencyBits+1
    (∀ i, (s.fractions i).width+1 ≤ C*W) ∧
    (∀ j, s.precisions j ≤ C*W) := by
  refine ⟨73856, by decide, ?_⟩
  intro A Ω T E Z
  let c16 := rawScheduleInteger 16
  let c2 := rawScheduleInteger 2
  let c1024 := rawScheduleInteger 1024
  let c4 := rawScheduleInteger 4
  let a := binaryInputFraction A
  let omega := binaryInputFraction Ω
  let t := binaryInputFraction T
  let eps := binaryInputFraction E
  let zeta := binaryInputFraction Z
  let one := rawScheduleInteger 1
  let aAbs := (rawScheduleAbs a).value
  let omegaAbs := (rawScheduleAbs omega).value
  let tAbs := (rawScheduleAbs t).value
  let sumAbs := (rawScheduleAdd omegaAbs aAbs).value
  let omegaSquare := (rawScheduleMul omega omega).value
  let aSquare := (rawScheduleMul a a).value
  let gap := (rawScheduleSub omegaSquare aSquare).value
  let lower := (rawScheduleDiv gap omega).value
  let roughRatio := (rawScheduleDiv sumAbs lower).value
  let roughRadius := (rawScheduleAdd one roughRatio).value
  let timeRatio := (rawScheduleDiv tAbs lower).value
  let lowerSquare := (rawScheduleMul lower lower).value
  let inverseLowerSquare := (rawScheduleInv lowerSquare).value
  let sensitivityInner := (rawScheduleAdd timeRatio inverseLowerSquare).value
  let sensitivityProduct := (rawScheduleMul sumAbs sensitivityInner).value
  let sensitivity := (rawScheduleAdd tAbs sensitivityProduct).value
  let aOverOmega := (rawScheduleDiv a omega).value
  let ratioSquare := (rawScheduleMul aOverOmega aOverOmega).value
  let ratio := (rawScheduleSub one ratioSquare).value
  let f0 := (rawScheduleMul (rawScheduleInteger 16) omega).value
  let f1 := (rawScheduleMul f0 roughRadius).value
  let f2 := (rawScheduleMul f1 sensitivity).value
  let frequencyPrecisionArgument := (rawScheduleDiv f2 eps).value
  let frequencyBits := (rawSchedulePrecision frequencyPrecisionArgument).value
  let bracket := (rawScheduleBracket ratio frequencyBits).value
  let frequency := (rawScheduleMul omega ⟨bracket.high, bracket.scale⟩).value
  let phaseArgument := (rawScheduleMul frequency t).value
  let phaseAbs := (rawScheduleAbs phaseArgument).value
  let phaseScaleArgument := (rawScheduleMul (rawScheduleInteger 2) phaseAbs).value
  let phaseScale := (rawSchedulePrecision phaseScaleArgument).value
  let roughSquare := (rawScheduleMul roughRadius roughRadius).value
  let h0 := (rawScheduleMul (rawScheduleInteger 16) roughSquare).value
  let phaseRemainderArgument := (rawScheduleDiv h0 eps).value
  let phaseRemainder := (rawSchedulePrecision phaseRemainderArgument).value
  let twicePhaseScale := (rawScheduleCall .add (phaseScale : ℤ) phaseScale).value
  let phaseBase := (rawScheduleCall .add twicePhaseScale 2).value
  let phasePrecisionInt := (rawScheduleCall .add phaseBase phaseRemainder).value
  let roughPlusOne := (rawScheduleAdd roughRadius one).value
  let b0 := (rawScheduleMul (rawScheduleInteger 1024) roughRadius).value
  let b1 := (rawScheduleMul b0 roughPlusOne).value
  let prepareArgument := (rawScheduleDiv b1 eps).value
  let prepareBits := (rawSchedulePrecision prepareArgument).value
  let tightLower := (rawScheduleMul omega ⟨bracket.low, bracket.scale⟩).value
  let omegaPlusA := (rawScheduleAdd omega a).value
  let tightRatio := (rawScheduleDiv omegaPlusA tightLower).value
  let tightRadius := (rawScheduleAdd one tightRatio).value
  let tightSquare := (rawScheduleMul tightRadius tightRadius).value
  let windowArgument := (rawScheduleMul (rawScheduleInteger 4) tightSquare).value
  let windowBits := (rawSchedulePrecision windowArgument).value
  let retryArgument := (rawScheduleInv zeta).value
  let retryBits := (rawSchedulePrecision retryArgument).value
  let retryFuelInt := (rawScheduleCall .mul 8 retryBits).value
  let high : RawScheduleFraction := ⟨bracket.high,bracket.scale⟩
  let low : RawScheduleFraction := ⟨bracket.low,bracket.scale⟩
  let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+frequencyBits+1
  have hW : 0 < W := by dsimp only [W]; omega
  have v_a : a.Valid := raw_schedule_input_valid A
  have b_a : a.width+1 ≤ 16*W := by
    have h : a.width ≤ A.bits := binary_input_fraction_width_le A
    clear * - W h
    dsimp only [W] at *
    omega
  have v_omega : omega.Valid := raw_schedule_input_valid Ω
  have b_omega : omega.width+1 ≤ 16*W := by
    have h : omega.width ≤ Ω.bits := binary_input_fraction_width_le Ω
    clear * - W h
    dsimp only [W] at *
    omega
  have v_t : t.Valid := raw_schedule_input_valid T
  have b_t : t.width+1 ≤ 16*W := by
    have h : t.width ≤ T.bits := binary_input_fraction_width_le T
    clear * - W h
    dsimp only [W] at *
    omega
  have v_eps : eps.Valid := raw_schedule_input_valid E
  have b_eps : eps.width+1 ≤ 16*W := by
    have h : eps.width ≤ E.bits := binary_input_fraction_width_le E
    clear * - W h
    dsimp only [W] at *
    omega
  have v_zeta : zeta.Valid := raw_schedule_input_valid Z
  have b_zeta : zeta.width+1 ≤ 16*W := by
    have h : zeta.width ≤ Z.bits := binary_input_fraction_width_le Z
    clear * - W h
    dsimp only [W] at *
    omega
  have v_one : one.Valid := raw_schedule_integer_valid 1
  have b_one : one.width+1 ≤ 16*W := by
    have hv : one.width+1 = 2 := by decide
    rw [hv]
    clear * - hW
    omega
  have v_c16 : c16.Valid := raw_schedule_integer_valid 16
  have b_c16 : c16.width+1 ≤ 16*W := by
    have hv : c16.width+1 = 6 := by decide
    rw [hv]
    clear * - hW
    omega
  have v_c2 : c2.Valid := raw_schedule_integer_valid 2
  have b_c2 : c2.width+1 ≤ 16*W := by
    have hv : c2.width+1 = 3 := by decide
    rw [hv]
    clear * - hW
    omega
  have v_c1024 : c1024.Valid := raw_schedule_integer_valid 1024
  have b_c1024 : c1024.width+1 ≤ 16*W := by
    have hv : c1024.width+1 = 12 := by decide
    rw [hv]
    clear * - hW
    omega
  have v_c4 : c4.Valid := raw_schedule_integer_valid 4
  have b_c4 : c4.width+1 ≤ 16*W := by
    have hv : c4.width+1 = 4 := by decide
    rw [hv]
    clear * - hW
    omega
  have v_aAbs : aAbs.Valid := raw_schedule_abs_valid a v_a
  have b_aAbs : aAbs.width+1 ≤ 32*W := by
    have h : aAbs.width ≤ a.width+1 := (raw_schedule_abs_work a).1
    clear * - hW h b_a
    omega
  have v_omegaAbs : omegaAbs.Valid := raw_schedule_abs_valid omega v_omega
  have b_omegaAbs : omegaAbs.width+1 ≤ 32*W := by
    have h : omegaAbs.width ≤ omega.width+1 := (raw_schedule_abs_work omega).1
    clear * - hW h b_omega
    omega
  have v_tAbs : tAbs.Valid := raw_schedule_abs_valid t v_t
  have b_tAbs : tAbs.width+1 ≤ 32*W := by
    have h : tAbs.width ≤ t.width+1 := (raw_schedule_abs_work t).1
    clear * - hW h b_t
    omega
  have v_sumAbs : sumAbs.Valid := raw_schedule_add_valid omegaAbs aAbs v_omegaAbs v_aAbs
  have b_sumAbs : sumAbs.width+1 ≤ 128*W := by
    have h : sumAbs.width ≤ 2*(omegaAbs.width+aAbs.width+1) := (raw_schedule_add_work omegaAbs aAbs).1
    clear * - hW h b_omegaAbs b_aAbs
    omega
  have v_omegaSquare : omegaSquare.Valid := raw_schedule_mul_valid omega omega v_omega v_omega
  have b_omegaSquare : omegaSquare.width+1 ≤ 32*W := by
    have h : omegaSquare.width ≤ omega.width+omega.width+1 := (raw_schedule_mul_work omega omega).1
    clear * - hW h b_omega
    omega
  have v_aSquare : aSquare.Valid := raw_schedule_mul_valid a a v_a v_a
  have b_aSquare : aSquare.width+1 ≤ 32*W := by
    have h : aSquare.width ≤ a.width+a.width+1 := (raw_schedule_mul_work a a).1
    clear * - hW h b_a
    omega
  have v_gap : gap.Valid := raw_schedule_sub_valid omegaSquare aSquare v_omegaSquare v_aSquare
  have b_gap : gap.width+1 ≤ 128*W := by
    have h : gap.width ≤ 2*(omegaSquare.width+aSquare.width+1) := (raw_schedule_sub_work omegaSquare aSquare).1
    clear * - hW h b_omegaSquare b_aSquare
    omega
  have v_lower : lower.Valid := raw_schedule_div_valid gap omega v_gap v_omega
  have b_lower : lower.width+1 ≤ 288*W := by
    have h : lower.width ≤ gap.width+omega.width+2 := (raw_schedule_div_work gap omega).1
    clear * - hW h b_gap b_omega
    omega
  have v_roughRatio : roughRatio.Valid := raw_schedule_div_valid sumAbs lower v_sumAbs v_lower
  have b_roughRatio : roughRatio.width+1 ≤ 832*W := by
    have h : roughRatio.width ≤ sumAbs.width+lower.width+2 := (raw_schedule_div_work sumAbs lower).1
    clear * - hW h b_sumAbs b_lower
    omega
  have v_roughRadius : roughRadius.Valid := raw_schedule_add_valid one roughRatio v_one v_roughRatio
  have b_roughRadius : roughRadius.width+1 ≤ 1696*W := by
    have h : roughRadius.width ≤ 2*(one.width+roughRatio.width+1) := (raw_schedule_add_work one roughRatio).1
    clear * - hW h b_one b_roughRatio
    omega
  have v_timeRatio : timeRatio.Valid := raw_schedule_div_valid tAbs lower v_tAbs v_lower
  have b_timeRatio : timeRatio.width+1 ≤ 640*W := by
    have h : timeRatio.width ≤ tAbs.width+lower.width+2 := (raw_schedule_div_work tAbs lower).1
    clear * - hW h b_tAbs b_lower
    omega
  have v_lowerSquare : lowerSquare.Valid := raw_schedule_mul_valid lower lower v_lower v_lower
  have b_lowerSquare : lowerSquare.width+1 ≤ 576*W := by
    have h : lowerSquare.width ≤ lower.width+lower.width+1 := (raw_schedule_mul_work lower lower).1
    clear * - hW h b_lower
    omega
  have v_inverseLowerSquare : inverseLowerSquare.Valid := raw_schedule_inv_valid lowerSquare v_lowerSquare
  have b_inverseLowerSquare : inverseLowerSquare.width+1 ≤ 1152*W := by
    have h : inverseLowerSquare.width ≤ lowerSquare.width+1 := (raw_schedule_inv_work lowerSquare).1
    clear * - hW h b_lowerSquare
    omega
  have v_sensitivityInner : sensitivityInner.Valid := raw_schedule_add_valid timeRatio inverseLowerSquare v_timeRatio v_inverseLowerSquare
  have b_sensitivityInner : sensitivityInner.width+1 ≤ 3584*W := by
    have h : sensitivityInner.width ≤ 2*(timeRatio.width+inverseLowerSquare.width+1) := (raw_schedule_add_work timeRatio inverseLowerSquare).1
    clear * - hW h b_timeRatio b_inverseLowerSquare
    omega
  have v_sensitivityProduct : sensitivityProduct.Valid := raw_schedule_mul_valid sumAbs sensitivityInner v_sumAbs v_sensitivityInner
  have b_sensitivityProduct : sensitivityProduct.width+1 ≤ 3712*W := by
    have h : sensitivityProduct.width ≤ sumAbs.width+sensitivityInner.width+1 := (raw_schedule_mul_work sumAbs sensitivityInner).1
    clear * - hW h b_sumAbs b_sensitivityInner
    omega
  have v_sensitivity : sensitivity.Valid := raw_schedule_add_valid tAbs sensitivityProduct v_tAbs v_sensitivityProduct
  have b_sensitivity : sensitivity.width+1 ≤ 7488*W := by
    have h : sensitivity.width ≤ 2*(tAbs.width+sensitivityProduct.width+1) := (raw_schedule_add_work tAbs sensitivityProduct).1
    clear * - hW h b_tAbs b_sensitivityProduct
    omega
  have v_aOverOmega : aOverOmega.Valid := raw_schedule_div_valid a omega v_a v_omega
  have b_aOverOmega : aOverOmega.width+1 ≤ 64*W := by
    have h : aOverOmega.width ≤ a.width+omega.width+2 := (raw_schedule_div_work a omega).1
    clear * - hW h b_a b_omega
    omega
  have v_ratioSquare : ratioSquare.Valid := raw_schedule_mul_valid aOverOmega aOverOmega v_aOverOmega v_aOverOmega
  have b_ratioSquare : ratioSquare.width+1 ≤ 128*W := by
    have h : ratioSquare.width ≤ aOverOmega.width+aOverOmega.width+1 := (raw_schedule_mul_work aOverOmega aOverOmega).1
    clear * - hW h b_aOverOmega
    omega
  have v_ratio : ratio.Valid := raw_schedule_sub_valid one ratioSquare v_one v_ratioSquare
  have b_ratio : ratio.width+1 ≤ 288*W := by
    have h : ratio.width ≤ 2*(one.width+ratioSquare.width+1) := (raw_schedule_sub_work one ratioSquare).1
    clear * - hW h b_one b_ratioSquare
    omega
  have v_f0 : f0.Valid := raw_schedule_mul_valid c16 omega v_c16 v_omega
  have b_f0 : f0.width+1 ≤ 32*W := by
    have h : f0.width ≤ c16.width+omega.width+1 := (raw_schedule_mul_work c16 omega).1
    clear * - hW h b_c16 b_omega
    omega
  have v_f1 : f1.Valid := raw_schedule_mul_valid f0 roughRadius v_f0 v_roughRadius
  have b_f1 : f1.width+1 ≤ 1728*W := by
    have h : f1.width ≤ f0.width+roughRadius.width+1 := (raw_schedule_mul_work f0 roughRadius).1
    clear * - hW h b_f0 b_roughRadius
    omega
  have v_f2 : f2.Valid := raw_schedule_mul_valid f1 sensitivity v_f1 v_sensitivity
  have b_f2 : f2.width+1 ≤ 9216*W := by
    have h : f2.width ≤ f1.width+sensitivity.width+1 := (raw_schedule_mul_work f1 sensitivity).1
    clear * - hW h b_f1 b_sensitivity
    omega
  have v_frequencyPrecisionArgument : frequencyPrecisionArgument.Valid := raw_schedule_div_valid f2 eps v_f2 v_eps
  have b_frequencyPrecisionArgument : frequencyPrecisionArgument.width+1 ≤ 18464*W := by
    have h : frequencyPrecisionArgument.width ≤ f2.width+eps.width+2 := (raw_schedule_div_work f2 eps).1
    clear * - hW h b_f2 b_eps
    omega
  have v_high : high.Valid := raw_schedule_bracket_high_valid ratio v_ratio frequencyBits
  have b_high : high.width+1 ≤ 2*W := by
    have h : high.width ≤ frequencyBits+1 :=
      (raw_schedule_bracket_work ratio v_ratio frequencyBits).1
    clear * - W h
    dsimp only [W] at *
    omega
  have v_frequency : frequency.Valid := raw_schedule_mul_valid omega high v_omega v_high
  have b_frequency : frequency.width+1 ≤ 18*W := by
    have h : frequency.width ≤ omega.width+high.width+1 := (raw_schedule_mul_work omega high).1
    clear * - hW h b_omega b_high
    omega
  have v_phaseArgument : phaseArgument.Valid := raw_schedule_mul_valid frequency t v_frequency v_t
  have b_phaseArgument : phaseArgument.width+1 ≤ 34*W := by
    have h : phaseArgument.width ≤ frequency.width+t.width+1 := (raw_schedule_mul_work frequency t).1
    clear * - hW h b_frequency b_t
    omega
  have v_phaseAbs : phaseAbs.Valid := raw_schedule_abs_valid phaseArgument v_phaseArgument
  have b_phaseAbs : phaseAbs.width+1 ≤ 68*W := by
    have h : phaseAbs.width ≤ phaseArgument.width+1 := (raw_schedule_abs_work phaseArgument).1
    clear * - hW h b_phaseArgument
    omega
  have v_phaseScaleArgument : phaseScaleArgument.Valid := raw_schedule_mul_valid c2 phaseAbs v_c2 v_phaseAbs
  have b_phaseScaleArgument : phaseScaleArgument.width+1 ≤ 84*W := by
    have h : phaseScaleArgument.width ≤ c2.width+phaseAbs.width+1 := (raw_schedule_mul_work c2 phaseAbs).1
    clear * - hW h b_c2 b_phaseAbs
    omega
  have v_roughSquare : roughSquare.Valid := raw_schedule_mul_valid roughRadius roughRadius v_roughRadius v_roughRadius
  have b_roughSquare : roughSquare.width+1 ≤ 3392*W := by
    have h : roughSquare.width ≤ roughRadius.width+roughRadius.width+1 := (raw_schedule_mul_work roughRadius roughRadius).1
    clear * - hW h b_roughRadius
    omega
  have v_h0 : h0.Valid := raw_schedule_mul_valid c16 roughSquare v_c16 v_roughSquare
  have b_h0 : h0.width+1 ≤ 3408*W := by
    have h : h0.width ≤ c16.width+roughSquare.width+1 := (raw_schedule_mul_work c16 roughSquare).1
    clear * - hW h b_c16 b_roughSquare
    omega
  have v_phaseRemainderArgument : phaseRemainderArgument.Valid := raw_schedule_div_valid h0 eps v_h0 v_eps
  have b_phaseRemainderArgument : phaseRemainderArgument.width+1 ≤ 6848*W := by
    have h : phaseRemainderArgument.width ≤ h0.width+eps.width+2 := (raw_schedule_div_work h0 eps).1
    clear * - hW h b_h0 b_eps
    omega
  have v_roughPlusOne : roughPlusOne.Valid := raw_schedule_add_valid roughRadius one v_roughRadius v_one
  have b_roughPlusOne : roughPlusOne.width+1 ≤ 3424*W := by
    have h : roughPlusOne.width ≤ 2*(roughRadius.width+one.width+1) := (raw_schedule_add_work roughRadius one).1
    clear * - hW h b_roughRadius b_one
    omega
  have v_b0 : b0.Valid := raw_schedule_mul_valid c1024 roughRadius v_c1024 v_roughRadius
  have b_b0 : b0.width+1 ≤ 1712*W := by
    have h : b0.width ≤ c1024.width+roughRadius.width+1 := (raw_schedule_mul_work c1024 roughRadius).1
    clear * - hW h b_c1024 b_roughRadius
    omega
  have v_b1 : b1.Valid := raw_schedule_mul_valid b0 roughPlusOne v_b0 v_roughPlusOne
  have b_b1 : b1.width+1 ≤ 5136*W := by
    have h : b1.width ≤ b0.width+roughPlusOne.width+1 := (raw_schedule_mul_work b0 roughPlusOne).1
    clear * - hW h b_b0 b_roughPlusOne
    omega
  have v_prepareArgument : prepareArgument.Valid := raw_schedule_div_valid b1 eps v_b1 v_eps
  have b_prepareArgument : prepareArgument.width+1 ≤ 10304*W := by
    have h : prepareArgument.width ≤ b1.width+eps.width+2 := (raw_schedule_div_work b1 eps).1
    clear * - hW h b_b1 b_eps
    omega
  have v_low : low.Valid := raw_schedule_bracket_low_valid ratio v_ratio frequencyBits
  have b_low : low.width+1 ≤ 2*W := by
    have h : low.width ≤ frequencyBits+1 :=
      (raw_schedule_bracket_work ratio v_ratio frequencyBits).2.1
    clear * - W h
    dsimp only [W] at *
    omega
  have v_tightLower : tightLower.Valid := raw_schedule_mul_valid omega low v_omega v_low
  have b_tightLower : tightLower.width+1 ≤ 18*W := by
    have h : tightLower.width ≤ omega.width+low.width+1 := (raw_schedule_mul_work omega low).1
    clear * - hW h b_omega b_low
    omega
  have v_omegaPlusA : omegaPlusA.Valid := raw_schedule_add_valid omega a v_omega v_a
  have b_omegaPlusA : omegaPlusA.width+1 ≤ 64*W := by
    have h : omegaPlusA.width ≤ 2*(omega.width+a.width+1) := (raw_schedule_add_work omega a).1
    clear * - hW h b_omega b_a
    omega
  have v_tightRatio : tightRatio.Valid := raw_schedule_div_valid omegaPlusA tightLower v_omegaPlusA v_tightLower
  have b_tightRatio : tightRatio.width+1 ≤ 164*W := by
    have h : tightRatio.width ≤ omegaPlusA.width+tightLower.width+2 := (raw_schedule_div_work omegaPlusA tightLower).1
    clear * - hW h b_omegaPlusA b_tightLower
    omega
  have v_tightRadius : tightRadius.Valid := raw_schedule_add_valid one tightRatio v_one v_tightRatio
  have b_tightRadius : tightRadius.width+1 ≤ 360*W := by
    have h : tightRadius.width ≤ 2*(one.width+tightRatio.width+1) := (raw_schedule_add_work one tightRatio).1
    clear * - hW h b_one b_tightRatio
    omega
  have v_tightSquare : tightSquare.Valid := raw_schedule_mul_valid tightRadius tightRadius v_tightRadius v_tightRadius
  have b_tightSquare : tightSquare.width+1 ≤ 720*W := by
    have h : tightSquare.width ≤ tightRadius.width+tightRadius.width+1 := (raw_schedule_mul_work tightRadius tightRadius).1
    clear * - hW h b_tightRadius
    omega
  have v_windowArgument : windowArgument.Valid := raw_schedule_mul_valid c4 tightSquare v_c4 v_tightSquare
  have b_windowArgument : windowArgument.width+1 ≤ 736*W := by
    have h : windowArgument.width ≤ c4.width+tightSquare.width+1 := (raw_schedule_mul_work c4 tightSquare).1
    clear * - hW h b_c4 b_tightSquare
    omega
  have v_retryArgument : retryArgument.Valid := raw_schedule_inv_valid zeta v_zeta
  have b_retryArgument : retryArgument.width+1 ≤ 32*W := by
    have h : retryArgument.width ≤ zeta.width+1 := (raw_schedule_inv_work zeta).1
    clear * - hW h b_zeta
    omega
  have b_frequencyBits : frequencyBits ≤ 73856*W := by
    have h : frequencyBits ≤ 4*frequencyPrecisionArgument.width+4 := (raw_schedule_precision_work frequencyPrecisionArgument v_frequencyPrecisionArgument).1
    clear * - hW h b_frequencyPrecisionArgument
    omega
  have b_phaseScale : phaseScale ≤ 336*W := by
    have h : phaseScale ≤ 4*phaseScaleArgument.width+4 := (raw_schedule_precision_work phaseScaleArgument v_phaseScaleArgument).1
    clear * - hW h b_phaseScaleArgument
    omega
  have b_phaseRemainder : phaseRemainder ≤ 27392*W := by
    have h : phaseRemainder ≤ 4*phaseRemainderArgument.width+4 := (raw_schedule_precision_work phaseRemainderArgument v_phaseRemainderArgument).1
    clear * - hW h b_phaseRemainderArgument
    omega
  have b_prepareBits : prepareBits ≤ 41216*W := by
    have h : prepareBits ≤ 4*prepareArgument.width+4 := (raw_schedule_precision_work prepareArgument v_prepareArgument).1
    clear * - hW h b_prepareArgument
    omega
  have b_windowBits : windowBits ≤ 2944*W := by
    have h : windowBits ≤ 4*windowArgument.width+4 := (raw_schedule_precision_work windowArgument v_windowArgument).1
    clear * - hW h b_windowArgument
    omega
  have b_retryBits : retryBits ≤ 128*W := by
    have h : retryBits ≤ 4*retryArgument.width+4 := (raw_schedule_precision_work retryArgument v_retryArgument).1
    clear * - hW h b_retryArgument
    omega
  change (∀ i : Fin 53,
    (( ![a, omega, t, eps, zeta, one, c16, c2, c1024, c4, aAbs, omegaAbs, tAbs, sumAbs, omegaSquare, aSquare, gap, lower, roughRatio, roughRadius, timeRatio, lowerSquare, inverseLowerSquare, sensitivityInner, sensitivityProduct, sensitivity, aOverOmega, ratioSquare, ratio, f0, f1, f2, frequencyPrecisionArgument, high, frequency, phaseArgument, phaseAbs, phaseScaleArgument, roughSquare, h0, phaseRemainderArgument, roughPlusOne, b0, b1, prepareArgument, low, tightLower, omegaPlusA, tightRatio, tightRadius, tightSquare, windowArgument, retryArgument] : Fin 53 → RawScheduleFraction) i).width+1 ≤ 73856*W) ∧
    (∀ j : Fin 6,
      (( ![frequencyBits, phaseScale, phaseRemainder, prepareBits, windowBits, retryBits] : Fin 6 → ℕ) j) ≤ 73856*W)
  constructor
  · intro i
    fin_cases i
    · change a.width+1 ≤ 73856*W
      exact b_a.trans (Nat.mul_le_mul_right W (show 16 ≤ 73856 from by decide))
    · change omega.width+1 ≤ 73856*W
      exact b_omega.trans (Nat.mul_le_mul_right W (show 16 ≤ 73856 from by decide))
    · change t.width+1 ≤ 73856*W
      exact b_t.trans (Nat.mul_le_mul_right W (show 16 ≤ 73856 from by decide))
    · change eps.width+1 ≤ 73856*W
      exact b_eps.trans (Nat.mul_le_mul_right W (show 16 ≤ 73856 from by decide))
    · change zeta.width+1 ≤ 73856*W
      exact b_zeta.trans (Nat.mul_le_mul_right W (show 16 ≤ 73856 from by decide))
    · change one.width+1 ≤ 73856*W
      exact b_one.trans (Nat.mul_le_mul_right W (show 16 ≤ 73856 from by decide))
    · change c16.width+1 ≤ 73856*W
      exact b_c16.trans (Nat.mul_le_mul_right W (show 16 ≤ 73856 from by decide))
    · change c2.width+1 ≤ 73856*W
      exact b_c2.trans (Nat.mul_le_mul_right W (show 16 ≤ 73856 from by decide))
    · change c1024.width+1 ≤ 73856*W
      exact b_c1024.trans (Nat.mul_le_mul_right W (show 16 ≤ 73856 from by decide))
    · change c4.width+1 ≤ 73856*W
      exact b_c4.trans (Nat.mul_le_mul_right W (show 16 ≤ 73856 from by decide))
    · change aAbs.width+1 ≤ 73856*W
      exact b_aAbs.trans (Nat.mul_le_mul_right W (show 32 ≤ 73856 from by decide))
    · change omegaAbs.width+1 ≤ 73856*W
      exact b_omegaAbs.trans (Nat.mul_le_mul_right W (show 32 ≤ 73856 from by decide))
    · change tAbs.width+1 ≤ 73856*W
      exact b_tAbs.trans (Nat.mul_le_mul_right W (show 32 ≤ 73856 from by decide))
    · change sumAbs.width+1 ≤ 73856*W
      exact b_sumAbs.trans (Nat.mul_le_mul_right W (show 128 ≤ 73856 from by decide))
    · change omegaSquare.width+1 ≤ 73856*W
      exact b_omegaSquare.trans (Nat.mul_le_mul_right W (show 32 ≤ 73856 from by decide))
    · change aSquare.width+1 ≤ 73856*W
      exact b_aSquare.trans (Nat.mul_le_mul_right W (show 32 ≤ 73856 from by decide))
    · change gap.width+1 ≤ 73856*W
      exact b_gap.trans (Nat.mul_le_mul_right W (show 128 ≤ 73856 from by decide))
    · change lower.width+1 ≤ 73856*W
      exact b_lower.trans (Nat.mul_le_mul_right W (show 288 ≤ 73856 from by decide))
    · change roughRatio.width+1 ≤ 73856*W
      exact b_roughRatio.trans (Nat.mul_le_mul_right W (show 832 ≤ 73856 from by decide))
    · change roughRadius.width+1 ≤ 73856*W
      exact b_roughRadius.trans (Nat.mul_le_mul_right W (show 1696 ≤ 73856 from by decide))
    · change timeRatio.width+1 ≤ 73856*W
      exact b_timeRatio.trans (Nat.mul_le_mul_right W (show 640 ≤ 73856 from by decide))
    · change lowerSquare.width+1 ≤ 73856*W
      exact b_lowerSquare.trans (Nat.mul_le_mul_right W (show 576 ≤ 73856 from by decide))
    · change inverseLowerSquare.width+1 ≤ 73856*W
      exact b_inverseLowerSquare.trans (Nat.mul_le_mul_right W (show 1152 ≤ 73856 from by decide))
    · change sensitivityInner.width+1 ≤ 73856*W
      exact b_sensitivityInner.trans (Nat.mul_le_mul_right W (show 3584 ≤ 73856 from by decide))
    · change sensitivityProduct.width+1 ≤ 73856*W
      exact b_sensitivityProduct.trans (Nat.mul_le_mul_right W (show 3712 ≤ 73856 from by decide))
    · change sensitivity.width+1 ≤ 73856*W
      exact b_sensitivity.trans (Nat.mul_le_mul_right W (show 7488 ≤ 73856 from by decide))
    · change aOverOmega.width+1 ≤ 73856*W
      exact b_aOverOmega.trans (Nat.mul_le_mul_right W (show 64 ≤ 73856 from by decide))
    · change ratioSquare.width+1 ≤ 73856*W
      exact b_ratioSquare.trans (Nat.mul_le_mul_right W (show 128 ≤ 73856 from by decide))
    · change ratio.width+1 ≤ 73856*W
      exact b_ratio.trans (Nat.mul_le_mul_right W (show 288 ≤ 73856 from by decide))
    · change f0.width+1 ≤ 73856*W
      exact b_f0.trans (Nat.mul_le_mul_right W (show 32 ≤ 73856 from by decide))
    · change f1.width+1 ≤ 73856*W
      exact b_f1.trans (Nat.mul_le_mul_right W (show 1728 ≤ 73856 from by decide))
    · change f2.width+1 ≤ 73856*W
      exact b_f2.trans (Nat.mul_le_mul_right W (show 9216 ≤ 73856 from by decide))
    · change frequencyPrecisionArgument.width+1 ≤ 73856*W
      exact b_frequencyPrecisionArgument.trans (Nat.mul_le_mul_right W (show 18464 ≤ 73856 from by decide))
    · change high.width+1 ≤ 73856*W
      exact b_high.trans (Nat.mul_le_mul_right W (show 2 ≤ 73856 from by decide))
    · change frequency.width+1 ≤ 73856*W
      exact b_frequency.trans (Nat.mul_le_mul_right W (show 18 ≤ 73856 from by decide))
    · change phaseArgument.width+1 ≤ 73856*W
      exact b_phaseArgument.trans (Nat.mul_le_mul_right W (show 34 ≤ 73856 from by decide))
    · change phaseAbs.width+1 ≤ 73856*W
      exact b_phaseAbs.trans (Nat.mul_le_mul_right W (show 68 ≤ 73856 from by decide))
    · change phaseScaleArgument.width+1 ≤ 73856*W
      exact b_phaseScaleArgument.trans (Nat.mul_le_mul_right W (show 84 ≤ 73856 from by decide))
    · change roughSquare.width+1 ≤ 73856*W
      exact b_roughSquare.trans (Nat.mul_le_mul_right W (show 3392 ≤ 73856 from by decide))
    · change h0.width+1 ≤ 73856*W
      exact b_h0.trans (Nat.mul_le_mul_right W (show 3408 ≤ 73856 from by decide))
    · change phaseRemainderArgument.width+1 ≤ 73856*W
      exact b_phaseRemainderArgument.trans (Nat.mul_le_mul_right W (show 6848 ≤ 73856 from by decide))
    · change roughPlusOne.width+1 ≤ 73856*W
      exact b_roughPlusOne.trans (Nat.mul_le_mul_right W (show 3424 ≤ 73856 from by decide))
    · change b0.width+1 ≤ 73856*W
      exact b_b0.trans (Nat.mul_le_mul_right W (show 1712 ≤ 73856 from by decide))
    · change b1.width+1 ≤ 73856*W
      exact b_b1.trans (Nat.mul_le_mul_right W (show 5136 ≤ 73856 from by decide))
    · change prepareArgument.width+1 ≤ 73856*W
      exact b_prepareArgument.trans (Nat.mul_le_mul_right W (show 10304 ≤ 73856 from by decide))
    · change low.width+1 ≤ 73856*W
      exact b_low.trans (Nat.mul_le_mul_right W (show 2 ≤ 73856 from by decide))
    · change tightLower.width+1 ≤ 73856*W
      exact b_tightLower.trans (Nat.mul_le_mul_right W (show 18 ≤ 73856 from by decide))
    · change omegaPlusA.width+1 ≤ 73856*W
      exact b_omegaPlusA.trans (Nat.mul_le_mul_right W (show 64 ≤ 73856 from by decide))
    · change tightRatio.width+1 ≤ 73856*W
      exact b_tightRatio.trans (Nat.mul_le_mul_right W (show 164 ≤ 73856 from by decide))
    · change tightRadius.width+1 ≤ 73856*W
      exact b_tightRadius.trans (Nat.mul_le_mul_right W (show 360 ≤ 73856 from by decide))
    · change tightSquare.width+1 ≤ 73856*W
      exact b_tightSquare.trans (Nat.mul_le_mul_right W (show 720 ≤ 73856 from by decide))
    · change windowArgument.width+1 ≤ 73856*W
      exact b_windowArgument.trans (Nat.mul_le_mul_right W (show 736 ≤ 73856 from by decide))
    · change retryArgument.width+1 ≤ 73856*W
      exact b_retryArgument.trans (Nat.mul_le_mul_right W (show 32 ≤ 73856 from by decide))
  · intro j
    fin_cases j
    · change frequencyBits ≤ 73856*W
      exact b_frequencyBits.trans (Nat.mul_le_mul_right W (show 73856 ≤ 73856 from by decide))
    · change phaseScale ≤ 73856*W
      exact b_phaseScale.trans (Nat.mul_le_mul_right W (show 336 ≤ 73856 from by decide))
    · change phaseRemainder ≤ 73856*W
      exact b_phaseRemainder.trans (Nat.mul_le_mul_right W (show 27392 ≤ 73856 from by decide))
    · change prepareBits ≤ 73856*W
      exact b_prepareBits.trans (Nat.mul_le_mul_right W (show 41216 ≤ 73856 from by decide))
    · change windowBits ≤ 73856*W
      exact b_windowBits.trans (Nat.mul_le_mul_right W (show 2944 ≤ 73856 from by decide))
    · change retryBits ≤ 73856*W
      exact b_retryBits.trans (Nat.mul_le_mul_right W (show 128 ≤ 73856 from by decide))


theorem schedule_payloads_valid (A Ω T E Z : BinaryRationalInput) :
    ∀ i, ((schedulePayloads A Ω T E Z).fractions i).Valid := by
  let c16 := rawScheduleInteger 16
  let c2 := rawScheduleInteger 2
  let c1024 := rawScheduleInteger 1024
  let c4 := rawScheduleInteger 4
  let a := binaryInputFraction A
  let omega := binaryInputFraction Ω
  let t := binaryInputFraction T
  let eps := binaryInputFraction E
  let zeta := binaryInputFraction Z
  let one := rawScheduleInteger 1
  let aAbs := (rawScheduleAbs a).value
  let omegaAbs := (rawScheduleAbs omega).value
  let tAbs := (rawScheduleAbs t).value
  let sumAbs := (rawScheduleAdd omegaAbs aAbs).value
  let omegaSquare := (rawScheduleMul omega omega).value
  let aSquare := (rawScheduleMul a a).value
  let gap := (rawScheduleSub omegaSquare aSquare).value
  let lower := (rawScheduleDiv gap omega).value
  let roughRatio := (rawScheduleDiv sumAbs lower).value
  let roughRadius := (rawScheduleAdd one roughRatio).value
  let timeRatio := (rawScheduleDiv tAbs lower).value
  let lowerSquare := (rawScheduleMul lower lower).value
  let inverseLowerSquare := (rawScheduleInv lowerSquare).value
  let sensitivityInner := (rawScheduleAdd timeRatio inverseLowerSquare).value
  let sensitivityProduct := (rawScheduleMul sumAbs sensitivityInner).value
  let sensitivity := (rawScheduleAdd tAbs sensitivityProduct).value
  let aOverOmega := (rawScheduleDiv a omega).value
  let ratioSquare := (rawScheduleMul aOverOmega aOverOmega).value
  let ratio := (rawScheduleSub one ratioSquare).value
  let f0 := (rawScheduleMul (rawScheduleInteger 16) omega).value
  let f1 := (rawScheduleMul f0 roughRadius).value
  let f2 := (rawScheduleMul f1 sensitivity).value
  let frequencyPrecisionArgument := (rawScheduleDiv f2 eps).value
  let frequencyBits := (rawSchedulePrecision frequencyPrecisionArgument).value
  let bracket := (rawScheduleBracket ratio frequencyBits).value
  let frequency := (rawScheduleMul omega ⟨bracket.high, bracket.scale⟩).value
  let phaseArgument := (rawScheduleMul frequency t).value
  let phaseAbs := (rawScheduleAbs phaseArgument).value
  let phaseScaleArgument := (rawScheduleMul (rawScheduleInteger 2) phaseAbs).value
  let phaseScale := (rawSchedulePrecision phaseScaleArgument).value
  let roughSquare := (rawScheduleMul roughRadius roughRadius).value
  let h0 := (rawScheduleMul (rawScheduleInteger 16) roughSquare).value
  let phaseRemainderArgument := (rawScheduleDiv h0 eps).value
  let phaseRemainder := (rawSchedulePrecision phaseRemainderArgument).value
  let twicePhaseScale := (rawScheduleCall .add (phaseScale : ℤ) phaseScale).value
  let phaseBase := (rawScheduleCall .add twicePhaseScale 2).value
  let phasePrecisionInt := (rawScheduleCall .add phaseBase phaseRemainder).value
  let roughPlusOne := (rawScheduleAdd roughRadius one).value
  let b0 := (rawScheduleMul (rawScheduleInteger 1024) roughRadius).value
  let b1 := (rawScheduleMul b0 roughPlusOne).value
  let prepareArgument := (rawScheduleDiv b1 eps).value
  let prepareBits := (rawSchedulePrecision prepareArgument).value
  let tightLower := (rawScheduleMul omega ⟨bracket.low, bracket.scale⟩).value
  let omegaPlusA := (rawScheduleAdd omega a).value
  let tightRatio := (rawScheduleDiv omegaPlusA tightLower).value
  let tightRadius := (rawScheduleAdd one tightRatio).value
  let tightSquare := (rawScheduleMul tightRadius tightRadius).value
  let windowArgument := (rawScheduleMul (rawScheduleInteger 4) tightSquare).value
  let windowBits := (rawSchedulePrecision windowArgument).value
  let retryArgument := (rawScheduleInv zeta).value
  let retryBits := (rawSchedulePrecision retryArgument).value
  let retryFuelInt := (rawScheduleCall .mul 8 retryBits).value
  let high : RawScheduleFraction := ⟨bracket.high,bracket.scale⟩
  let low : RawScheduleFraction := ⟨bracket.low,bracket.scale⟩
  have v_a : a.Valid := raw_schedule_input_valid A
  have v_omega : omega.Valid := raw_schedule_input_valid Ω
  have v_t : t.Valid := raw_schedule_input_valid T
  have v_eps : eps.Valid := raw_schedule_input_valid E
  have v_zeta : zeta.Valid := raw_schedule_input_valid Z
  have v_one : one.Valid := raw_schedule_integer_valid 1
  have v_c16 : c16.Valid := raw_schedule_integer_valid 16
  have v_c2 : c2.Valid := raw_schedule_integer_valid 2
  have v_c1024 : c1024.Valid := raw_schedule_integer_valid 1024
  have v_c4 : c4.Valid := raw_schedule_integer_valid 4
  have v_aAbs : aAbs.Valid := raw_schedule_abs_valid a v_a
  have v_omegaAbs : omegaAbs.Valid := raw_schedule_abs_valid omega v_omega
  have v_tAbs : tAbs.Valid := raw_schedule_abs_valid t v_t
  have v_sumAbs : sumAbs.Valid := raw_schedule_add_valid omegaAbs aAbs v_omegaAbs v_aAbs
  have v_omegaSquare : omegaSquare.Valid := raw_schedule_mul_valid omega omega v_omega v_omega
  have v_aSquare : aSquare.Valid := raw_schedule_mul_valid a a v_a v_a
  have v_gap : gap.Valid := raw_schedule_sub_valid omegaSquare aSquare v_omegaSquare v_aSquare
  have v_lower : lower.Valid := raw_schedule_div_valid gap omega v_gap v_omega
  have v_roughRatio : roughRatio.Valid := raw_schedule_div_valid sumAbs lower v_sumAbs v_lower
  have v_roughRadius : roughRadius.Valid := raw_schedule_add_valid one roughRatio v_one v_roughRatio
  have v_timeRatio : timeRatio.Valid := raw_schedule_div_valid tAbs lower v_tAbs v_lower
  have v_lowerSquare : lowerSquare.Valid := raw_schedule_mul_valid lower lower v_lower v_lower
  have v_inverseLowerSquare : inverseLowerSquare.Valid := raw_schedule_inv_valid lowerSquare v_lowerSquare
  have v_sensitivityInner : sensitivityInner.Valid := raw_schedule_add_valid timeRatio inverseLowerSquare v_timeRatio v_inverseLowerSquare
  have v_sensitivityProduct : sensitivityProduct.Valid := raw_schedule_mul_valid sumAbs sensitivityInner v_sumAbs v_sensitivityInner
  have v_sensitivity : sensitivity.Valid := raw_schedule_add_valid tAbs sensitivityProduct v_tAbs v_sensitivityProduct
  have v_aOverOmega : aOverOmega.Valid := raw_schedule_div_valid a omega v_a v_omega
  have v_ratioSquare : ratioSquare.Valid := raw_schedule_mul_valid aOverOmega aOverOmega v_aOverOmega v_aOverOmega
  have v_ratio : ratio.Valid := raw_schedule_sub_valid one ratioSquare v_one v_ratioSquare
  have v_f0 : f0.Valid := raw_schedule_mul_valid c16 omega v_c16 v_omega
  have v_f1 : f1.Valid := raw_schedule_mul_valid f0 roughRadius v_f0 v_roughRadius
  have v_f2 : f2.Valid := raw_schedule_mul_valid f1 sensitivity v_f1 v_sensitivity
  have v_frequencyPrecisionArgument : frequencyPrecisionArgument.Valid := raw_schedule_div_valid f2 eps v_f2 v_eps
  have v_high : high.Valid := raw_schedule_bracket_high_valid ratio v_ratio frequencyBits
  have v_frequency : frequency.Valid := raw_schedule_mul_valid omega high v_omega v_high
  have v_phaseArgument : phaseArgument.Valid := raw_schedule_mul_valid frequency t v_frequency v_t
  have v_phaseAbs : phaseAbs.Valid := raw_schedule_abs_valid phaseArgument v_phaseArgument
  have v_phaseScaleArgument : phaseScaleArgument.Valid := raw_schedule_mul_valid c2 phaseAbs v_c2 v_phaseAbs
  have v_roughSquare : roughSquare.Valid := raw_schedule_mul_valid roughRadius roughRadius v_roughRadius v_roughRadius
  have v_h0 : h0.Valid := raw_schedule_mul_valid c16 roughSquare v_c16 v_roughSquare
  have v_phaseRemainderArgument : phaseRemainderArgument.Valid := raw_schedule_div_valid h0 eps v_h0 v_eps
  have v_roughPlusOne : roughPlusOne.Valid := raw_schedule_add_valid roughRadius one v_roughRadius v_one
  have v_b0 : b0.Valid := raw_schedule_mul_valid c1024 roughRadius v_c1024 v_roughRadius
  have v_b1 : b1.Valid := raw_schedule_mul_valid b0 roughPlusOne v_b0 v_roughPlusOne
  have v_prepareArgument : prepareArgument.Valid := raw_schedule_div_valid b1 eps v_b1 v_eps
  have v_low : low.Valid := raw_schedule_bracket_low_valid ratio v_ratio frequencyBits
  have v_tightLower : tightLower.Valid := raw_schedule_mul_valid omega low v_omega v_low
  have v_omegaPlusA : omegaPlusA.Valid := raw_schedule_add_valid omega a v_omega v_a
  have v_tightRatio : tightRatio.Valid := raw_schedule_div_valid omegaPlusA tightLower v_omegaPlusA v_tightLower
  have v_tightRadius : tightRadius.Valid := raw_schedule_add_valid one tightRatio v_one v_tightRatio
  have v_tightSquare : tightSquare.Valid := raw_schedule_mul_valid tightRadius tightRadius v_tightRadius v_tightRadius
  have v_windowArgument : windowArgument.Valid := raw_schedule_mul_valid c4 tightSquare v_c4 v_tightSquare
  have v_retryArgument : retryArgument.Valid := raw_schedule_inv_valid zeta v_zeta
  intro i
  fin_cases i
  · change a.Valid
    exact v_a
  · change omega.Valid
    exact v_omega
  · change t.Valid
    exact v_t
  · change eps.Valid
    exact v_eps
  · change zeta.Valid
    exact v_zeta
  · change one.Valid
    exact v_one
  · change c16.Valid
    exact v_c16
  · change c2.Valid
    exact v_c2
  · change c1024.Valid
    exact v_c1024
  · change c4.Valid
    exact v_c4
  · change aAbs.Valid
    exact v_aAbs
  · change omegaAbs.Valid
    exact v_omegaAbs
  · change tAbs.Valid
    exact v_tAbs
  · change sumAbs.Valid
    exact v_sumAbs
  · change omegaSquare.Valid
    exact v_omegaSquare
  · change aSquare.Valid
    exact v_aSquare
  · change gap.Valid
    exact v_gap
  · change lower.Valid
    exact v_lower
  · change roughRatio.Valid
    exact v_roughRatio
  · change roughRadius.Valid
    exact v_roughRadius
  · change timeRatio.Valid
    exact v_timeRatio
  · change lowerSquare.Valid
    exact v_lowerSquare
  · change inverseLowerSquare.Valid
    exact v_inverseLowerSquare
  · change sensitivityInner.Valid
    exact v_sensitivityInner
  · change sensitivityProduct.Valid
    exact v_sensitivityProduct
  · change sensitivity.Valid
    exact v_sensitivity
  · change aOverOmega.Valid
    exact v_aOverOmega
  · change ratioSquare.Valid
    exact v_ratioSquare
  · change ratio.Valid
    exact v_ratio
  · change f0.Valid
    exact v_f0
  · change f1.Valid
    exact v_f1
  · change f2.Valid
    exact v_f2
  · change frequencyPrecisionArgument.Valid
    exact v_frequencyPrecisionArgument
  · change high.Valid
    exact v_high
  · change frequency.Valid
    exact v_frequency
  · change phaseArgument.Valid
    exact v_phaseArgument
  · change phaseAbs.Valid
    exact v_phaseAbs
  · change phaseScaleArgument.Valid
    exact v_phaseScaleArgument
  · change roughSquare.Valid
    exact v_roughSquare
  · change h0.Valid
    exact v_h0
  · change phaseRemainderArgument.Valid
    exact v_phaseRemainderArgument
  · change roughPlusOne.Valid
    exact v_roughPlusOne
  · change b0.Valid
    exact v_b0
  · change b1.Valid
    exact v_b1
  · change prepareArgument.Valid
    exact v_prepareArgument
  · change low.Valid
    exact v_low
  · change tightLower.Valid
    exact v_tightLower
  · change omegaPlusA.Valid
    exact v_omegaPlusA
  · change tightRatio.Valid
    exact v_tightRatio
  · change tightRadius.Valid
    exact v_tightRadius
  · change tightSquare.Valid
    exact v_tightSquare
  · change windowArgument.Valid
    exact v_windowArgument
  · change retryArgument.Valid
    exact v_retryArgument

theorem schedule_payloads_node_10 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleAbs (s.fractions 0)).value = s.fractions 10 := rfl

theorem schedule_payloads_node_11 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleAbs (s.fractions 1)).value = s.fractions 11 := rfl

theorem schedule_payloads_node_12 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleAbs (s.fractions 2)).value = s.fractions 12 := rfl

theorem schedule_payloads_node_13 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleAdd (s.fractions 11) (s.fractions 10)).value = s.fractions 13 := rfl

theorem schedule_payloads_node_14 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleMul (s.fractions 1) (s.fractions 1)).value = s.fractions 14 := rfl

theorem schedule_payloads_node_15 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleMul (s.fractions 0) (s.fractions 0)).value = s.fractions 15 := rfl

theorem schedule_payloads_node_16 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleSub (s.fractions 14) (s.fractions 15)).value = s.fractions 16 := rfl

theorem schedule_payloads_node_17 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleDiv (s.fractions 16) (s.fractions 1)).value = s.fractions 17 := rfl

theorem schedule_payloads_node_18 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleDiv (s.fractions 13) (s.fractions 17)).value = s.fractions 18 := rfl

theorem schedule_payloads_node_19 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleAdd (s.fractions 5) (s.fractions 18)).value = s.fractions 19 := rfl

theorem schedule_payloads_node_20 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleDiv (s.fractions 12) (s.fractions 17)).value = s.fractions 20 := rfl

theorem schedule_payloads_node_21 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleMul (s.fractions 17) (s.fractions 17)).value = s.fractions 21 := rfl

theorem schedule_payloads_node_22 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleInv (s.fractions 21)).value = s.fractions 22 := rfl

theorem schedule_payloads_node_23 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleAdd (s.fractions 20) (s.fractions 22)).value = s.fractions 23 := rfl

theorem schedule_payloads_node_24 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleMul (s.fractions 13) (s.fractions 23)).value = s.fractions 24 := rfl

theorem schedule_payloads_node_25 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleAdd (s.fractions 12) (s.fractions 24)).value = s.fractions 25 := rfl

theorem schedule_payloads_node_26 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleDiv (s.fractions 0) (s.fractions 1)).value = s.fractions 26 := rfl

theorem schedule_payloads_node_27 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleMul (s.fractions 26) (s.fractions 26)).value = s.fractions 27 := rfl

theorem schedule_payloads_node_28 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleSub (s.fractions 5) (s.fractions 27)).value = s.fractions 28 := rfl

theorem schedule_payloads_node_29 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleMul (s.fractions 6) (s.fractions 1)).value = s.fractions 29 := rfl

theorem schedule_payloads_node_30 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleMul (s.fractions 29) (s.fractions 19)).value = s.fractions 30 := rfl

theorem schedule_payloads_node_31 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleMul (s.fractions 30) (s.fractions 25)).value = s.fractions 31 := rfl

theorem schedule_payloads_node_32 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleDiv (s.fractions 31) (s.fractions 3)).value = s.fractions 32 := rfl

theorem schedule_payloads_node_33 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    ⟨s.bracket.high, s.bracket.scale⟩ = s.fractions 33 := rfl

theorem schedule_payloads_node_34 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleMul (s.fractions 1) (s.fractions 33)).value = s.fractions 34 := rfl

theorem schedule_payloads_node_35 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleMul (s.fractions 34) (s.fractions 2)).value = s.fractions 35 := rfl

theorem schedule_payloads_node_36 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleAbs (s.fractions 35)).value = s.fractions 36 := rfl

theorem schedule_payloads_node_37 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleMul (s.fractions 7) (s.fractions 36)).value = s.fractions 37 := rfl

theorem schedule_payloads_node_38 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleMul (s.fractions 19) (s.fractions 19)).value = s.fractions 38 := rfl

theorem schedule_payloads_node_39 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleMul (s.fractions 6) (s.fractions 38)).value = s.fractions 39 := rfl

theorem schedule_payloads_node_40 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleDiv (s.fractions 39) (s.fractions 3)).value = s.fractions 40 := rfl

theorem schedule_payloads_node_41 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleAdd (s.fractions 19) (s.fractions 5)).value = s.fractions 41 := rfl

theorem schedule_payloads_node_42 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleMul (s.fractions 8) (s.fractions 19)).value = s.fractions 42 := rfl

theorem schedule_payloads_node_43 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleMul (s.fractions 42) (s.fractions 41)).value = s.fractions 43 := rfl

theorem schedule_payloads_node_44 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleDiv (s.fractions 43) (s.fractions 3)).value = s.fractions 44 := rfl

theorem schedule_payloads_node_45 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    ⟨s.bracket.low, s.bracket.scale⟩ = s.fractions 45 := rfl

theorem schedule_payloads_node_46 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleMul (s.fractions 1) (s.fractions 45)).value = s.fractions 46 := rfl

theorem schedule_payloads_node_47 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleAdd (s.fractions 1) (s.fractions 0)).value = s.fractions 47 := rfl

theorem schedule_payloads_node_48 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleDiv (s.fractions 47) (s.fractions 46)).value = s.fractions 48 := rfl

theorem schedule_payloads_node_49 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleAdd (s.fractions 5) (s.fractions 48)).value = s.fractions 49 := rfl

theorem schedule_payloads_node_50 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleMul (s.fractions 49) (s.fractions 49)).value = s.fractions 50 := rfl

theorem schedule_payloads_node_51 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleMul (s.fractions 9) (s.fractions 50)).value = s.fractions 51 := rfl

theorem schedule_payloads_node_52 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleInv (s.fractions 4)).value = s.fractions 52 := rfl

theorem schedule_payloads_precision_0 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawSchedulePrecision (s.fractions 32)).value = s.precisions 0 := rfl

theorem schedule_payloads_precision_1 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawSchedulePrecision (s.fractions 37)).value = s.precisions 1 := rfl

theorem schedule_payloads_precision_2 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawSchedulePrecision (s.fractions 40)).value = s.precisions 2 := rfl

theorem schedule_payloads_precision_3 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawSchedulePrecision (s.fractions 44)).value = s.precisions 3 := rfl

theorem schedule_payloads_precision_4 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawSchedulePrecision (s.fractions 51)).value = s.precisions 4 := rfl

theorem schedule_payloads_precision_5 (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawSchedulePrecision (s.fractions 52)).value = s.precisions 5 := rfl

theorem schedule_payloads_bracket (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    (rawScheduleBracket (s.fractions 28) (s.precisions 0)).value = s.bracket := rfl

theorem schedule_payloads_phase (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    s.phasePrecisionInt = 2*(s.precisions 1 : ℤ)+2+s.precisions 2 := by
  let s := schedulePayloads A Ω T E Z
  change ((s.precisions 1 : ℤ)+(s.precisions 1 : ℤ))+2+s.precisions 2 =
    2*(s.precisions 1 : ℤ)+2+s.precisions 2
  omega

theorem schedule_payloads_retry (A Ω T E Z : BinaryRationalInput) :
    let s := schedulePayloads A Ω T E Z
    s.retryFuelInt = 8*(s.precisions 5 : ℤ) := rfl

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
