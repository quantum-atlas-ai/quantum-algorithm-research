import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleInputWidth
import QuantumAlgorithmResearch.LCHSCommutatorScaling.IntegerBisection
import QuantumAlgorithmResearch.LCHSCommutatorScaling.IntegerBisectionWidth
import Mathlib.Tactic
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! The actual unnormalized parameter front end and its integer-call ledger.
The statements below do not charge representation, control or machine bit time. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

@[simp] private theorem trace_pure_value {α : Type} (x : α) :
    (pure x : RawScheduleTrace α).value = x := rfl
@[simp] private theorem trace_pure_calls {α : Type} (x : α) :
    (pure x : RawScheduleTrace α).calls = [] := rfl
@[simp] private theorem trace_bind_value {α β : Type} (x : RawScheduleTrace α)
    (f : α → RawScheduleTrace β) : (x >>= f).value = (f x.value).value := rfl
@[simp] private theorem trace_bind_calls {α β : Type} (x : RawScheduleTrace α)
    (f : α → RawScheduleTrace β) : (x >>= f).calls = x.calls ++ (f x.value).calls := rfl

@[simp] private theorem input_valid (x : BinaryRationalInput) :
    (binaryInputFraction x).Valid := by
  change (0 : ℤ) < (x.denominator : ℤ)
  exact PosNum.cast_pos _
@[simp] private theorem input_value (x : BinaryRationalInput) :
    (binaryInputFraction x).value = x.value := by
  simp [binaryInputFraction, RawScheduleFraction.value, BinaryRationalInput.value,
    ZNum.cast_to_int, PosNum.cast_to_int]
@[simp] private theorem integer_valid (n : ℤ) : (rawScheduleInteger n).Valid := by
  change (0 : ℤ) < 1
  decide
@[simp] private theorem integer_value (n : ℤ) : (rawScheduleInteger n).value = (n : ℚ) := by
  simp [rawScheduleInteger, RawScheduleFraction.value]

@[simp] private theorem add_valid (x y : RawScheduleFraction) (hx : x.Valid) (hy : y.Valid) :
    (rawScheduleAdd x y).value.Valid := mul_pos hx hy
@[simp] private theorem sub_valid (x y : RawScheduleFraction) (hx : x.Valid) (hy : y.Valid) :
    (rawScheduleSub x y).value.Valid := mul_pos hx hy
@[simp] private theorem mul_valid (x y : RawScheduleFraction) (hx : x.Valid) (hy : y.Valid) :
    (rawScheduleMul x y).value.Valid := mul_pos hx hy

@[simp] private theorem add_value (x y : RawScheduleFraction) (hx : x.Valid) (hy : y.Valid) :
    (rawScheduleAdd x y).value.value = x.value + y.value := by
  have hx' : (x.den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
  have hy' : (y.den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hy)
  simp only [rawScheduleAdd, trace_bind_value, trace_pure_value, rawScheduleCall,
    IntegerDyadicCall.value, RawScheduleFraction.value]
  push_cast
  field_simp
  <;> ring
@[simp] private theorem sub_value (x y : RawScheduleFraction) (hx : x.Valid) (hy : y.Valid) :
    (rawScheduleSub x y).value.value = x.value - y.value := by
  have hx' : (x.den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
  have hy' : (y.den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hy)
  simp only [rawScheduleSub, trace_bind_value, trace_pure_value, rawScheduleCall,
    IntegerDyadicCall.value, RawScheduleFraction.value]
  push_cast
  field_simp
  <;> ring
@[simp] private theorem mul_value (x y : RawScheduleFraction) :
    (rawScheduleMul x y).value.value = x.value * y.value := by
  simp only [rawScheduleMul, trace_bind_value, trace_pure_value, rawScheduleCall,
    IntegerDyadicCall.value, RawScheduleFraction.value]
  push_cast
  exact (div_mul_div_comm (x.num : ℚ) (x.den : ℚ) (y.num : ℚ) (y.den : ℚ)).symm

@[simp] private theorem inv_valid (x : RawScheduleFraction) (hx : x.Valid) :
    (rawScheduleInv x).value.Valid := by
  simp only [rawScheduleInv, trace_bind_value, trace_pure_value, rawScheduleCall,
    IntegerDyadicCall.value, RawScheduleFraction.Valid, rawScheduleInteger]
  by_cases hn : x.num ≤ 0
  · by_cases hp : 0 ≤ x.num
    · simp [hn, hp, trace_pure_value]
    · simp [hn, hp, trace_pure_value]
      omega
  · simp [hn, trace_pure_value]
    omega
@[simp] private theorem inv_value (x : RawScheduleFraction) (hx : x.Valid) :
    (rawScheduleInv x).value.value = x.value⁻¹ := by
  simp only [rawScheduleInv, trace_bind_value, trace_pure_value, rawScheduleCall,
    IntegerDyadicCall.value]
  by_cases hn : x.num ≤ 0
  · by_cases hp : 0 ≤ x.num
    · have hz : x.num = 0 := by omega
      simp [hn, hp, hz, rawScheduleInteger, RawScheduleFraction.value]
    · simp [hn, hp, RawScheduleFraction.value, inv_div]
  · have hp : 0 ≤ x.num := by omega
    simp [hn, hp, RawScheduleFraction.value, inv_div]
@[simp] private theorem div_valid (x y : RawScheduleFraction) (hx : x.Valid) (hy : y.Valid) :
    (rawScheduleDiv x y).value.Valid := by simp [rawScheduleDiv, hx, hy]
@[simp] private theorem div_value (x y : RawScheduleFraction) (hx : x.Valid) (hy : y.Valid) :
    (rawScheduleDiv x y).value.value = x.value / y.value := by
  simp [rawScheduleDiv, hx, hy, div_eq_mul_inv]
@[simp] private theorem abs_valid (x : RawScheduleFraction) (hx : x.Valid) :
    (rawScheduleAbs x).value.Valid := hx
@[simp] private theorem abs_value (x : RawScheduleFraction) (hx : x.Valid) :
    (rawScheduleAbs x).value.value = |x.value| := by
  have hd : (0 : ℚ) < x.den := by exact_mod_cast hx
  simp only [rawScheduleAbs, trace_bind_value, trace_pure_value, rawScheduleCall,
    IntegerDyadicCall.value]
  by_cases hn : x.num ≤ 0
  · have hn' : (x.num : ℚ) ≤ 0 := by exact_mod_cast hn
    simp [hn, RawScheduleFraction.value, abs_div, abs_of_nonneg hd.le, abs_of_nonpos hn']
  · have hn' : (0 : ℚ) ≤ x.num := by exact_mod_cast (by omega : 0 ≤ x.num)
    simp [hn, RawScheduleFraction.value, abs_div, abs_of_nonneg hd.le, abs_of_nonneg hn']

@[simp] private theorem add_calls (x y : RawScheduleFraction) :
    (rawScheduleAdd x y).calls.length = 4 := rfl
@[simp] private theorem sub_calls (x y : RawScheduleFraction) :
    (rawScheduleSub x y).calls.length = 4 := rfl
@[simp] private theorem mul_calls (x y : RawScheduleFraction) :
    (rawScheduleMul x y).calls.length = 2 := rfl
@[simp] private theorem inv_calls (x : RawScheduleFraction) :
    (rawScheduleInv x).calls.length = 4 := by
  simp only [rawScheduleInv, trace_bind_calls, trace_pure_calls, rawScheduleCall,
    IntegerDyadicCall.value]
  split_ifs <;> rfl
@[simp] private theorem div_calls (x y : RawScheduleFraction) :
    (rawScheduleDiv x y).calls.length = 6 := by
  simp [rawScheduleDiv]
@[simp] private theorem abs_calls (x : RawScheduleFraction) :
    (rawScheduleAbs x).calls.length = 2 := rfl

private theorem precision_le_iff (N D : ℤ) (hD : 0 < D) (k : ℕ) :
    rationalPrecisionBits ((N : ℚ)/D) ≤ k ↔ N ≤ D*(2 : ℤ)^k := by
  have hd : (0 : ℚ) < D := by exact_mod_cast hD
  rw [rationalPrecisionBits, Nat.clog_le_iff_le_pow (by decide), Nat.ceil_le,
    div_le_iff₀ hd]
  norm_cast
  rw [mul_comm]

private theorem precision_aux_calls (N B : ℤ) (fuel : ℕ) :
    (rawSchedulePrecisionAux N B fuel).calls.length =
      2*(rawSchedulePrecisionAux N B fuel).value.1+1 := by
  induction fuel generalizing B with
  | zero => rfl
  | succ fuel ih =>
      simp only [rawSchedulePrecisionAux, trace_bind_value, trace_bind_calls,
        trace_pure_value, trace_pure_calls, rawScheduleCall, IntegerDyadicCall.value]
      by_cases h : N ≤ B
      · simp [h]
      · simp only [if_neg h, show (0 : ℤ) ≠ 1 by decide, ite_false,
          trace_bind_value, trace_bind_calls, trace_pure_value, trace_pure_calls,
          List.length_append, List.length_cons, List.length_nil, ih]
        omega

private theorem precision_aux_least (N B : ℤ) (fuel : ℕ) (hB : 0 < B)
    (hcover : N ≤ B*(2 : ℤ)^fuel) :
    let k := (rawSchedulePrecisionAux N B fuel).value.1
    k ≤ fuel ∧ N ≤ B*(2 : ℤ)^k ∧ (∀ j : ℕ, j < k → B*(2 : ℤ)^j < N) := by
  induction fuel generalizing B with
  | zero => simpa [rawSchedulePrecisionAux, rawScheduleCall, IntegerDyadicCall.value] using hcover
  | succ fuel ih =>
      simp only [rawSchedulePrecisionAux, trace_bind_value, trace_pure_value,
        rawScheduleCall, IntegerDyadicCall.value]
      by_cases h : N ≤ B
      · simp [h]
      · simp only [if_neg h, show (0 : ℤ) ≠ 1 by decide, ite_false,
          trace_bind_value, trace_pure_value]
        have hc : N ≤ (B+B)*(2 : ℤ)^fuel := by
          rw [pow_succ] at hcover
          nlinarith only [hcover]
        obtain ⟨hk, hn, hm⟩ := ih (B+B) (by omega) hc
        refine ⟨by omega, ?_, ?_⟩
        · rw [pow_succ]
          nlinarith only [hn]
        · intro j hj
          cases j with
          | zero => simpa using (lt_of_not_ge h)
          | succ j =>
              have hh := hm j (by omega)
              rw [pow_succ]
              nlinarith only [hh]

private theorem precision_spec (x : RawScheduleFraction) (hx : x.Valid) :
    (rawSchedulePrecision x).value = rationalPrecisionBits x.value ∧
    (rawSchedulePrecision x).value ≤ x.num.natAbs.size ∧
    (rawSchedulePrecision x).calls.length = 2*(rawSchedulePrecision x).value+1 := by
  have hp : x.num ≤ x.den*(2 : ℤ)^x.num.natAbs.size := by
    have hn : |x.num| < (2 : ℤ)^x.num.natAbs.size := by
      have h := Nat.lt_size_self x.num.natAbs
      have hh : (x.num.natAbs : ℤ) < (2 : ℤ)^x.num.natAbs.size := by exact_mod_cast h
      simpa only [Int.natCast_natAbs] using hh
    have hd : (1 : ℤ) ≤ x.den := hx
    have hm := mul_le_mul_of_nonneg_right hd
      (show 0 ≤ (2 : ℤ)^x.num.natAbs.size by positivity)
    have hab := le_abs_self x.num
    nlinarith
  have h := precision_aux_least x.num x.den x.num.natAbs.size hx hp
  have he : (rawSchedulePrecision x).value = rationalPrecisionBits x.value := by
    apply Nat.le_antisymm
    · by_contra hn
      have hj : rationalPrecisionBits x.value < (rawSchedulePrecision x).value := by omega
      have hlt := h.2.2 (rationalPrecisionBits x.value) hj
      have hle := (precision_le_iff x.num x.den hx (rationalPrecisionBits x.value)).mp le_rfl
      omega
    · exact (precision_le_iff x.num x.den hx _).mpr h.2.1
  refine ⟨he, h.1, ?_⟩
  simpa only [rawSchedulePrecision, trace_bind_value, trace_bind_calls,
    trace_pure_value, trace_pure_calls, List.append_nil] using
    precision_aux_calls x.num x.den x.num.natAbs.size

@[simp] private theorem precision_value (x : RawScheduleFraction) (hx : x.Valid) :
    (rawSchedulePrecision x).value = rationalPrecisionBits x.value := (precision_spec x hx).1

private theorem bracket_spec (x : RawScheduleFraction) (hx : x.Valid) (k : ℕ) :
    let z := (rawScheduleBracket x k).value
    0 < z.scale ∧ z.scale = (2 : ℤ)^k ∧ z.high = z.low+1 ∧
    (⟨z.high,z.scale⟩ : RawScheduleFraction).value = (rationalSqrtBracket x.value k).2.1 ∧
    (⟨z.low,z.scale⟩ : RawScheduleFraction).value =
      (rationalSqrtBracket x.value k).2.1 - 1/(2 : ℚ)^k := by
  have hd' : (x.den.natAbs : ℤ) = x.den := by
    rw [Int.natCast_natAbs, abs_of_pos hx]
  have hd : 0 < x.den.natAbs := by
    have hh : (0 : ℤ) < (x.den.natAbs : ℤ) := by rw [hd']; exact hx
    exact_mod_cast hh
  have hq : (x.num : ℚ)/(x.den.natAbs : ℚ) = x.value := by
    unfold RawScheduleFraction.value
    have hh : (x.den.natAbs : ℚ) = (x.den : ℚ) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) hd'
    rw [hh]
  have h := integer_dyadic_generated_consumers.1 x.num x.den.natAbs k hd
  rw [hq] at h
  have hs : 0 < (integerDyadicBisection x.num x.den.natAbs k).scale := by rw [h.1]; positivity
  refine ⟨hs, h.1, h.2.2.1, h.2.2.2.2.2.1, ?_⟩
  change ((integerDyadicBisection x.num x.den.natAbs k).low : ℚ)/
    ((integerDyadicBisection x.num x.den.natAbs k).scale : ℚ) = _
  rw [← h.2.2.2.2.2.1, h.2.2.1, h.1]
  push_cast
  field_simp
  <;> ring

@[simp] private theorem bracket_high_valid (x : RawScheduleFraction) (hx : x.Valid) (k : ℕ) :
    (⟨(rawScheduleBracket x k).value.high, (rawScheduleBracket x k).value.scale⟩ : RawScheduleFraction).Valid :=
  (bracket_spec x hx k).1
@[simp] private theorem bracket_low_valid (x : RawScheduleFraction) (hx : x.Valid) (k : ℕ) :
    (⟨(rawScheduleBracket x k).value.low, (rawScheduleBracket x k).value.scale⟩ : RawScheduleFraction).Valid :=
  (bracket_spec x hx k).1
@[simp] private theorem bracket_high_value (x : RawScheduleFraction) (hx : x.Valid) (k : ℕ) :
    (⟨(rawScheduleBracket x k).value.high, (rawScheduleBracket x k).value.scale⟩ : RawScheduleFraction).value =
      (rationalSqrtBracket x.value k).2.1 := (bracket_spec x hx k).2.2.2.1
@[simp] private theorem bracket_low_value (x : RawScheduleFraction) (hx : x.Valid) (k : ℕ) :
    (⟨(rawScheduleBracket x k).value.low, (rawScheduleBracket x k).value.scale⟩ : RawScheduleFraction).value =
      (rationalSqrtBracket x.value k).2.1 - 1/(2 : ℚ)^k := (bracket_spec x hx k).2.2.2.2

@[simp] private theorem phase_nat (s h : ℕ) :
    ((s : ℤ)+(s : ℤ)+2+(h : ℤ)).toNat = 2*s+2+h := by omega
@[simp] private theorem retry_nat (k : ℕ) : ((8 : ℤ)*(k : ℤ)).toNat = 8*k := by omega

theorem raw_generated_schedule_semantics (A Ω T E Z : BinaryRationalInput) :
    let a := A.value
    let ω := Ω.value
    let t := T.value
    let ε := E.value
    let ζ := Z.value
    let r := (computedRawSchedule A Ω T E Z).value
    (∀ x ∈ r.fractions, x.Valid) ∧
    r.ratio.value = rationalFrequencyRatio a ω ∧
    r.lower.value = rationalFrequencyLower a ω ∧
    r.roughRadius.value = rationalFamilyRadius a ω ∧
    r.sensitivity.value = rationalFrequencySensitivity a ω t ∧
    r.frequencyBits = rationalCoefficientFrequencyBits a ω t ε ∧
    r.frequency.value = rationalCoefficientFrequency a ω t ε ∧
    r.phaseArgument.value = rationalCoefficientFrequency a ω t ε*t ∧
    r.phaseScale = rationalCoefficientPhaseScale a ω t ε ∧
    r.phasePrecision = rationalCoefficientPhasePrecision a ω t ε ∧
    r.prepareBits = rationalGeneratedPrepareBits a ω ε ∧
    r.tightLower.value = rationalTightFrequencyLower a ω t ε ∧
    r.tightRadius.value = rationalTightFamilyRadius a ω t ε ∧
    r.windowBits = rationalAmplificationBits (rationalTightFamilyRadius a ω t ε) ∧
    r.retryFuel = rationalRetryFuel ζ := by
  let a := binaryInputFraction A
  have v_a : a.Valid := input_valid A
  have e_a : a.value = A.value := input_value A
  let omega := binaryInputFraction Ω
  have v_omega : omega.Valid := input_valid Ω
  have e_omega : omega.value = Ω.value := input_value Ω
  let t := binaryInputFraction T
  have v_t : t.Valid := input_valid T
  have e_t : t.value = T.value := input_value T
  let eps := binaryInputFraction E
  have v_eps : eps.Valid := input_valid E
  have e_eps : eps.value = E.value := input_value E
  let zeta := binaryInputFraction Z
  have v_zeta : zeta.Valid := input_valid Z
  have e_zeta : zeta.value = Z.value := input_value Z
  let one := rawScheduleInteger 1
  have v_one : one.Valid := integer_valid 1
  have e_one : one.value = (1 : ℚ) := integer_value 1
  let c2 := rawScheduleInteger 2
  have v_c2 : c2.Valid := integer_valid 2
  have e_c2 : c2.value = (2 : ℚ) := integer_value 2
  let c4 := rawScheduleInteger 4
  have v_c4 : c4.Valid := integer_valid 4
  have e_c4 : c4.value = (4 : ℚ) := integer_value 4
  let c16 := rawScheduleInteger 16
  have v_c16 : c16.Valid := integer_valid 16
  have e_c16 : c16.value = (16 : ℚ) := integer_value 16
  let c1024 := rawScheduleInteger 1024
  have v_c1024 : c1024.Valid := integer_valid 1024
  have e_c1024 : c1024.value = (1024 : ℚ) := integer_value 1024
  let aAbs := (rawScheduleAbs a).value
  have v_aAbs : aAbs.Valid := abs_valid a v_a
  have e_aAbs : aAbs.value = |a.value| := abs_value a v_a
  let omegaAbs := (rawScheduleAbs omega).value
  have v_omegaAbs : omegaAbs.Valid := abs_valid omega v_omega
  have e_omegaAbs : omegaAbs.value = |omega.value| := abs_value omega v_omega
  let tAbs := (rawScheduleAbs t).value
  have v_tAbs : tAbs.Valid := abs_valid t v_t
  have e_tAbs : tAbs.value = |t.value| := abs_value t v_t
  let sumAbs := (rawScheduleAdd omegaAbs aAbs).value
  have v_sumAbs : sumAbs.Valid := add_valid omegaAbs aAbs v_omegaAbs v_aAbs
  have e_sumAbs : sumAbs.value = omegaAbs.value + aAbs.value := add_value omegaAbs aAbs v_omegaAbs v_aAbs
  let omegaSquare := (rawScheduleMul omega omega).value
  have v_omegaSquare : omegaSquare.Valid := mul_valid omega omega v_omega v_omega
  have e_omegaSquare : omegaSquare.value = omega.value * omega.value := mul_value omega omega
  let aSquare := (rawScheduleMul a a).value
  have v_aSquare : aSquare.Valid := mul_valid a a v_a v_a
  have e_aSquare : aSquare.value = a.value * a.value := mul_value a a
  let gap := (rawScheduleSub omegaSquare aSquare).value
  have v_gap : gap.Valid := sub_valid omegaSquare aSquare v_omegaSquare v_aSquare
  have e_gap : gap.value = omegaSquare.value - aSquare.value := sub_value omegaSquare aSquare v_omegaSquare v_aSquare
  let lower := (rawScheduleDiv gap omega).value
  have v_lower : lower.Valid := div_valid gap omega v_gap v_omega
  have e_lower : lower.value = gap.value / omega.value := div_value gap omega v_gap v_omega
  let roughRatio := (rawScheduleDiv sumAbs lower).value
  have v_roughRatio : roughRatio.Valid := div_valid sumAbs lower v_sumAbs v_lower
  have e_roughRatio : roughRatio.value = sumAbs.value / lower.value := div_value sumAbs lower v_sumAbs v_lower
  let roughRadius := (rawScheduleAdd one roughRatio).value
  have v_roughRadius : roughRadius.Valid := add_valid one roughRatio v_one v_roughRatio
  have e_roughRadius : roughRadius.value = one.value + roughRatio.value := add_value one roughRatio v_one v_roughRatio
  let timeRatio := (rawScheduleDiv tAbs lower).value
  have v_timeRatio : timeRatio.Valid := div_valid tAbs lower v_tAbs v_lower
  have e_timeRatio : timeRatio.value = tAbs.value / lower.value := div_value tAbs lower v_tAbs v_lower
  let lowerSquare := (rawScheduleMul lower lower).value
  have v_lowerSquare : lowerSquare.Valid := mul_valid lower lower v_lower v_lower
  have e_lowerSquare : lowerSquare.value = lower.value * lower.value := mul_value lower lower
  let inverseLowerSquare := (rawScheduleInv lowerSquare).value
  have v_inverseLowerSquare : inverseLowerSquare.Valid := inv_valid lowerSquare v_lowerSquare
  have e_inverseLowerSquare : inverseLowerSquare.value = lowerSquare.value⁻¹ := inv_value lowerSquare v_lowerSquare
  let sensitivityInner := (rawScheduleAdd timeRatio inverseLowerSquare).value
  have v_sensitivityInner : sensitivityInner.Valid := add_valid timeRatio inverseLowerSquare v_timeRatio v_inverseLowerSquare
  have e_sensitivityInner : sensitivityInner.value = timeRatio.value + inverseLowerSquare.value := add_value timeRatio inverseLowerSquare v_timeRatio v_inverseLowerSquare
  let sensitivityProduct := (rawScheduleMul sumAbs sensitivityInner).value
  have v_sensitivityProduct : sensitivityProduct.Valid := mul_valid sumAbs sensitivityInner v_sumAbs v_sensitivityInner
  have e_sensitivityProduct : sensitivityProduct.value = sumAbs.value * sensitivityInner.value := mul_value sumAbs sensitivityInner
  let sensitivity := (rawScheduleAdd tAbs sensitivityProduct).value
  have v_sensitivity : sensitivity.Valid := add_valid tAbs sensitivityProduct v_tAbs v_sensitivityProduct
  have e_sensitivity : sensitivity.value = tAbs.value + sensitivityProduct.value := add_value tAbs sensitivityProduct v_tAbs v_sensitivityProduct
  let aOverOmega := (rawScheduleDiv a omega).value
  have v_aOverOmega : aOverOmega.Valid := div_valid a omega v_a v_omega
  have e_aOverOmega : aOverOmega.value = a.value / omega.value := div_value a omega v_a v_omega
  let ratioSquare := (rawScheduleMul aOverOmega aOverOmega).value
  have v_ratioSquare : ratioSquare.Valid := mul_valid aOverOmega aOverOmega v_aOverOmega v_aOverOmega
  have e_ratioSquare : ratioSquare.value = aOverOmega.value * aOverOmega.value := mul_value aOverOmega aOverOmega
  let ratio := (rawScheduleSub one ratioSquare).value
  have v_ratio : ratio.Valid := sub_valid one ratioSquare v_one v_ratioSquare
  have e_ratio : ratio.value = one.value - ratioSquare.value := sub_value one ratioSquare v_one v_ratioSquare
  let f0 := (rawScheduleMul c16 omega).value
  have v_f0 : f0.Valid := mul_valid c16 omega v_c16 v_omega
  have e_f0 : f0.value = c16.value * omega.value := mul_value c16 omega
  let f1 := (rawScheduleMul f0 roughRadius).value
  have v_f1 : f1.Valid := mul_valid f0 roughRadius v_f0 v_roughRadius
  have e_f1 : f1.value = f0.value * roughRadius.value := mul_value f0 roughRadius
  let f2 := (rawScheduleMul f1 sensitivity).value
  have v_f2 : f2.Valid := mul_valid f1 sensitivity v_f1 v_sensitivity
  have e_f2 : f2.value = f1.value * sensitivity.value := mul_value f1 sensitivity
  let frequencyPrecisionArgument := (rawScheduleDiv f2 eps).value
  have v_frequencyPrecisionArgument : frequencyPrecisionArgument.Valid := div_valid f2 eps v_f2 v_eps
  have e_frequencyPrecisionArgument : frequencyPrecisionArgument.value = f2.value / eps.value := div_value f2 eps v_f2 v_eps
  let frequencyBits := (rawSchedulePrecision frequencyPrecisionArgument).value
  have e_frequencyBits : frequencyBits = rationalPrecisionBits frequencyPrecisionArgument.value := precision_value frequencyPrecisionArgument v_frequencyPrecisionArgument
  let bracket := (rawScheduleBracket ratio frequencyBits).value
  let high : RawScheduleFraction := ⟨bracket.high,bracket.scale⟩
  have v_high : high.Valid := bracket_high_valid ratio v_ratio frequencyBits
  have e_high : high.value = (rationalSqrtBracket ratio.value frequencyBits).2.1 := bracket_high_value ratio v_ratio frequencyBits
  let low : RawScheduleFraction := ⟨bracket.low,bracket.scale⟩
  have v_low : low.Valid := bracket_low_valid ratio v_ratio frequencyBits
  have e_low : low.value = (rationalSqrtBracket ratio.value frequencyBits).2.1 - 1/(2 : ℚ)^frequencyBits := bracket_low_value ratio v_ratio frequencyBits
  let frequency := (rawScheduleMul omega high).value
  have v_frequency : frequency.Valid := mul_valid omega high v_omega v_high
  have e_frequency : frequency.value = omega.value * high.value := mul_value omega high
  let phaseArgument := (rawScheduleMul frequency t).value
  have v_phaseArgument : phaseArgument.Valid := mul_valid frequency t v_frequency v_t
  have e_phaseArgument : phaseArgument.value = frequency.value * t.value := mul_value frequency t
  let phaseAbs := (rawScheduleAbs phaseArgument).value
  have v_phaseAbs : phaseAbs.Valid := abs_valid phaseArgument v_phaseArgument
  have e_phaseAbs : phaseAbs.value = |phaseArgument.value| := abs_value phaseArgument v_phaseArgument
  let phaseScaleArgument := (rawScheduleMul c2 phaseAbs).value
  have v_phaseScaleArgument : phaseScaleArgument.Valid := mul_valid c2 phaseAbs v_c2 v_phaseAbs
  have e_phaseScaleArgument : phaseScaleArgument.value = c2.value * phaseAbs.value := mul_value c2 phaseAbs
  let phaseScale := (rawSchedulePrecision phaseScaleArgument).value
  have e_phaseScale : phaseScale = rationalPrecisionBits phaseScaleArgument.value := precision_value phaseScaleArgument v_phaseScaleArgument
  let roughSquare := (rawScheduleMul roughRadius roughRadius).value
  have v_roughSquare : roughSquare.Valid := mul_valid roughRadius roughRadius v_roughRadius v_roughRadius
  have e_roughSquare : roughSquare.value = roughRadius.value * roughRadius.value := mul_value roughRadius roughRadius
  let h0 := (rawScheduleMul c16 roughSquare).value
  have v_h0 : h0.Valid := mul_valid c16 roughSquare v_c16 v_roughSquare
  have e_h0 : h0.value = c16.value * roughSquare.value := mul_value c16 roughSquare
  let phaseRemainderArgument := (rawScheduleDiv h0 eps).value
  have v_phaseRemainderArgument : phaseRemainderArgument.Valid := div_valid h0 eps v_h0 v_eps
  have e_phaseRemainderArgument : phaseRemainderArgument.value = h0.value / eps.value := div_value h0 eps v_h0 v_eps
  let phaseRemainder := (rawSchedulePrecision phaseRemainderArgument).value
  have e_phaseRemainder : phaseRemainder = rationalPrecisionBits phaseRemainderArgument.value := precision_value phaseRemainderArgument v_phaseRemainderArgument
  let twicePhaseScale := (rawScheduleCall .add (phaseScale : ℤ) (phaseScale : ℤ)).value
  have e_twicePhaseScale : twicePhaseScale = (phaseScale : ℤ) + (phaseScale : ℤ) := rfl
  let phaseBase := (rawScheduleCall .add twicePhaseScale 2).value
  have e_phaseBase : phaseBase = twicePhaseScale + 2 := rfl
  let phasePrecisionInt := (rawScheduleCall .add phaseBase (phaseRemainder : ℤ)).value
  have e_phasePrecisionInt : phasePrecisionInt = phaseBase + (phaseRemainder : ℤ) := rfl
  let roughPlusOne := (rawScheduleAdd roughRadius one).value
  have v_roughPlusOne : roughPlusOne.Valid := add_valid roughRadius one v_roughRadius v_one
  have e_roughPlusOne : roughPlusOne.value = roughRadius.value + one.value := add_value roughRadius one v_roughRadius v_one
  let b0 := (rawScheduleMul c1024 roughRadius).value
  have v_b0 : b0.Valid := mul_valid c1024 roughRadius v_c1024 v_roughRadius
  have e_b0 : b0.value = c1024.value * roughRadius.value := mul_value c1024 roughRadius
  let b1 := (rawScheduleMul b0 roughPlusOne).value
  have v_b1 : b1.Valid := mul_valid b0 roughPlusOne v_b0 v_roughPlusOne
  have e_b1 : b1.value = b0.value * roughPlusOne.value := mul_value b0 roughPlusOne
  let prepareArgument := (rawScheduleDiv b1 eps).value
  have v_prepareArgument : prepareArgument.Valid := div_valid b1 eps v_b1 v_eps
  have e_prepareArgument : prepareArgument.value = b1.value / eps.value := div_value b1 eps v_b1 v_eps
  let prepareBits := (rawSchedulePrecision prepareArgument).value
  have e_prepareBits : prepareBits = rationalPrecisionBits prepareArgument.value := precision_value prepareArgument v_prepareArgument
  let tightLower := (rawScheduleMul omega low).value
  have v_tightLower : tightLower.Valid := mul_valid omega low v_omega v_low
  have e_tightLower : tightLower.value = omega.value * low.value := mul_value omega low
  let omegaPlusA := (rawScheduleAdd omega a).value
  have v_omegaPlusA : omegaPlusA.Valid := add_valid omega a v_omega v_a
  have e_omegaPlusA : omegaPlusA.value = omega.value + a.value := add_value omega a v_omega v_a
  let tightRatio := (rawScheduleDiv omegaPlusA tightLower).value
  have v_tightRatio : tightRatio.Valid := div_valid omegaPlusA tightLower v_omegaPlusA v_tightLower
  have e_tightRatio : tightRatio.value = omegaPlusA.value / tightLower.value := div_value omegaPlusA tightLower v_omegaPlusA v_tightLower
  let tightRadius := (rawScheduleAdd one tightRatio).value
  have v_tightRadius : tightRadius.Valid := add_valid one tightRatio v_one v_tightRatio
  have e_tightRadius : tightRadius.value = one.value + tightRatio.value := add_value one tightRatio v_one v_tightRatio
  let tightSquare := (rawScheduleMul tightRadius tightRadius).value
  have v_tightSquare : tightSquare.Valid := mul_valid tightRadius tightRadius v_tightRadius v_tightRadius
  have e_tightSquare : tightSquare.value = tightRadius.value * tightRadius.value := mul_value tightRadius tightRadius
  let windowArgument := (rawScheduleMul c4 tightSquare).value
  have v_windowArgument : windowArgument.Valid := mul_valid c4 tightSquare v_c4 v_tightSquare
  have e_windowArgument : windowArgument.value = c4.value * tightSquare.value := mul_value c4 tightSquare
  let windowBits := (rawSchedulePrecision windowArgument).value
  have e_windowBits : windowBits = rationalPrecisionBits windowArgument.value := precision_value windowArgument v_windowArgument
  let retryArgument := (rawScheduleInv zeta).value
  have v_retryArgument : retryArgument.Valid := inv_valid zeta v_zeta
  have e_retryArgument : retryArgument.value = zeta.value⁻¹ := inv_value zeta v_zeta
  let retryBits := (rawSchedulePrecision retryArgument).value
  have e_retryBits : retryBits = rationalPrecisionBits retryArgument.value := precision_value retryArgument v_retryArgument
  let retryFuelInt := (rawScheduleCall .mul 8 (retryBits : ℤ)).value
  have e_retryFuelInt : retryFuelInt = 8 * (retryBits : ℤ) := rfl
  have hr : (computedRawSchedule A Ω T E Z).value =
      ⟨ratio, lower, roughRadius, sensitivity, frequencyBits, frequency, phaseArgument, phaseScale, phasePrecisionInt.toNat, prepareBits, tightLower, tightRadius, windowBits, retryFuelInt.toNat⟩ := rfl
  dsimp only
  rw [hr]
  simp [v_a,
    v_omega,
    v_t,
    v_eps,
    v_zeta,
    v_one,
    v_c2,
    v_c4,
    v_c16,
    v_c1024,
    v_aAbs,
    v_omegaAbs,
    v_tAbs,
    v_sumAbs,
    v_omegaSquare,
    v_aSquare,
    v_gap,
    v_lower,
    v_roughRatio,
    v_roughRadius,
    v_timeRatio,
    v_lowerSquare,
    v_inverseLowerSquare,
    v_sensitivityInner,
    v_sensitivityProduct,
    v_sensitivity,
    v_aOverOmega,
    v_ratioSquare,
    v_ratio,
    v_f0,
    v_f1,
    v_f2,
    v_frequencyPrecisionArgument,
    v_high,
    v_low,
    v_frequency,
    v_phaseArgument,
    v_phaseAbs,
    v_phaseScaleArgument,
    v_roughSquare,
    v_h0,
    v_phaseRemainderArgument,
    v_roughPlusOne,
    v_b0,
    v_b1,
    v_prepareArgument,
    v_tightLower,
    v_omegaPlusA,
    v_tightRatio,
    v_tightRadius,
    v_tightSquare,
    v_windowArgument,
    v_retryArgument,
    e_a,
    e_omega,
    e_t,
    e_eps,
    e_zeta,
    e_one,
    e_c2,
    e_c4,
    e_c16,
    e_c1024,
    e_aAbs,
    e_omegaAbs,
    e_tAbs,
    e_sumAbs,
    e_omegaSquare,
    e_aSquare,
    e_gap,
    e_lower,
    e_roughRatio,
    e_roughRadius,
    e_timeRatio,
    e_lowerSquare,
    e_inverseLowerSquare,
    e_sensitivityInner,
    e_sensitivityProduct,
    e_sensitivity,
    e_aOverOmega,
    e_ratioSquare,
    e_ratio,
    e_f0,
    e_f1,
    e_f2,
    e_frequencyPrecisionArgument,
    e_frequencyBits,
    e_high,
    e_low,
    e_frequency,
    e_phaseArgument,
    e_phaseAbs,
    e_phaseScaleArgument,
    e_phaseScale,
    e_roughSquare,
    e_h0,
    e_phaseRemainderArgument,
    e_phaseRemainder,
    e_twicePhaseScale,
    e_phaseBase,
    e_phasePrecisionInt,
    e_roughPlusOne,
    e_b0,
    e_b1,
    e_prepareArgument,
    e_prepareBits,
    e_tightLower,
    e_omegaPlusA,
    e_tightRatio,
    e_tightRadius,
    e_tightSquare,
    e_windowArgument,
    e_windowBits,
    e_retryArgument,
    e_retryBits,
    e_retryFuelInt,
    RawGeneratedSchedule.fractions,
    rationalFrequencyRatio,
    rationalFrequencyLower,
    rationalFamilyRadius,
    rationalFrequencySensitivity,
    rationalCoefficientFrequencyBits,
    rationalCoefficientFrequency,
    rationalFrequencyUpper,
    rationalCoefficientPhaseScale,
    rationalCoefficientPhasePrecision,
    rationalGeneratedPrepareBits,
    rationalTightFrequencyLower,
    rationalTightFamilyRadius,
    rationalAmplificationBits,
    rationalRetryFuel,
    pow_two,
    one_div,
    mul_sub,
    mul_one_div]
  simp only [div_eq_mul_inv, and_self]

private theorem isize_add (a b : ℤ) :
    (a+b).natAbs.size ≤ a.natAbs.size+b.natAbs.size+1 := by
  apply Nat.size_le.mpr
  have ht : (a+b).natAbs ≤ a.natAbs+b.natAbs := by
    have h := abs_add_le a b
    simpa only [← Int.natCast_natAbs, ← Int.natCast_add, Int.ofNat_le] using h
  have ha : a.natAbs < 2^(a.natAbs.size+b.natAbs.size) :=
    (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hb : b.natAbs < 2^(a.natAbs.size+b.natAbs.size) :=
    (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [pow_succ]
  omega

private theorem isize_sub (a b : ℤ) :
    (a-b).natAbs.size ≤ a.natAbs.size+b.natAbs.size+1 := by
  simpa only [sub_eq_add_neg, Int.natAbs_neg] using isize_add a (-b)

private theorem isize_mul (a b : ℤ) :
    (a*b).natAbs.size ≤ a.natAbs.size+b.natAbs.size := by
  apply Nat.size_le.mpr
  rw [Int.natAbs_mul, pow_add]
  have ha := Nat.lt_size_self a.natAbs
  have hb := Nat.lt_size_self b.natAbs
  exact Nat.mul_lt_mul_of_lt_of_lt ha hb

private theorem call_width (op : IntegerDyadicOp) (a b : ℤ) :
    (IntegerDyadicCall.mk op a b).width ≤ a.natAbs.size+b.natAbs.size+1 := by
  have ha := isize_add a b
  have hs := isize_sub a b
  have hm := isize_mul a b
  cases op <;> simp only [IntegerDyadicCall.width, IntegerDyadicCall.value]
  all_goals first | omega | (split_ifs <;> norm_num <;> omega)

private def FWork (r : RawScheduleTrace RawScheduleFraction) (W : ℕ) : Prop :=
  r.value.width ≤ W ∧ ∀ c ∈ r.calls, c.width ≤ W

private theorem add_work (x y : RawScheduleFraction) :
    FWork (rawScheduleAdd x y) (2*(x.width+y.width+1)) := by
  have hl := isize_mul x.num y.den
  have hr := isize_mul y.num x.den
  have hd := isize_mul x.den y.den
  have hn := isize_add (x.num*y.den) (y.num*x.den)
  have c1 := call_width .mul x.num y.den
  have c2 := call_width .mul y.num x.den
  have c3 := call_width .add (x.num*y.den) (y.num*x.den)
  have c4 := call_width .mul x.den y.den
  simp only [FWork, rawScheduleAdd, trace_bind_value, trace_bind_calls,
    trace_pure_value, trace_pure_calls, rawScheduleCall, IntegerDyadicCall.value,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · simp only [RawScheduleFraction.width] at *
    omega
  · intro c hc
    rcases hc with h | h | h | h <;> subst c <;>
      simp only [RawScheduleFraction.width] at * <;> omega

private theorem sub_work (x y : RawScheduleFraction) :
    FWork (rawScheduleSub x y) (2*(x.width+y.width+1)) := by
  have hl := isize_mul x.num y.den
  have hr := isize_mul y.num x.den
  have hd := isize_mul x.den y.den
  have hn := isize_sub (x.num*y.den) (y.num*x.den)
  have c1 := call_width .mul x.num y.den
  have c2 := call_width .mul y.num x.den
  have c3 := call_width .sub (x.num*y.den) (y.num*x.den)
  have c4 := call_width .mul x.den y.den
  simp only [FWork, rawScheduleSub, trace_bind_value, trace_bind_calls,
    trace_pure_value, trace_pure_calls, rawScheduleCall, IntegerDyadicCall.value,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · simp only [RawScheduleFraction.width] at *
    omega
  · intro c hc
    rcases hc with h | h | h | h <;> subst c <;>
      simp only [RawScheduleFraction.width] at * <;> omega

private theorem mul_work (x y : RawScheduleFraction) :
    FWork (rawScheduleMul x y) (x.width+y.width+1) := by
  have hn := isize_mul x.num y.num
  have hd := isize_mul x.den y.den
  have c1 := call_width .mul x.num y.num
  have c2 := call_width .mul x.den y.den
  simp only [FWork, rawScheduleMul, trace_bind_value, trace_bind_calls,
    trace_pure_value, trace_pure_calls, rawScheduleCall, IntegerDyadicCall.value,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · simp only [RawScheduleFraction.width] at *
    omega
  · intro c hc
    rcases hc with h | h <;> subst c <;>
      simp only [RawScheduleFraction.width] at * <;> omega

private theorem inv_work (x : RawScheduleFraction) :
    FWork (rawScheduleInv x) (x.width+1) := by
  have c1 := call_width .testLe x.num 0
  have c2 := call_width .testLe 0 x.num
  have c3 := call_width .sub 0 x.num
  have c4 := call_width .sub 0 x.den
  simp only [FWork, rawScheduleInv, trace_bind_value, trace_bind_calls,
    trace_pure_value, trace_pure_calls, rawScheduleCall, IntegerDyadicCall.value]
  split_ifs <;> simp only [trace_pure_value, trace_pure_calls, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, rawScheduleInteger,
    RawScheduleFraction.width, zero_sub, Int.natAbs_neg]
  all_goals constructor
  all_goals first | (norm_num at * <;> omega) |
    (intro c hc; rcases hc with h | h | h | h <;> subst c <;>
      simp only [RawScheduleFraction.width] at * <;> norm_num at * <;> omega)

private theorem abs_work (x : RawScheduleFraction) :
    FWork (rawScheduleAbs x) (x.width+1) := by
  have c1 := call_width .testLe x.num 0
  have c2 := call_width .sub 0 x.num
  simp only [FWork, rawScheduleAbs, trace_bind_value, trace_bind_calls,
    trace_pure_value, trace_pure_calls, rawScheduleCall, IntegerDyadicCall.value,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · split_ifs <;> simp only [RawScheduleFraction.width, zero_sub, Int.natAbs_neg] <;> omega
  · intro c hc
    rcases hc with h | h <;> subst c <;>
      simp only [RawScheduleFraction.width] at * <;> norm_num at * <;> omega

private theorem div_work (x y : RawScheduleFraction) :
    FWork (rawScheduleDiv x y) (x.width+y.width+2) := by
  have hi := inv_work y
  have hm := mul_work x (rawScheduleInv y).value
  have hiv := hi.1
  have hmv := hm.1
  constructor
  · change (rawScheduleMul x (rawScheduleInv y).value).value.width ≤ _
    omega
  · intro c hc
    change c ∈ (rawScheduleInv y).calls ++ (rawScheduleMul x (rawScheduleInv y).value).calls at hc
    rcases List.mem_append.mp hc with hc | hc
    · have h := hi.2 c hc
      omega
    · have h := hm.2 c hc
      omega

private theorem isize_double (a : ℤ) : (a+a).natAbs.size ≤ a.natAbs.size+1 := by
  apply Nat.size_le.mpr
  rw [show a+a = 2*a by ring, Int.natAbs_mul, pow_succ]
  have h := Nat.lt_size_self a.natAbs
  norm_num
  omega

private theorem precision_aux_width (N : ℤ) (fuel : ℕ) :
    ∀ (B : ℤ) (W : ℕ), 0 < B → N.natAbs.size+1 ≤ W → B.natAbs.size ≤ W →
    ∀ c ∈ (rawSchedulePrecisionAux N B fuel).calls, c.width ≤ 2*W+1 := by
  induction fuel with
  | zero =>
      intro B W hB hN hW c hc
      simp only [rawSchedulePrecisionAux, trace_bind_calls, trace_pure_calls,
        rawScheduleCall, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst c
      exact (call_width .testLe N B).trans (by omega)
  | succ fuel ih =>
      intro B W hB hN hW c hc
      simp only [rawSchedulePrecisionAux, trace_bind_calls, rawScheduleCall,
        IntegerDyadicCall.value] at hc
      by_cases h : N ≤ B
      · simp [h] at hc
        subst c
        exact (call_width .testLe N B).trans (by omega)
      · have hNpos : 0 < N := by omega
        have hBN : B.natAbs ≤ N.natAbs := by
          have hh : (B.natAbs : ℤ) ≤ (N.natAbs : ℤ) := by
            rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos hB, abs_of_pos hNpos]
            omega
          exact_mod_cast hh
        have hd : (B+B).natAbs.size ≤ W :=
          (isize_double B).trans (by have hh := Nat.size_le_size hBN; omega)
        simp only [if_neg h, show (0 : ℤ) ≠ 1 by decide, ite_false,
          trace_bind_calls, trace_bind_value, trace_pure_calls, trace_pure_value,
          rawScheduleCall, IntegerDyadicCall.value, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with hc | hc | hc
        · subst c
          exact (call_width .testLe N B).trans (by omega)
        · subst c
          exact (call_width .add B B).trans (by omega)
        · exact ih (B+B) W (by omega) hN hd c hc

private theorem precision_work (x : RawScheduleFraction) (hx : x.Valid) :
    (rawSchedulePrecision x).value ≤ 4*x.width+4 ∧
    ∀ c ∈ (rawSchedulePrecision x).calls, c.width ≤ 4*x.width+4 := by
  constructor
  · have h := (precision_spec x hx).2.1
    simp only [RawScheduleFraction.width]
    omega
  · intro c hc
    have hc' : c ∈ (rawSchedulePrecisionAux x.num x.den x.num.natAbs.size).calls := by
      simpa only [rawSchedulePrecision, trace_bind_calls, trace_pure_calls, List.append_nil] using hc
    have h := precision_aux_width x.num x.num.natAbs.size x.den
      (x.num.natAbs.size+x.den.natAbs.size+1) hx (by omega) (by omega) c hc'
    simp only [RawScheduleFraction.width]
    omega

private theorem bracket_work (x : RawScheduleFraction) (hx : x.Valid) (k : ℕ) :
    (⟨(rawScheduleBracket x k).value.high, (rawScheduleBracket x k).value.scale⟩ :
      RawScheduleFraction).width ≤ k+1 ∧
    (⟨(rawScheduleBracket x k).value.low, (rawScheduleBracket x k).value.scale⟩ :
      RawScheduleFraction).width ≤ k+1 ∧
    (rawScheduleBracket x k).calls.length = 9*k ∧
    (∀ c ∈ (rawScheduleBracket x k).calls, c.width ≤ 2*x.width+2*k+7) := by
  have hd : 0 < x.den.natAbs := Int.natAbs_pos.mpr (ne_of_gt hx)
  have h := integer_dyadic_generated_consumers.1 x.num x.den.natAbs k hd
  let z := integerDyadicBisection x.num x.den.natAbs k
  have hspos : 0 < z.scale := by dsimp [z]; rw [h.1]; positivity
  have hs : z.scale.natAbs.size = k+1 := by
    dsimp [z]
    rw [h.1]
    simp [Int.natAbs_pow, Nat.size_pow]
  have small : ∀ n : ℤ, 0 ≤ n → n ≤ z.scale → n.natAbs.size ≤ k+1 := by
    intro n hn hns
    have hh : n.natAbs ≤ z.scale.natAbs := by
      have hh' : (n.natAbs : ℤ) ≤ (z.scale.natAbs : ℤ) := by
        rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_nonneg hn, abs_of_pos hspos]
        exact hns
      exact_mod_cast hh'
    exact (Nat.size_le_size hh).trans_eq hs
  have hl : 0 ≤ z.low := h.2.1
  have hh : z.high = z.low+1 := h.2.2.1
  have hhs : z.high ≤ z.scale := h.2.2.2.1
  have wh := small z.high (by omega) hhs
  have wl := small z.low hl (by omega)
  refine ⟨?_, ?_, h.2.2.2.2.2.2.1, ?_⟩
  · change max z.high.natAbs.size z.scale.natAbs.size ≤ k+1
    omega
  · change max z.low.natAbs.size z.scale.natAbs.size ≤ k+1
    omega
  · intro c hc
    have hc' := h.2.2.2.2.2.2.2 c hc
    have hw := (integer_dyadic_work_bound_width x.num x.den.natAbs k).1
    simp only [RawScheduleFraction.width]
    omega

private theorem nat_size_self (n : ℕ) : n.size ≤ n := by
  apply Nat.size_le.mpr
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

private theorem toNat_width (z : ℤ) : (z.toNat : ℤ).natAbs.size ≤ z.natAbs.size := by
  cases z <;> simp

private theorem fwork_mono {r : RawScheduleTrace RawScheduleFraction} {W V : ℕ}
    (h : FWork r W) (hw : W ≤ V) : FWork r V :=
  ⟨h.1.trans hw, fun c hc => (h.2 c hc).trans hw⟩

private theorem call_work (op : IntegerDyadicOp) (a b : ℤ) :
    (rawScheduleCall op a b).value.natAbs.size ≤ a.natAbs.size+b.natAbs.size+1 ∧
    ∀ c ∈ (rawScheduleCall op a b).calls, c.width ≤ a.natAbs.size+b.natAbs.size+1 := by
  have h := call_width op a b
  constructor
  · change (IntegerDyadicCall.mk op a b).value.natAbs.size ≤ _
    simp only [IntegerDyadicCall.width] at h
    omega
  · intro c hc
    simp only [rawScheduleCall, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst c
    exact h

private theorem schedule_work (A Ω T E Z : BinaryRationalInput) :
    let run := computedRawSchedule A Ω T E Z
    let r := run.value
    let L := A.bits+Ω.bits+T.bits+E.bits+Z.bits
    run.calls.length ≤ 65536*(1+r.frequencyBits+r.phaseScale+r.phasePrecision+
      r.prepareBits+r.windowBits+r.retryFuel) ∧
    (∀ c ∈ run.calls, c.width ≤ 65536*(L+r.frequencyBits+1)) ∧
    (∀ x ∈ r.integers, x.natAbs.size ≤ 65536*(L+r.frequencyBits+1))
 := by
  dsimp only
  let B := A.bits+Ω.bits+T.bits+E.bits+Z.bits+1
  have hB : 1 ≤ B := by dsimp [B]; omega
  have B_eq : B = A.bits+Ω.bits+T.bits+E.bits+Z.bits+1 := rfl
  let a := binaryInputFraction A
  have v_a : a.Valid := input_valid A
  have b_a : a.width ≤ B := (binary_input_fraction_width_le A).trans (by dsimp [B]; omega)
  let omega := binaryInputFraction Ω
  have v_omega : omega.Valid := input_valid Ω
  have b_omega : omega.width ≤ B := (binary_input_fraction_width_le Ω).trans (by dsimp [B]; omega)
  let t := binaryInputFraction T
  have v_t : t.Valid := input_valid T
  have b_t : t.width ≤ B := (binary_input_fraction_width_le T).trans (by dsimp [B]; omega)
  let eps := binaryInputFraction E
  have v_eps : eps.Valid := input_valid E
  have b_eps : eps.width ≤ B := (binary_input_fraction_width_le E).trans (by dsimp [B]; omega)
  let zeta := binaryInputFraction Z
  have v_zeta : zeta.Valid := input_valid Z
  have b_zeta : zeta.width ≤ B := (binary_input_fraction_width_le Z).trans (by dsimp [B]; omega)
  let one := rawScheduleInteger 1
  have v_one : one.Valid := integer_valid 1
  have b_one : one.width ≤ 1*B := by
    have hh : one.width = 1 := by
      change max (Nat.size (2^0)) (Nat.size 1) = 1
      simp only [Nat.size_pow, Nat.size_one]
      omega
    rw [hh]
    clear * - hB
    omega
  let c2 := rawScheduleInteger 2
  have v_c2 : c2.Valid := integer_valid 2
  have b_c2 : c2.width ≤ 2*B := by
    have hh : c2.width = 2 := by
      change max (Nat.size (2^1)) (Nat.size 1) = 2
      simp only [Nat.size_pow, Nat.size_one]
      omega
    rw [hh]
    clear * - hB
    omega
  let c4 := rawScheduleInteger 4
  have v_c4 : c4.Valid := integer_valid 4
  have b_c4 : c4.width ≤ 3*B := by
    have hh : c4.width = 3 := by
      change max (Nat.size (2^2)) (Nat.size 1) = 3
      simp only [Nat.size_pow, Nat.size_one]
      omega
    rw [hh]
    clear * - hB
    omega
  let c16 := rawScheduleInteger 16
  have v_c16 : c16.Valid := integer_valid 16
  have b_c16 : c16.width ≤ 5*B := by
    have hh : c16.width = 5 := by
      change max (Nat.size (2^4)) (Nat.size 1) = 5
      simp only [Nat.size_pow, Nat.size_one]
      omega
    rw [hh]
    clear * - hB
    omega
  let c1024 := rawScheduleInteger 1024
  have v_c1024 : c1024.Valid := integer_valid 1024
  have b_c1024 : c1024.width ≤ 11*B := by
    have hh : c1024.width = 11 := by
      change max (Nat.size (2^10)) (Nat.size 1) = 11
      simp only [Nat.size_pow, Nat.size_one]
      omega
    rw [hh]
    clear * - hB
    omega
  let aAbs := (rawScheduleAbs a).value
  have v_aAbs : aAbs.Valid := abs_valid a v_a
  have w_aAbs : FWork (rawScheduleAbs a) (2*B) :=
    fwork_mono (abs_work a) (by clear * - hB b_a; omega)
  have b_aAbs : aAbs.width ≤ 2*B := w_aAbs.1
  let omegaAbs := (rawScheduleAbs omega).value
  have v_omegaAbs : omegaAbs.Valid := abs_valid omega v_omega
  have w_omegaAbs : FWork (rawScheduleAbs omega) (2*B) :=
    fwork_mono (abs_work omega) (by clear * - hB b_omega; omega)
  have b_omegaAbs : omegaAbs.width ≤ 2*B := w_omegaAbs.1
  let tAbs := (rawScheduleAbs t).value
  have v_tAbs : tAbs.Valid := abs_valid t v_t
  have w_tAbs : FWork (rawScheduleAbs t) (2*B) :=
    fwork_mono (abs_work t) (by clear * - hB b_t; omega)
  have b_tAbs : tAbs.width ≤ 2*B := w_tAbs.1
  let sumAbs := (rawScheduleAdd omegaAbs aAbs).value
  have v_sumAbs : sumAbs.Valid := add_valid omegaAbs aAbs v_omegaAbs v_aAbs
  have w_sumAbs : FWork (rawScheduleAdd omegaAbs aAbs) (10*B) :=
    fwork_mono (add_work omegaAbs aAbs) (by clear * - hB b_omegaAbs b_aAbs; omega)
  have b_sumAbs : sumAbs.width ≤ 10*B := w_sumAbs.1
  let omegaSquare := (rawScheduleMul omega omega).value
  have v_omegaSquare : omegaSquare.Valid := mul_valid omega omega v_omega v_omega
  have w_omegaSquare : FWork (rawScheduleMul omega omega) (3*B) :=
    fwork_mono (mul_work omega omega) (by clear * - hB b_omega; omega)
  have b_omegaSquare : omegaSquare.width ≤ 3*B := w_omegaSquare.1
  let aSquare := (rawScheduleMul a a).value
  have v_aSquare : aSquare.Valid := mul_valid a a v_a v_a
  have w_aSquare : FWork (rawScheduleMul a a) (3*B) :=
    fwork_mono (mul_work a a) (by clear * - hB b_a; omega)
  have b_aSquare : aSquare.width ≤ 3*B := w_aSquare.1
  let gap := (rawScheduleSub omegaSquare aSquare).value
  have v_gap : gap.Valid := sub_valid omegaSquare aSquare v_omegaSquare v_aSquare
  have w_gap : FWork (rawScheduleSub omegaSquare aSquare) (14*B) :=
    fwork_mono (sub_work omegaSquare aSquare) (by clear * - hB b_omegaSquare b_aSquare; omega)
  have b_gap : gap.width ≤ 14*B := w_gap.1
  let lower := (rawScheduleDiv gap omega).value
  have v_lower : lower.Valid := div_valid gap omega v_gap v_omega
  have w_lower : FWork (rawScheduleDiv gap omega) (17*B) :=
    fwork_mono (div_work gap omega) (by clear * - hB b_gap b_omega; omega)
  have b_lower : lower.width ≤ 17*B := w_lower.1
  let roughRatio := (rawScheduleDiv sumAbs lower).value
  have v_roughRatio : roughRatio.Valid := div_valid sumAbs lower v_sumAbs v_lower
  have w_roughRatio : FWork (rawScheduleDiv sumAbs lower) (29*B) :=
    fwork_mono (div_work sumAbs lower) (by clear * - hB b_sumAbs b_lower; omega)
  have b_roughRatio : roughRatio.width ≤ 29*B := w_roughRatio.1
  let roughRadius := (rawScheduleAdd one roughRatio).value
  have v_roughRadius : roughRadius.Valid := add_valid one roughRatio v_one v_roughRatio
  have w_roughRadius : FWork (rawScheduleAdd one roughRatio) (62*B) :=
    fwork_mono (add_work one roughRatio) (by clear * - hB b_one b_roughRatio; omega)
  have b_roughRadius : roughRadius.width ≤ 62*B := w_roughRadius.1
  let timeRatio := (rawScheduleDiv tAbs lower).value
  have v_timeRatio : timeRatio.Valid := div_valid tAbs lower v_tAbs v_lower
  have w_timeRatio : FWork (rawScheduleDiv tAbs lower) (21*B) :=
    fwork_mono (div_work tAbs lower) (by clear * - hB b_tAbs b_lower; omega)
  have b_timeRatio : timeRatio.width ≤ 21*B := w_timeRatio.1
  let lowerSquare := (rawScheduleMul lower lower).value
  have v_lowerSquare : lowerSquare.Valid := mul_valid lower lower v_lower v_lower
  have w_lowerSquare : FWork (rawScheduleMul lower lower) (35*B) :=
    fwork_mono (mul_work lower lower) (by clear * - hB b_lower; omega)
  have b_lowerSquare : lowerSquare.width ≤ 35*B := w_lowerSquare.1
  let inverseLowerSquare := (rawScheduleInv lowerSquare).value
  have v_inverseLowerSquare : inverseLowerSquare.Valid := inv_valid lowerSquare v_lowerSquare
  have w_inverseLowerSquare : FWork (rawScheduleInv lowerSquare) (36*B) :=
    fwork_mono (inv_work lowerSquare) (by clear * - hB b_lowerSquare; omega)
  have b_inverseLowerSquare : inverseLowerSquare.width ≤ 36*B := w_inverseLowerSquare.1
  let sensitivityInner := (rawScheduleAdd timeRatio inverseLowerSquare).value
  have v_sensitivityInner : sensitivityInner.Valid := add_valid timeRatio inverseLowerSquare v_timeRatio v_inverseLowerSquare
  have w_sensitivityInner : FWork (rawScheduleAdd timeRatio inverseLowerSquare) (116*B) :=
    fwork_mono (add_work timeRatio inverseLowerSquare) (by clear * - hB b_timeRatio b_inverseLowerSquare; omega)
  have b_sensitivityInner : sensitivityInner.width ≤ 116*B := w_sensitivityInner.1
  let sensitivityProduct := (rawScheduleMul sumAbs sensitivityInner).value
  have v_sensitivityProduct : sensitivityProduct.Valid := mul_valid sumAbs sensitivityInner v_sumAbs v_sensitivityInner
  have w_sensitivityProduct : FWork (rawScheduleMul sumAbs sensitivityInner) (127*B) :=
    fwork_mono (mul_work sumAbs sensitivityInner) (by clear * - hB b_sumAbs b_sensitivityInner; omega)
  have b_sensitivityProduct : sensitivityProduct.width ≤ 127*B := w_sensitivityProduct.1
  let sensitivity := (rawScheduleAdd tAbs sensitivityProduct).value
  have v_sensitivity : sensitivity.Valid := add_valid tAbs sensitivityProduct v_tAbs v_sensitivityProduct
  have w_sensitivity : FWork (rawScheduleAdd tAbs sensitivityProduct) (260*B) :=
    fwork_mono (add_work tAbs sensitivityProduct) (by clear * - hB b_tAbs b_sensitivityProduct; omega)
  have b_sensitivity : sensitivity.width ≤ 260*B := w_sensitivity.1
  let aOverOmega := (rawScheduleDiv a omega).value
  have v_aOverOmega : aOverOmega.Valid := div_valid a omega v_a v_omega
  have w_aOverOmega : FWork (rawScheduleDiv a omega) (4*B) :=
    fwork_mono (div_work a omega) (by clear * - hB b_a b_omega; omega)
  have b_aOverOmega : aOverOmega.width ≤ 4*B := w_aOverOmega.1
  let ratioSquare := (rawScheduleMul aOverOmega aOverOmega).value
  have v_ratioSquare : ratioSquare.Valid := mul_valid aOverOmega aOverOmega v_aOverOmega v_aOverOmega
  have w_ratioSquare : FWork (rawScheduleMul aOverOmega aOverOmega) (9*B) :=
    fwork_mono (mul_work aOverOmega aOverOmega) (by clear * - hB b_aOverOmega; omega)
  have b_ratioSquare : ratioSquare.width ≤ 9*B := w_ratioSquare.1
  let ratio := (rawScheduleSub one ratioSquare).value
  have v_ratio : ratio.Valid := sub_valid one ratioSquare v_one v_ratioSquare
  have w_ratio : FWork (rawScheduleSub one ratioSquare) (22*B) :=
    fwork_mono (sub_work one ratioSquare) (by clear * - hB b_one b_ratioSquare; omega)
  have b_ratio : ratio.width ≤ 22*B := w_ratio.1
  let f0 := (rawScheduleMul c16 omega).value
  have v_f0 : f0.Valid := mul_valid c16 omega v_c16 v_omega
  have w_f0 : FWork (rawScheduleMul c16 omega) (7*B) :=
    fwork_mono (mul_work c16 omega) (by clear * - hB b_c16 b_omega; omega)
  have b_f0 : f0.width ≤ 7*B := w_f0.1
  let f1 := (rawScheduleMul f0 roughRadius).value
  have v_f1 : f1.Valid := mul_valid f0 roughRadius v_f0 v_roughRadius
  have w_f1 : FWork (rawScheduleMul f0 roughRadius) (70*B) :=
    fwork_mono (mul_work f0 roughRadius) (by clear * - hB b_f0 b_roughRadius; omega)
  have b_f1 : f1.width ≤ 70*B := w_f1.1
  let f2 := (rawScheduleMul f1 sensitivity).value
  have v_f2 : f2.Valid := mul_valid f1 sensitivity v_f1 v_sensitivity
  have w_f2 : FWork (rawScheduleMul f1 sensitivity) (331*B) :=
    fwork_mono (mul_work f1 sensitivity) (by clear * - hB b_f1 b_sensitivity; omega)
  have b_f2 : f2.width ≤ 331*B := w_f2.1
  let frequencyPrecisionArgument := (rawScheduleDiv f2 eps).value
  have v_frequencyPrecisionArgument : frequencyPrecisionArgument.Valid := div_valid f2 eps v_f2 v_eps
  have w_frequencyPrecisionArgument : FWork (rawScheduleDiv f2 eps) (334*B) :=
    fwork_mono (div_work f2 eps) (by clear * - hB b_f2 b_eps; omega)
  have b_frequencyPrecisionArgument : frequencyPrecisionArgument.width ≤ 334*B := w_frequencyPrecisionArgument.1
  let frequencyBits := (rawSchedulePrecision frequencyPrecisionArgument).value
  have pw_frequencyBits := precision_work frequencyPrecisionArgument v_frequencyPrecisionArgument
  have w_frequencyBits : frequencyBits ≤ 1340*B ∧ ∀ c ∈ (rawSchedulePrecision frequencyPrecisionArgument).calls, c.width ≤ 1340*B :=
    ⟨pw_frequencyBits.1.trans (by clear * - hB b_frequencyPrecisionArgument; omega), fun c hc => (pw_frequencyBits.2 c hc).trans (by clear * - hB b_frequencyPrecisionArgument; omega)⟩
  have b_frequencyBits : frequencyBits ≤ 1340*B := w_frequencyBits.1
  have bs_frequencyBits : frequencyBits.size ≤ 1340*B := (nat_size_self frequencyBits).trans b_frequencyBits
  have cnt_frequencyBits : (rawSchedulePrecision frequencyPrecisionArgument).calls.length = 2*frequencyBits+1 := (precision_spec frequencyPrecisionArgument v_frequencyPrecisionArgument).2.2
  let bracket := (rawScheduleBracket ratio frequencyBits).value
  have bw := bracket_work ratio v_ratio frequencyBits
  let high : RawScheduleFraction := ⟨bracket.high,bracket.scale⟩
  have v_high : high.Valid := bracket_high_valid ratio v_ratio frequencyBits
  have b_high : high.width ≤ 1341*B := (bw.1).trans (by clear * - hB b_frequencyBits; omega)
  let low : RawScheduleFraction := ⟨bracket.low,bracket.scale⟩
  have v_low : low.Valid := bracket_low_valid ratio v_ratio frequencyBits
  have b_low : low.width ≤ 1341*B := (bw.2.1).trans (by clear * - hB b_frequencyBits; omega)
  have w_bracket : ∀ c ∈ (rawScheduleBracket ratio frequencyBits).calls, c.width ≤ 2731*B :=
    fun c hc => (bw.2.2.2 c hc).trans (by clear * - hB b_ratio b_frequencyBits; omega)
  have cnt_bracket : (rawScheduleBracket ratio frequencyBits).calls.length = 9*frequencyBits := bw.2.2.1
  let frequency := (rawScheduleMul omega high).value
  have v_frequency : frequency.Valid := mul_valid omega high v_omega v_high
  have w_frequency : FWork (rawScheduleMul omega high) (1343*B) :=
    fwork_mono (mul_work omega high) (by clear * - hB b_omega b_high; omega)
  have b_frequency : frequency.width ≤ 1343*B := w_frequency.1
  let phaseArgument := (rawScheduleMul frequency t).value
  have v_phaseArgument : phaseArgument.Valid := mul_valid frequency t v_frequency v_t
  have w_phaseArgument : FWork (rawScheduleMul frequency t) (1345*B) :=
    fwork_mono (mul_work frequency t) (by clear * - hB b_frequency b_t; omega)
  have b_phaseArgument : phaseArgument.width ≤ 1345*B := w_phaseArgument.1
  let phaseAbs := (rawScheduleAbs phaseArgument).value
  have v_phaseAbs : phaseAbs.Valid := abs_valid phaseArgument v_phaseArgument
  have w_phaseAbs : FWork (rawScheduleAbs phaseArgument) (1346*B) :=
    fwork_mono (abs_work phaseArgument) (by clear * - hB b_phaseArgument; omega)
  have b_phaseAbs : phaseAbs.width ≤ 1346*B := w_phaseAbs.1
  let phaseScaleArgument := (rawScheduleMul c2 phaseAbs).value
  have v_phaseScaleArgument : phaseScaleArgument.Valid := mul_valid c2 phaseAbs v_c2 v_phaseAbs
  have w_phaseScaleArgument : FWork (rawScheduleMul c2 phaseAbs) (1349*B) :=
    fwork_mono (mul_work c2 phaseAbs) (by clear * - hB b_c2 b_phaseAbs; omega)
  have b_phaseScaleArgument : phaseScaleArgument.width ≤ 1349*B := w_phaseScaleArgument.1
  let phaseScale := (rawSchedulePrecision phaseScaleArgument).value
  have pw_phaseScale := precision_work phaseScaleArgument v_phaseScaleArgument
  have w_phaseScale : phaseScale ≤ 5400*B ∧ ∀ c ∈ (rawSchedulePrecision phaseScaleArgument).calls, c.width ≤ 5400*B :=
    ⟨pw_phaseScale.1.trans (by clear * - hB b_phaseScaleArgument; omega), fun c hc => (pw_phaseScale.2 c hc).trans (by clear * - hB b_phaseScaleArgument; omega)⟩
  have b_phaseScale : phaseScale ≤ 5400*B := w_phaseScale.1
  have bs_phaseScale : phaseScale.size ≤ 5400*B := (nat_size_self phaseScale).trans b_phaseScale
  have cnt_phaseScale : (rawSchedulePrecision phaseScaleArgument).calls.length = 2*phaseScale+1 := (precision_spec phaseScaleArgument v_phaseScaleArgument).2.2
  let roughSquare := (rawScheduleMul roughRadius roughRadius).value
  have v_roughSquare : roughSquare.Valid := mul_valid roughRadius roughRadius v_roughRadius v_roughRadius
  have w_roughSquare : FWork (rawScheduleMul roughRadius roughRadius) (125*B) :=
    fwork_mono (mul_work roughRadius roughRadius) (by clear * - hB b_roughRadius; omega)
  have b_roughSquare : roughSquare.width ≤ 125*B := w_roughSquare.1
  let h0 := (rawScheduleMul c16 roughSquare).value
  have v_h0 : h0.Valid := mul_valid c16 roughSquare v_c16 v_roughSquare
  have w_h0 : FWork (rawScheduleMul c16 roughSquare) (131*B) :=
    fwork_mono (mul_work c16 roughSquare) (by clear * - hB b_c16 b_roughSquare; omega)
  have b_h0 : h0.width ≤ 131*B := w_h0.1
  let phaseRemainderArgument := (rawScheduleDiv h0 eps).value
  have v_phaseRemainderArgument : phaseRemainderArgument.Valid := div_valid h0 eps v_h0 v_eps
  have w_phaseRemainderArgument : FWork (rawScheduleDiv h0 eps) (134*B) :=
    fwork_mono (div_work h0 eps) (by clear * - hB b_h0 b_eps; omega)
  have b_phaseRemainderArgument : phaseRemainderArgument.width ≤ 134*B := w_phaseRemainderArgument.1
  let phaseRemainder := (rawSchedulePrecision phaseRemainderArgument).value
  have pw_phaseRemainder := precision_work phaseRemainderArgument v_phaseRemainderArgument
  have w_phaseRemainder : phaseRemainder ≤ 540*B ∧ ∀ c ∈ (rawSchedulePrecision phaseRemainderArgument).calls, c.width ≤ 540*B :=
    ⟨pw_phaseRemainder.1.trans (by clear * - hB b_phaseRemainderArgument; omega), fun c hc => (pw_phaseRemainder.2 c hc).trans (by clear * - hB b_phaseRemainderArgument; omega)⟩
  have b_phaseRemainder : phaseRemainder ≤ 540*B := w_phaseRemainder.1
  have bs_phaseRemainder : phaseRemainder.size ≤ 540*B := (nat_size_self phaseRemainder).trans b_phaseRemainder
  have cnt_phaseRemainder : (rawSchedulePrecision phaseRemainderArgument).calls.length = 2*phaseRemainder+1 := (precision_spec phaseRemainderArgument v_phaseRemainderArgument).2.2
  let twicePhaseScale := (rawScheduleCall .add (phaseScale : ℤ) (phaseScale : ℤ)).value
  have iw_twicePhaseScale := call_work .add (phaseScale : ℤ) (phaseScale : ℤ)
  have w_twicePhaseScale : twicePhaseScale.natAbs.size ≤ 10801*B ∧ ∀ c ∈ (rawScheduleCall .add (phaseScale : ℤ) (phaseScale : ℤ)).calls, c.width ≤ 10801*B := by
    refine ⟨iw_twicePhaseScale.1.trans ?_, fun c hc => (iw_twicePhaseScale.2 c hc).trans ?_⟩ <;>
      clear * - hB bs_phaseScale <;>
      simp only [Int.natAbs_natCast,
        show (2 : ℤ).natAbs.size = 2 from Nat.size_pow (n := 1),
        show (8 : ℤ).natAbs.size = 4 from Nat.size_pow (n := 3)] <;> omega
  have b_twicePhaseScale : twicePhaseScale.natAbs.size ≤ 10801*B := w_twicePhaseScale.1
  let phaseBase := (rawScheduleCall .add twicePhaseScale 2).value
  have iw_phaseBase := call_work .add twicePhaseScale 2
  have w_phaseBase : phaseBase.natAbs.size ≤ 10804*B ∧ ∀ c ∈ (rawScheduleCall .add twicePhaseScale 2).calls, c.width ≤ 10804*B := by
    refine ⟨iw_phaseBase.1.trans ?_, fun c hc => (iw_phaseBase.2 c hc).trans ?_⟩ <;>
      clear * - hB b_twicePhaseScale <;>
      simp only [Int.natAbs_natCast,
        show (2 : ℤ).natAbs.size = 2 from Nat.size_pow (n := 1),
        show (8 : ℤ).natAbs.size = 4 from Nat.size_pow (n := 3)] <;> omega
  have b_phaseBase : phaseBase.natAbs.size ≤ 10804*B := w_phaseBase.1
  let phasePrecisionInt := (rawScheduleCall .add phaseBase (phaseRemainder : ℤ)).value
  have iw_phasePrecisionInt := call_work .add phaseBase (phaseRemainder : ℤ)
  have w_phasePrecisionInt : phasePrecisionInt.natAbs.size ≤ 11345*B ∧ ∀ c ∈ (rawScheduleCall .add phaseBase (phaseRemainder : ℤ)).calls, c.width ≤ 11345*B := by
    refine ⟨iw_phasePrecisionInt.1.trans ?_, fun c hc => (iw_phasePrecisionInt.2 c hc).trans ?_⟩ <;>
      clear * - hB b_phaseBase bs_phaseRemainder <;>
      simp only [Int.natAbs_natCast,
        show (2 : ℤ).natAbs.size = 2 from Nat.size_pow (n := 1),
        show (8 : ℤ).natAbs.size = 4 from Nat.size_pow (n := 3)] <;> omega
  have b_phasePrecisionInt : phasePrecisionInt.natAbs.size ≤ 11345*B := w_phasePrecisionInt.1
  let roughPlusOne := (rawScheduleAdd roughRadius one).value
  have v_roughPlusOne : roughPlusOne.Valid := add_valid roughRadius one v_roughRadius v_one
  have w_roughPlusOne : FWork (rawScheduleAdd roughRadius one) (128*B) :=
    fwork_mono (add_work roughRadius one) (by clear * - hB b_roughRadius b_one; omega)
  have b_roughPlusOne : roughPlusOne.width ≤ 128*B := w_roughPlusOne.1
  let b0 := (rawScheduleMul c1024 roughRadius).value
  have v_b0 : b0.Valid := mul_valid c1024 roughRadius v_c1024 v_roughRadius
  have w_b0 : FWork (rawScheduleMul c1024 roughRadius) (74*B) :=
    fwork_mono (mul_work c1024 roughRadius) (by clear * - hB b_c1024 b_roughRadius; omega)
  have b_b0 : b0.width ≤ 74*B := w_b0.1
  let b1 := (rawScheduleMul b0 roughPlusOne).value
  have v_b1 : b1.Valid := mul_valid b0 roughPlusOne v_b0 v_roughPlusOne
  have w_b1 : FWork (rawScheduleMul b0 roughPlusOne) (203*B) :=
    fwork_mono (mul_work b0 roughPlusOne) (by clear * - hB b_b0 b_roughPlusOne; omega)
  have b_b1 : b1.width ≤ 203*B := w_b1.1
  let prepareArgument := (rawScheduleDiv b1 eps).value
  have v_prepareArgument : prepareArgument.Valid := div_valid b1 eps v_b1 v_eps
  have w_prepareArgument : FWork (rawScheduleDiv b1 eps) (206*B) :=
    fwork_mono (div_work b1 eps) (by clear * - hB b_b1 b_eps; omega)
  have b_prepareArgument : prepareArgument.width ≤ 206*B := w_prepareArgument.1
  let prepareBits := (rawSchedulePrecision prepareArgument).value
  have pw_prepareBits := precision_work prepareArgument v_prepareArgument
  have w_prepareBits : prepareBits ≤ 828*B ∧ ∀ c ∈ (rawSchedulePrecision prepareArgument).calls, c.width ≤ 828*B :=
    ⟨pw_prepareBits.1.trans (by clear * - hB b_prepareArgument; omega), fun c hc => (pw_prepareBits.2 c hc).trans (by clear * - hB b_prepareArgument; omega)⟩
  have b_prepareBits : prepareBits ≤ 828*B := w_prepareBits.1
  have bs_prepareBits : prepareBits.size ≤ 828*B := (nat_size_self prepareBits).trans b_prepareBits
  have cnt_prepareBits : (rawSchedulePrecision prepareArgument).calls.length = 2*prepareBits+1 := (precision_spec prepareArgument v_prepareArgument).2.2
  let tightLower := (rawScheduleMul omega low).value
  have v_tightLower : tightLower.Valid := mul_valid omega low v_omega v_low
  have w_tightLower : FWork (rawScheduleMul omega low) (1343*B) :=
    fwork_mono (mul_work omega low) (by clear * - hB b_omega b_low; omega)
  have b_tightLower : tightLower.width ≤ 1343*B := w_tightLower.1
  let omegaPlusA := (rawScheduleAdd omega a).value
  have v_omegaPlusA : omegaPlusA.Valid := add_valid omega a v_omega v_a
  have w_omegaPlusA : FWork (rawScheduleAdd omega a) (6*B) :=
    fwork_mono (add_work omega a) (by clear * - hB b_omega b_a; omega)
  have b_omegaPlusA : omegaPlusA.width ≤ 6*B := w_omegaPlusA.1
  let tightRatio := (rawScheduleDiv omegaPlusA tightLower).value
  have v_tightRatio : tightRatio.Valid := div_valid omegaPlusA tightLower v_omegaPlusA v_tightLower
  have w_tightRatio : FWork (rawScheduleDiv omegaPlusA tightLower) (1351*B) :=
    fwork_mono (div_work omegaPlusA tightLower) (by clear * - hB b_omegaPlusA b_tightLower; omega)
  have b_tightRatio : tightRatio.width ≤ 1351*B := w_tightRatio.1
  let tightRadius := (rawScheduleAdd one tightRatio).value
  have v_tightRadius : tightRadius.Valid := add_valid one tightRatio v_one v_tightRatio
  have w_tightRadius : FWork (rawScheduleAdd one tightRatio) (2706*B) :=
    fwork_mono (add_work one tightRatio) (by clear * - hB b_one b_tightRatio; omega)
  have b_tightRadius : tightRadius.width ≤ 2706*B := w_tightRadius.1
  let tightSquare := (rawScheduleMul tightRadius tightRadius).value
  have v_tightSquare : tightSquare.Valid := mul_valid tightRadius tightRadius v_tightRadius v_tightRadius
  have w_tightSquare : FWork (rawScheduleMul tightRadius tightRadius) (5413*B) :=
    fwork_mono (mul_work tightRadius tightRadius) (by clear * - hB b_tightRadius; omega)
  have b_tightSquare : tightSquare.width ≤ 5413*B := w_tightSquare.1
  let windowArgument := (rawScheduleMul c4 tightSquare).value
  have v_windowArgument : windowArgument.Valid := mul_valid c4 tightSquare v_c4 v_tightSquare
  have w_windowArgument : FWork (rawScheduleMul c4 tightSquare) (5417*B) :=
    fwork_mono (mul_work c4 tightSquare) (by clear * - hB b_c4 b_tightSquare; omega)
  have b_windowArgument : windowArgument.width ≤ 5417*B := w_windowArgument.1
  let windowBits := (rawSchedulePrecision windowArgument).value
  have pw_windowBits := precision_work windowArgument v_windowArgument
  have w_windowBits : windowBits ≤ 21672*B ∧ ∀ c ∈ (rawSchedulePrecision windowArgument).calls, c.width ≤ 21672*B :=
    ⟨pw_windowBits.1.trans (by clear * - hB b_windowArgument; omega), fun c hc => (pw_windowBits.2 c hc).trans (by clear * - hB b_windowArgument; omega)⟩
  have b_windowBits : windowBits ≤ 21672*B := w_windowBits.1
  have bs_windowBits : windowBits.size ≤ 21672*B := (nat_size_self windowBits).trans b_windowBits
  have cnt_windowBits : (rawSchedulePrecision windowArgument).calls.length = 2*windowBits+1 := (precision_spec windowArgument v_windowArgument).2.2
  let retryArgument := (rawScheduleInv zeta).value
  have v_retryArgument : retryArgument.Valid := inv_valid zeta v_zeta
  have w_retryArgument : FWork (rawScheduleInv zeta) (2*B) :=
    fwork_mono (inv_work zeta) (by clear * - hB b_zeta; omega)
  have b_retryArgument : retryArgument.width ≤ 2*B := w_retryArgument.1
  let retryBits := (rawSchedulePrecision retryArgument).value
  have pw_retryBits := precision_work retryArgument v_retryArgument
  have w_retryBits : retryBits ≤ 12*B ∧ ∀ c ∈ (rawSchedulePrecision retryArgument).calls, c.width ≤ 12*B :=
    ⟨pw_retryBits.1.trans (by clear * - hB b_retryArgument; omega), fun c hc => (pw_retryBits.2 c hc).trans (by clear * - hB b_retryArgument; omega)⟩
  have b_retryBits : retryBits ≤ 12*B := w_retryBits.1
  have bs_retryBits : retryBits.size ≤ 12*B := (nat_size_self retryBits).trans b_retryBits
  have cnt_retryBits : (rawSchedulePrecision retryArgument).calls.length = 2*retryBits+1 := (precision_spec retryArgument v_retryArgument).2.2
  let retryFuelInt := (rawScheduleCall .mul 8 (retryBits : ℤ)).value
  have iw_retryFuelInt := call_work .mul 8 (retryBits : ℤ)
  have w_retryFuelInt : retryFuelInt.natAbs.size ≤ 17*B ∧ ∀ c ∈ (rawScheduleCall .mul 8 (retryBits : ℤ)).calls, c.width ≤ 17*B := by
    refine ⟨iw_retryFuelInt.1.trans ?_, fun c hc => (iw_retryFuelInt.2 c hc).trans ?_⟩ <;>
      clear * - hB bs_retryBits <;>
      simp only [Int.natAbs_natCast,
        show (2 : ℤ).natAbs.size = 2 from Nat.size_pow (n := 1),
        show (8 : ℤ).natAbs.size = 4 from Nat.size_pow (n := 3)] <;> omega
  have b_retryFuelInt : retryFuelInt.natAbs.size ≤ 17*B := w_retryFuelInt.1
  have hlen : (computedRawSchedule A Ω T E Z).calls.length =
      146+11*frequencyBits+2*phaseScale+2*phaseRemainder+2*prepareBits+2*windowBits+2*retryBits := by
    -- Bind associates traces to the right, whereas the notation `++` parses to the left.
    change ((rawScheduleAbs a).calls ++ ((rawScheduleAbs omega).calls ++ ((rawScheduleAbs t).calls ++ ((rawScheduleAdd omegaAbs aAbs).calls ++ ((rawScheduleMul omega omega).calls ++ ((rawScheduleMul a a).calls ++ ((rawScheduleSub omegaSquare aSquare).calls ++ ((rawScheduleDiv gap omega).calls ++ ((rawScheduleDiv sumAbs lower).calls ++ ((rawScheduleAdd one roughRatio).calls ++ ((rawScheduleDiv tAbs lower).calls ++ ((rawScheduleMul lower lower).calls ++ ((rawScheduleInv lowerSquare).calls ++ ((rawScheduleAdd timeRatio inverseLowerSquare).calls ++ ((rawScheduleMul sumAbs sensitivityInner).calls ++ ((rawScheduleAdd tAbs sensitivityProduct).calls ++ ((rawScheduleDiv a omega).calls ++ ((rawScheduleMul aOverOmega aOverOmega).calls ++ ((rawScheduleSub one ratioSquare).calls ++ ((rawScheduleMul c16 omega).calls ++ ((rawScheduleMul f0 roughRadius).calls ++ ((rawScheduleMul f1 sensitivity).calls ++ ((rawScheduleDiv f2 eps).calls ++ ((rawSchedulePrecision frequencyPrecisionArgument).calls ++ ((rawScheduleBracket ratio frequencyBits).calls ++ ((rawScheduleMul omega high).calls ++ ((rawScheduleMul frequency t).calls ++ ((rawScheduleAbs phaseArgument).calls ++ ((rawScheduleMul c2 phaseAbs).calls ++ ((rawSchedulePrecision phaseScaleArgument).calls ++ ((rawScheduleMul roughRadius roughRadius).calls ++ ((rawScheduleMul c16 roughSquare).calls ++ ((rawScheduleDiv h0 eps).calls ++ ((rawSchedulePrecision phaseRemainderArgument).calls ++ ((rawScheduleCall .add (phaseScale : ℤ) (phaseScale : ℤ)).calls ++ ((rawScheduleCall .add twicePhaseScale 2).calls ++ ((rawScheduleCall .add phaseBase (phaseRemainder : ℤ)).calls ++ ((rawScheduleAdd roughRadius one).calls ++ ((rawScheduleMul c1024 roughRadius).calls ++ ((rawScheduleMul b0 roughPlusOne).calls ++ ((rawScheduleDiv b1 eps).calls ++ ((rawSchedulePrecision prepareArgument).calls ++ ((rawScheduleMul omega low).calls ++ ((rawScheduleAdd omega a).calls ++ ((rawScheduleDiv omegaPlusA tightLower).calls ++ ((rawScheduleAdd one tightRatio).calls ++ ((rawScheduleMul tightRadius tightRadius).calls ++ ((rawScheduleMul c4 tightSquare).calls ++ ((rawSchedulePrecision windowArgument).calls ++ ((rawScheduleInv zeta).calls ++ ((rawSchedulePrecision retryArgument).calls ++ ((rawScheduleCall .mul 8 (retryBits : ℤ)).calls ++ ([]))))))))))))))))))))))))))))))))))))))))))))))))))))).length = _
    simp only [List.length_append, List.length_nil, add_calls, sub_calls, mul_calls,
      inv_calls, div_calls, abs_calls, cnt_frequencyBits, cnt_bracket, cnt_phaseScale, cnt_phaseRemainder, cnt_prepareBits, cnt_windowBits, cnt_retryBits,
      rawScheduleCall, List.length_cons]
    clear * -
    omega
  have hp : phasePrecisionInt.toNat = 2*phaseScale+2+phaseRemainder := by
    change ((phaseScale : ℤ)+phaseScale+2+phaseRemainder).toNat = _
    exact phase_nat _ _
  have hr : retryFuelInt.toNat = 8*retryBits := by
    change ((8 : ℤ)*retryBits).toNat = _
    exact retry_nat _
  constructor
  · rw [hlen]
    change 146+11*frequencyBits+2*phaseScale+2*phaseRemainder+2*prepareBits+2*windowBits+2*retryBits ≤
      65536*(1+frequencyBits+phaseScale+phasePrecisionInt.toNat+prepareBits+windowBits+retryFuelInt.toNat)
    rw [hp, hr]
    clear * -
    omega
  · constructor
    · intro c hc
      change c ∈ ((rawScheduleAbs a).calls ++ ((rawScheduleAbs omega).calls ++ ((rawScheduleAbs t).calls ++ ((rawScheduleAdd omegaAbs aAbs).calls ++ ((rawScheduleMul omega omega).calls ++ ((rawScheduleMul a a).calls ++ ((rawScheduleSub omegaSquare aSquare).calls ++ ((rawScheduleDiv gap omega).calls ++ ((rawScheduleDiv sumAbs lower).calls ++ ((rawScheduleAdd one roughRatio).calls ++ ((rawScheduleDiv tAbs lower).calls ++ ((rawScheduleMul lower lower).calls ++ ((rawScheduleInv lowerSquare).calls ++ ((rawScheduleAdd timeRatio inverseLowerSquare).calls ++ ((rawScheduleMul sumAbs sensitivityInner).calls ++ ((rawScheduleAdd tAbs sensitivityProduct).calls ++ ((rawScheduleDiv a omega).calls ++ ((rawScheduleMul aOverOmega aOverOmega).calls ++ ((rawScheduleSub one ratioSquare).calls ++ ((rawScheduleMul c16 omega).calls ++ ((rawScheduleMul f0 roughRadius).calls ++ ((rawScheduleMul f1 sensitivity).calls ++ ((rawScheduleDiv f2 eps).calls ++ ((rawSchedulePrecision frequencyPrecisionArgument).calls ++ ((rawScheduleBracket ratio frequencyBits).calls ++ ((rawScheduleMul omega high).calls ++ ((rawScheduleMul frequency t).calls ++ ((rawScheduleAbs phaseArgument).calls ++ ((rawScheduleMul c2 phaseAbs).calls ++ ((rawSchedulePrecision phaseScaleArgument).calls ++ ((rawScheduleMul roughRadius roughRadius).calls ++ ((rawScheduleMul c16 roughSquare).calls ++ ((rawScheduleDiv h0 eps).calls ++ ((rawSchedulePrecision phaseRemainderArgument).calls ++ ((rawScheduleCall .add (phaseScale : ℤ) (phaseScale : ℤ)).calls ++ ((rawScheduleCall .add twicePhaseScale 2).calls ++ ((rawScheduleCall .add phaseBase (phaseRemainder : ℤ)).calls ++ ((rawScheduleAdd roughRadius one).calls ++ ((rawScheduleMul c1024 roughRadius).calls ++ ((rawScheduleMul b0 roughPlusOne).calls ++ ((rawScheduleDiv b1 eps).calls ++ ((rawSchedulePrecision prepareArgument).calls ++ ((rawScheduleMul omega low).calls ++ ((rawScheduleAdd omega a).calls ++ ((rawScheduleDiv omegaPlusA tightLower).calls ++ ((rawScheduleAdd one tightRatio).calls ++ ((rawScheduleMul tightRadius tightRadius).calls ++ ((rawScheduleMul c4 tightSquare).calls ++ ((rawSchedulePrecision windowArgument).calls ++ ((rawScheduleInv zeta).calls ++ ((rawSchedulePrecision retryArgument).calls ++ ((rawScheduleCall .mul 8 (retryBits : ℤ)).calls ++ ([]))))))))))))))))))))))))))))))))))))))))))))))))))))) at hc
      change c.width ≤ 65536*(A.bits+Ω.bits+T.bits+E.bits+Z.bits+frequencyBits+1)
      simp only [List.mem_append, List.not_mem_nil, or_false] at hc
      rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31 | h32 | h33 | h34 | h35 | h36 | h37 | h38 | h39 | h40 | h41 | h42 | h43 | h44 | h45 | h46 | h47 | h48 | h49 | h50 | h51
      · have h := w_aAbs.2 c h0
        clear * - h B_eq
        omega
      · have h := w_omegaAbs.2 c h1
        clear * - h B_eq
        omega
      · have h := w_tAbs.2 c h2
        clear * - h B_eq
        omega
      · have h := w_sumAbs.2 c h3
        clear * - h B_eq
        omega
      · have h := w_omegaSquare.2 c h4
        clear * - h B_eq
        omega
      · have h := w_aSquare.2 c h5
        clear * - h B_eq
        omega
      · have h := w_gap.2 c h6
        clear * - h B_eq
        omega
      · have h := w_lower.2 c h7
        clear * - h B_eq
        omega
      · have h := w_roughRatio.2 c h8
        clear * - h B_eq
        omega
      · have h := w_roughRadius.2 c h9
        clear * - h B_eq
        omega
      · have h := w_timeRatio.2 c h10
        clear * - h B_eq
        omega
      · have h := w_lowerSquare.2 c h11
        clear * - h B_eq
        omega
      · have h := w_inverseLowerSquare.2 c h12
        clear * - h B_eq
        omega
      · have h := w_sensitivityInner.2 c h13
        clear * - h B_eq
        omega
      · have h := w_sensitivityProduct.2 c h14
        clear * - h B_eq
        omega
      · have h := w_sensitivity.2 c h15
        clear * - h B_eq
        omega
      · have h := w_aOverOmega.2 c h16
        clear * - h B_eq
        omega
      · have h := w_ratioSquare.2 c h17
        clear * - h B_eq
        omega
      · have h := w_ratio.2 c h18
        clear * - h B_eq
        omega
      · have h := w_f0.2 c h19
        clear * - h B_eq
        omega
      · have h := w_f1.2 c h20
        clear * - h B_eq
        omega
      · have h := w_f2.2 c h21
        clear * - h B_eq
        omega
      · have h := w_frequencyPrecisionArgument.2 c h22
        clear * - h B_eq
        omega
      · have h := w_frequencyBits.2 c h23
        clear * - h B_eq
        omega
      · have h := w_bracket c h24
        clear * - h B_eq
        omega
      · have h := w_frequency.2 c h25
        clear * - h B_eq
        omega
      · have h := w_phaseArgument.2 c h26
        clear * - h B_eq
        omega
      · have h := w_phaseAbs.2 c h27
        clear * - h B_eq
        omega
      · have h := w_phaseScaleArgument.2 c h28
        clear * - h B_eq
        omega
      · have h := w_phaseScale.2 c h29
        clear * - h B_eq
        omega
      · have h := w_roughSquare.2 c h30
        clear * - h B_eq
        omega
      · have h := w_h0.2 c h31
        clear * - h B_eq
        omega
      · have h := w_phaseRemainderArgument.2 c h32
        clear * - h B_eq
        omega
      · have h := w_phaseRemainder.2 c h33
        clear * - h B_eq
        omega
      · have h := w_twicePhaseScale.2 c h34
        clear * - h B_eq
        omega
      · have h := w_phaseBase.2 c h35
        clear * - h B_eq
        omega
      · have h := w_phasePrecisionInt.2 c h36
        clear * - h B_eq
        omega
      · have h := w_roughPlusOne.2 c h37
        clear * - h B_eq
        omega
      · have h := w_b0.2 c h38
        clear * - h B_eq
        omega
      · have h := w_b1.2 c h39
        clear * - h B_eq
        omega
      · have h := w_prepareArgument.2 c h40
        clear * - h B_eq
        omega
      · have h := w_prepareBits.2 c h41
        clear * - h B_eq
        omega
      · have h := w_tightLower.2 c h42
        clear * - h B_eq
        omega
      · have h := w_omegaPlusA.2 c h43
        clear * - h B_eq
        omega
      · have h := w_tightRatio.2 c h44
        clear * - h B_eq
        omega
      · have h := w_tightRadius.2 c h45
        clear * - h B_eq
        omega
      · have h := w_tightSquare.2 c h46
        clear * - h B_eq
        omega
      · have h := w_windowArgument.2 c h47
        clear * - h B_eq
        omega
      · have h := w_windowBits.2 c h48
        clear * - h B_eq
        omega
      · have h := w_retryArgument.2 c h49
        clear * - h B_eq
        omega
      · have h := w_retryBits.2 c h50
        clear * - h B_eq
        omega
      · have h := w_retryFuelInt.2 c h51
        clear * - h B_eq
        omega
    · intro x hx
      change x ∈ [ratio.num, ratio.den, lower.num, lower.den, roughRadius.num, roughRadius.den, sensitivity.num, sensitivity.den, frequency.num, frequency.den, phaseArgument.num, phaseArgument.den, tightLower.num, tightLower.den, tightRadius.num, tightRadius.den, (frequencyBits : ℤ), (phaseScale : ℤ), (phasePrecisionInt.toNat : ℤ), (prepareBits : ℤ), (windowBits : ℤ), (retryFuelInt.toNat : ℤ)] at hx
      change x.natAbs.size ≤ 65536*(A.bits+Ω.bits+T.bits+E.bits+Z.bits+frequencyBits+1)
      have bx_ratio_num : ratio.num.natAbs.size ≤ 22*B :=
        (le_max_left _ _).trans b_ratio
      have bx_ratio_den : ratio.den.natAbs.size ≤ 22*B :=
        (le_max_right _ _).trans b_ratio
      have bx_lower_num : lower.num.natAbs.size ≤ 17*B :=
        (le_max_left _ _).trans b_lower
      have bx_lower_den : lower.den.natAbs.size ≤ 17*B :=
        (le_max_right _ _).trans b_lower
      have bx_roughRadius_num : roughRadius.num.natAbs.size ≤ 62*B :=
        (le_max_left _ _).trans b_roughRadius
      have bx_roughRadius_den : roughRadius.den.natAbs.size ≤ 62*B :=
        (le_max_right _ _).trans b_roughRadius
      have bx_sensitivity_num : sensitivity.num.natAbs.size ≤ 260*B :=
        (le_max_left _ _).trans b_sensitivity
      have bx_sensitivity_den : sensitivity.den.natAbs.size ≤ 260*B :=
        (le_max_right _ _).trans b_sensitivity
      have bx_frequency_num : frequency.num.natAbs.size ≤ 1343*B :=
        (le_max_left _ _).trans b_frequency
      have bx_frequency_den : frequency.den.natAbs.size ≤ 1343*B :=
        (le_max_right _ _).trans b_frequency
      have bx_phaseArgument_num : phaseArgument.num.natAbs.size ≤ 1345*B :=
        (le_max_left _ _).trans b_phaseArgument
      have bx_phaseArgument_den : phaseArgument.den.natAbs.size ≤ 1345*B :=
        (le_max_right _ _).trans b_phaseArgument
      have bx_tightLower_num : tightLower.num.natAbs.size ≤ 1343*B :=
        (le_max_left _ _).trans b_tightLower
      have bx_tightLower_den : tightLower.den.natAbs.size ≤ 1343*B :=
        (le_max_right _ _).trans b_tightLower
      have bx_tightRadius_num : tightRadius.num.natAbs.size ≤ 2706*B :=
        (le_max_left _ _).trans b_tightRadius
      have bx_tightRadius_den : tightRadius.den.natAbs.size ≤ 2706*B :=
        (le_max_right _ _).trans b_tightRadius
      have bp := (toNat_width phasePrecisionInt).trans b_phasePrecisionInt
      have br := (toNat_width retryFuelInt).trans b_retryFuelInt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals clear * - B_eq bx_ratio_num bx_ratio_den bx_lower_num bx_lower_den bx_roughRadius_num bx_roughRadius_den bx_sensitivity_num bx_sensitivity_den bx_frequency_num bx_frequency_den bx_phaseArgument_num bx_phaseArgument_den bx_tightLower_num bx_tightLower_den bx_tightRadius_num bx_tightRadius_den bs_frequencyBits bs_phaseScale bs_prepareBits bs_windowBits bp br
      all_goals simp only [Int.natAbs_natCast] at *
      all_goals omega


theorem raw_generated_schedule_correct_and_work :
  ∃ C : ℕ, 0 < C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0 < A.value → A.value < Ω.value → 0 < E.value → E.value ≤ 1 →
    0 < Z.value → Z.value < 1 →
    let a := A.value
    let ω := Ω.value
    let t := T.value
    let ε := E.value
    let ζ := Z.value
    let run := computedRawSchedule A Ω T E Z
    let r := run.value
    let L := A.bits + Ω.bits + T.bits + E.bits + Z.bits
    (∀ x ∈ r.fractions, x.Valid) ∧
    r.ratio.value = rationalFrequencyRatio a ω ∧
    r.lower.value = rationalFrequencyLower a ω ∧
    r.roughRadius.value = rationalFamilyRadius a ω ∧
    r.sensitivity.value = rationalFrequencySensitivity a ω t ∧
    r.frequencyBits = rationalCoefficientFrequencyBits a ω t ε ∧
    r.frequency.value = rationalCoefficientFrequency a ω t ε ∧
    r.phaseArgument.value = rationalCoefficientFrequency a ω t ε * t ∧
    r.phaseScale = rationalCoefficientPhaseScale a ω t ε ∧
    r.phasePrecision = rationalCoefficientPhasePrecision a ω t ε ∧
    r.prepareBits = rationalGeneratedPrepareBits a ω ε ∧
    r.tightLower.value = rationalTightFrequencyLower a ω t ε ∧
    r.tightRadius.value = rationalTightFamilyRadius a ω t ε ∧
    r.windowBits = rationalAmplificationBits (rationalTightFamilyRadius a ω t ε) ∧
    r.retryFuel = rationalRetryFuel ζ ∧
    run.calls.length ≤ C * (1 + r.frequencyBits + r.phaseScale + r.phasePrecision +
      r.prepareBits + r.windowBits + r.retryFuel) ∧
    (∀ call ∈ run.calls, call.width ≤ C * (L + r.frequencyBits + 1)) ∧
    (∀ x ∈ r.integers, x.natAbs.size ≤ C * (L + r.frequencyBits + 1)) := by
  refine ⟨65536, by decide, ?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1
  dsimp only
  rcases raw_generated_schedule_semantics A Ω T E Z with
    ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    schedule_work A Ω T E Z⟩

/-! Public representation bridges for the actual bit-stack front end. These
reuse the fraction and precision proofs above; they assign no machine cost. -/

theorem raw_schedule_precision_value (x : RawScheduleFraction) (hx : x.Valid) :
    (rawSchedulePrecision x).value = rationalPrecisionBits x.value :=
  precision_value x hx

theorem raw_schedule_input_valid (x : BinaryRationalInput) :
    (binaryInputFraction x).Valid := input_valid x

theorem raw_schedule_integer_valid (n : ℤ) : (rawScheduleInteger n).Valid := integer_valid n

theorem raw_schedule_add_valid (x y : RawScheduleFraction) (hx : x.Valid) (hy : y.Valid) :
    (rawScheduleAdd x y).value.Valid := add_valid x y hx hy

theorem raw_schedule_sub_valid (x y : RawScheduleFraction) (hx : x.Valid) (hy : y.Valid) :
    (rawScheduleSub x y).value.Valid := sub_valid x y hx hy

theorem raw_schedule_mul_valid (x y : RawScheduleFraction) (hx : x.Valid) (hy : y.Valid) :
    (rawScheduleMul x y).value.Valid := mul_valid x y hx hy

theorem raw_schedule_inv_valid (x : RawScheduleFraction) (hx : x.Valid) :
    (rawScheduleInv x).value.Valid := inv_valid x hx

theorem raw_schedule_div_valid (x y : RawScheduleFraction) (hx : x.Valid) (hy : y.Valid) :
    (rawScheduleDiv x y).value.Valid := div_valid x y hx hy

theorem raw_schedule_abs_valid (x : RawScheduleFraction) (hx : x.Valid) :
    (rawScheduleAbs x).value.Valid := abs_valid x hx

theorem raw_schedule_bracket_high_valid (x : RawScheduleFraction) (hx : x.Valid) (k : ℕ) :
    (⟨(rawScheduleBracket x k).value.high, (rawScheduleBracket x k).value.scale⟩ :
      RawScheduleFraction).Valid := bracket_high_valid x hx k

theorem raw_schedule_bracket_low_valid (x : RawScheduleFraction) (hx : x.Valid) (k : ℕ) :
    (⟨(rawScheduleBracket x k).value.low, (rawScheduleBracket x k).value.scale⟩ :
      RawScheduleFraction).Valid := bracket_low_valid x hx k

theorem raw_schedule_precision_work (x : RawScheduleFraction) (hx : x.Valid) :
    (rawSchedulePrecision x).value ≤ 4*x.width+4 ∧
    ∀ c ∈ (rawSchedulePrecision x).calls, c.width ≤ 4*x.width+4 :=
  precision_work x hx

theorem raw_schedule_bracket_work (x : RawScheduleFraction) (hx : x.Valid) (k : ℕ) :
    (⟨(rawScheduleBracket x k).value.high, (rawScheduleBracket x k).value.scale⟩ :
      RawScheduleFraction).width ≤ k+1 ∧
    (⟨(rawScheduleBracket x k).value.low, (rawScheduleBracket x k).value.scale⟩ :
      RawScheduleFraction).width ≤ k+1 ∧
    (rawScheduleBracket x k).calls.length = 9*k ∧
    (∀ c ∈ (rawScheduleBracket x k).calls, c.width ≤ 2*x.width+2*k+7) :=
  bracket_work x hx k

theorem raw_schedule_add_work (x y : RawScheduleFraction) :
    (rawScheduleAdd x y).value.width ≤ 2*(x.width+y.width+1) ∧
    ∀ c ∈ (rawScheduleAdd x y).calls, c.width ≤ 2*(x.width+y.width+1) :=
  add_work x y

theorem raw_schedule_sub_work (x y : RawScheduleFraction) :
    (rawScheduleSub x y).value.width ≤ 2*(x.width+y.width+1) ∧
    ∀ c ∈ (rawScheduleSub x y).calls, c.width ≤ 2*(x.width+y.width+1) :=
  sub_work x y

theorem raw_schedule_mul_work (x y : RawScheduleFraction) :
    (rawScheduleMul x y).value.width ≤ x.width+y.width+1 ∧
    ∀ c ∈ (rawScheduleMul x y).calls, c.width ≤ x.width+y.width+1 :=
  mul_work x y

theorem raw_schedule_inv_work (x : RawScheduleFraction) :
    (rawScheduleInv x).value.width ≤ x.width+1 ∧
    ∀ c ∈ (rawScheduleInv x).calls, c.width ≤ x.width+1 :=
  inv_work x

theorem raw_schedule_div_work (x y : RawScheduleFraction) :
    (rawScheduleDiv x y).value.width ≤ x.width+y.width+2 ∧
    ∀ c ∈ (rawScheduleDiv x y).calls, c.width ≤ x.width+y.width+2 :=
  div_work x y

theorem raw_schedule_abs_work (x : RawScheduleFraction) :
    (rawScheduleAbs x).value.width ≤ x.width+1 ∧
    ∀ c ∈ (rawScheduleAbs x).calls, c.width ≤ x.width+1 :=
  abs_work x

end QuantumAlgorithmResearch.LCHSCommutatorScaling
