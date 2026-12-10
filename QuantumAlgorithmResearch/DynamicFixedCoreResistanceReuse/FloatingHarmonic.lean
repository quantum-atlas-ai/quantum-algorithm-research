module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.StarElimination
import Mathlib.Tactic.FieldSimp

/-!

# A normalized dyadic word for harmonic conductance updates
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

@[expose] public section

/-- A positive mantissa occupies a fixed word. The exponent is signed
and kept separately from the mantissa. -/
structure ConductanceFloat (p : ℕ) where
  mantissa : BitVec (p + 1)
  exponent : ℤ
  normalized : 2 ^ p ≤ mantissa.toNat

namespace ConductanceFloat

variable {p : ℕ}

noncomputable def value (x : ConductanceFloat p) : ℝ :=
  (x.mantissa.toNat : ℝ) * (2 : ℝ) ^ x.exponent

/-- At a sufficiently large exponent gap the exact doubled quotient
is one unit below twice the lower mantissa. In this branch the program
does not form the large power of two. -/
def harmonicNumerator (p a b shift : ℕ) : ℕ :=
  if p + 4 ≤ shift then 2 * a - 1
  else
    let c := b * 2 ^ shift
    (2 * a * c) / (a + c)

/-- Saturation is an exact shortcut for the mantissa quotient. -/
theorem harmonicNumerator_exact (a b shift : ℕ)
    (ha : 2 ^ p ≤ a) (ha' : a < 2 ^ (p + 1)) (hb : 2 ^ p ≤ b) :
    harmonicNumerator p a b shift = (2 * a * (b * 2 ^ shift)) / (a + b * 2 ^ shift) := by
  by_cases h : p + 4 ≤ shift
  · let c := b * 2 ^ shift
    let u := (2 : ℕ) ^ p
    have hu : 0 < u := by dsimp [u]; positivity
    have hA : 0 < a := hu.trans_le ha
    have hC : 16 * (u * u) ≤ c := calc
      _ = u * 2 ^ (p + 4) := by dsimp [u]; rw [pow_add]; ring
      _ ≤ b * 2 ^ shift := Nat.mul_le_mul hb (Nat.pow_le_pow_right (by decide) h)
    have hAsmall : a ≤ 2 * u := by
      dsimp [u]; have ht := Nat.le_of_lt ha'; rw [pow_succ, mul_comm] at ht; exact ht
    have hSquare : 2 * (a * a) ≤ 8 * (u * u) := by
      exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hAsmall hAsmall)).trans_eq (by ring)
    have hSize : 2 * (a * a) ≤ a + c := by omega
    have hDen : 0 < a + c := by omega
    have hLow : (2 * a - 1) * (a + c) ≤ 2 * a * c := by
      have hx := Nat.sub_add_cancel (by omega : 1 ≤ 2 * a)
      have hMul := congrArg (fun j => j * (a + c)) hx
      rw [Nat.add_mul, Nat.one_mul, show 2 * a * (a + c) = 2 * (a * a) + 2 * (a * c) by ring] at hMul
      rw [Nat.mul_assoc]
      omega
    have hHigh : 2 * a * c < 2 * a * (a + c) := by
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    rw [harmonicNumerator, ite_eq_left h]
    change 2 * a - 1 = (2 * a * c) / (a + c)
    exact le_antisymm ((Nat.le_div_iff_mul_le hDen).mpr hLow)
      (Nat.le_sub_one_of_lt ((Nat.div_lt_iff_lt_mul hDen).mpr hHigh))
  · simp only [harmonicNumerator, ite_eq_right h]

/-- The doubled quotient lies between one leading-bit unit and twice
the lower input mantissa. -/
theorem harmonicNumerator_range (a b shift : ℕ)
    (ha : 2 ^ p ≤ a) (ha' : a < 2 ^ (p + 1)) (hb : 2 ^ p ≤ b) :
    2 ^ p ≤ harmonicNumerator p a b shift ∧ harmonicNumerator p a b shift < 2 * a := by
  let c := b * 2 ^ shift
  have hC : 2 ^ p ≤ c := hb.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hA : 0 < a := (by positivity : 0 < (2 : ℕ) ^ p).trans_le ha
  have hDen : 0 < a + c := by omega
  rw [harmonicNumerator_exact a b shift ha ha' hb]
  change 2 ^ p ≤ (2 * a * c) / (a + c) ∧ (2 * a * c) / (a + c) < 2 * a
  constructor
  · apply (Nat.le_div_iff_mul_le hDen).mpr
    rw [Nat.mul_add]
    have hl := Nat.mul_le_mul_right a hC
    have hr := Nat.mul_le_mul_right c ha
    rw [Nat.mul_comm c a] at hl
    rw [Nat.mul_assoc]
    omega
  · apply (Nat.div_lt_iff_lt_mul hDen).mpr
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

/-- Update with the lesser exponent first. The normalization shifts
back to its exponent when the doubled quotient has one excess bit. -/
def harmonicOrdered (x y : ConductanceFloat p) : ConductanceFloat p :=
  let a := x.mantissa.toNat
  let b := y.mantissa.toNat
  let shift := (y.exponent - x.exponent).toNat
  let d := harmonicNumerator p a b shift
  have h := harmonicNumerator_range a b shift x.normalized x.mantissa.isLt y.normalized
  if hLarge : 2 ^ (p + 1) ≤ d then
    have hSmall : d / 2 < 2 ^ (p + 1) := by omega
    ⟨BitVec.ofNatLT (d / 2) hSmall, x.exponent, by
      rw [BitVec.toNat_ofNatLT]
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      simpa only [pow_succ] using hLarge⟩
  else
    ⟨BitVec.ofNatLT d (lt_of_not_ge hLarge), x.exponent - 1, by
      rw [BitVec.toNat_ofNatLT]
      exact h.1⟩

/-- Compare signed exponents before any bounded mantissa arithmetic. -/
def harmonic (x y : ConductanceFloat p) : ConductanceFloat p :=
  if x.exponent ≤ y.exponent then harmonicOrdered x y else harmonicOrdered y x

/-- One operation decreases the lower input exponent by at most one. -/
theorem harmonic_exponent (x y : ConductanceFloat p) :
    min x.exponent y.exponent - 1 ≤ (harmonic x y).exponent ∧
      (harmonic x y).exponent ≤ min x.exponent y.exponent := by
  by_cases h : x.exponent ≤ y.exponent
  · simp only [harmonic, h, ↓reduceIte, min_eq_left h, harmonicOrdered]
    split <;> dsimp only <;> omega
  · have h' : y.exponent ≤ x.exponent := by omega
    simp only [harmonic, h, ↓reduceIte, min_eq_right h', harmonicOrdered]
    split <;> dsimp only <;> omega

/-- The quotient on the lower exponent's grid stays between its integer
floor and that floor plus one. -/
private theorem quotient_interval (a b : ℕ) (hb : 0 < b) :
    (((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ)) ∧
      (a : ℝ) / (b : ℝ) < ((a / b : ℕ) : ℝ) + 1 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h := Nat.mod_add_div a b
  have hRem := Nat.mod_lt a hb
  have hLow : (a / b) * b ≤ a := by rw [Nat.mul_comm]; omega
  have hHigh : a < (a / b + 1) * b := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / b)]
    omega
  exact ⟨(le_div_iff₀ hb').mpr (by exact_mod_cast hLow),
    (div_lt_iff₀ hb').mpr (by exact_mod_cast hHigh)⟩

/-- The normalized word rounds downward with an error below one unit
of the lower input exponent's grid. -/
theorem harmonicOrdered_error (x y : ConductanceFloat p) (hOrder : x.exponent ≤ y.exponent) :
    (harmonicOrdered x y).value ≤ harmonicConductance x.value y.value ∧
      harmonicConductance x.value y.value <
        (harmonicOrdered x y).value + (2 : ℝ) ^ x.exponent := by
  let a := x.mantissa.toNat
  let b := y.mantissa.toNat
  let d := (y.exponent - x.exponent).toNat
  let c := b * 2 ^ d
  let q := harmonicNumerator p a b d
  let S : ℝ := (2 : ℝ) ^ x.exponent
  let H := harmonicConductance (a : ℝ) (c : ℝ)
  have hS : 0 < S := by dsimp [S]; positivity
  have hInt : (d : ℤ) = y.exponent - x.exponent := Int.toNat_of_nonneg (sub_nonneg.mpr hOrder)
  have hC : y.value = S * (c : ℝ) := by
    have he : y.exponent = x.exponent + (d : ℤ) := by rw [hInt]; omega
    unfold value S c b
    rw [he, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have hH : harmonicConductance x.value y.value = S * H := by
    rw [hC, show x.value = S * a by unfold value S a; ring]
    exact harmonicConductance_scale _ _ S hS
  have ha : 0 < a := (by positivity : 0 < (2 : ℕ) ^ p).trans_le x.normalized
  have hDen : 0 < a + c := by omega
  have hExact : q = (2 * a * c) / (a + c) :=
    harmonicNumerator_exact a b d x.normalized x.mantissa.isLt y.normalized
  have hx := quotient_interval (2 * a * c) (a + c) hDen
  rw [← hExact] at hx
  have hQ : (q : ℝ) ≤ 2 * H ∧ 2 * H < (q : ℝ) + 1 := by
    have hr : ((2 * a * c : ℕ) : ℝ) / ((a + c : ℕ) : ℝ) = 2 * H := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, H, harmonicConductance, mul_div_assoc]
      ring
    rwa [hr] at hx
  rw [hH]
  change _ ≤ S * H ∧ S * H < _ + S
  have hAdd (z : ℝ) : S * z + S = S * (z + 1) := by ring
  by_cases hLarge : 2 ^ (p + 1) ≤ q
  · have hOut : (harmonicOrdered x y).value = S * ((q / 2 : ℕ) : ℝ) := by
      simp only [harmonicOrdered, value, show 2 ^ (p + 1) ≤ harmonicNumerator p a b d from hLarge,
        ↓reduceDIte, BitVec.toNat_ofNatLT, S, a, b, d, q]
      ring
    have hFloor := quotient_interval q 2 (by decide)
    push_cast at hFloor
    rw [hOut, hAdd]
    have hMod : (q : ℝ) ≤ 2 * ((q / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show q ≤ 2 * (q / 2) + 1 by
        have hx := Nat.mod_add_div q 2
        have hy := Nat.mod_lt q (by decide : 0 < 2)
        omega)
    exact ⟨mul_le_mul_of_nonneg_left (by linarith only [hFloor.1, hQ.1]) hS.le,
      mul_lt_mul_of_pos_left (by linarith only [hMod, hQ.2]) hS⟩
  · have hOut : (harmonicOrdered x y).value = S * ((q : ℝ) / 2) := by
      simp only [harmonicOrdered, value, show ¬2 ^ (p + 1) ≤ harmonicNumerator p a b d from hLarge,
        ↓reduceDIte, BitVec.toNat_ofNatLT, a, b, d, q]
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      unfold S
      ring
    rw [hOut, hAdd]
    exact ⟨mul_le_mul_of_nonneg_left (by linarith only [hQ.1]) hS.le,
      mul_lt_mul_of_pos_left (by linarith only [hQ.2]) hS⟩

/-- The represented positive conductance has the normalized leading-bit lower bound. -/
theorem leadingBit_le (x : ConductanceFloat p) :
    (2 : ℝ) ^ p * (2 : ℝ) ^ x.exponent ≤ x.value := by
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast x.normalized) (by positivity)

/-- The relative loss of one normalized harmonic update. -/
noncomputable def retention (p : ℕ) : ℝ := 1 - 2 / (2 : ℝ) ^ p

private theorem harmonicOrdered_relative (x y : ConductanceFloat p) (hOrder : x.exponent ≤ y.exponent) :
    retention p * harmonicConductance x.value y.value ≤ (harmonicOrdered x y).value ∧
      (harmonicOrdered x y).value ≤ harmonicConductance x.value y.value := by
  let S := (2 : ℝ) ^ x.exponent
  let A := (2 : ℝ) ^ p * S
  have hS : 0 < S := by dsimp [S]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hy : A ≤ y.value := (mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hOrder) (by positivity)).trans y.leadingBit_le
  have hLower := harmonicConductance_mono hA.le hA.le x.leadingBit_le hy
  have hAA : harmonicConductance A A = A / 2 := by
    unfold harmonicConductance
    field_simp
    ring
  rw [hAA] at hLower
  have hScale : 0 ≤ 2 / (2 : ℝ) ^ p := by positivity
  have hLoss : S ≤ 2 / (2 : ℝ) ^ p * harmonicConductance x.value y.value := by
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hLower hScale)
    dsimp [A]
    field_simp
  have hh := harmonicOrdered_error x y hOrder
  refine ⟨?_, hh.1⟩
  unfold retention
  rw [sub_mul, one_mul]
  change harmonicConductance x.value y.value - _ ≤ _
  have hErr : harmonicConductance x.value y.value < (x.harmonicOrdered y).value + S := hh.2
  linarith only [hLoss, hErr]

/-- The word operation rounds downward and preserves a fixed fraction of
the exact harmonic conductance, regardless of the exponent gap. -/
theorem harmonic_relative (x y : ConductanceFloat p) :
    retention p * harmonicConductance x.value y.value ≤ (harmonic x y).value ∧
      (harmonic x y).value ≤ harmonicConductance x.value y.value := by
  by_cases h : x.exponent ≤ y.exponent
  · simpa only [harmonic, h, ↓reduceIte] using harmonicOrdered_relative x y h
  · rw [harmonic, ite_eq_right h, harmonicConductance_comm]
    exact harmonicOrdered_relative y x (le_of_not_ge h)

/-- At two fraction bits or more, the retained fraction is positive. -/
theorem retention_pos (hp : 2 ≤ p) : 0 < retention p := by
  unfold retention
  apply sub_pos.mpr
  have hp' : (4 : ℝ) ≤ (2 : ℝ) ^ p := by
    calc
      _ = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hp
  exact (div_lt_one (by positivity)).mpr ((by norm_num : (2 : ℝ) < 4).trans_le hp')

end ConductanceFloat
end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
