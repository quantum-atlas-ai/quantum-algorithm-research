module

public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeDecayCertificate
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

@[expose] public section

/-! A finite integer-root implementation of the scalar decay envelope.
Its result is rational, including the exact integral-exponent branch. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
namespace TrotterLongRangeResearch

def decayFloorNumerator (base a b w : ℕ) : ℕ :=
  Nat.nthRoot b ((2^w)^b/(base^a))

def decayUpperNumerator (base a b w : ℕ) : ℕ :=
  let z := decayFloorNumerator base a b w
  if z^b*base^a = (2^w)^b then z else z+1

def certifiedDecayUpper (base a b w : ℕ) : ℚ :=
  if b = 1 then 1/(base : ℚ)^a else
    (decayUpperNumerator base a b w : ℚ)/(2^w : ℕ)

theorem decayFloorNumerator_cert (base a b w : ℕ) (hbase : 0 < base) (hb : 0 < b) :
    (decayFloorNumerator base a b w)^b*base^a ≤ (2^w)^b ∧
      (2^w)^b < (decayFloorNumerator base a b w+1)^b*base^a := by
  have hp : 0 < base^a := Nat.pow_pos hbase
  constructor
  · exact (Nat.le_div_iff_mul_le hp).mp (Nat.pow_nthRoot_le (Or.inl (Nat.ne_of_gt hb)))
  · exact (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_pow_nthRoot_add_one (Nat.ne_of_gt hb) _)

theorem decayUpperNumerator_cert (base a b w : ℕ) (hbase : 0 < base) (hb : 0 < b) :
    (2^w)^b ≤ (decayUpperNumerator base a b w)^b*base^a := by
  unfold decayUpperNumerator
  try dsimp only
  split_ifs with h
  · exact h.ge
  · exact (decayFloorNumerator_cert base a b w hbase hb).2.le

/-- The implemented rational value bounds the true real power law. -/
theorem certifiedDecayUpper_sound (base a b w : ℕ) (hbase : 0 < base) (hb : 0 < b) :
    rationalDecay base a b ≤ (certifiedDecayUpper base a b w : ℝ) := by
  unfold certifiedDecayUpper
  split_ifs with h
  · subst b
    rw [rationalDecay_one base a hbase]
    push_cast
    exact le_refl _
  · have h := dyadic_decay_upper base a b w (decayUpperNumerator base a b w) hbase hb
      (decayUpperNumerator_cert base a b w hbase hb)
    push_cast at h ⊢
    exact h

theorem certifiedDecayUpper_nonneg (base a b w : ℕ) :
    0 ≤ certifiedDecayUpper base a b w := by
  unfold certifiedDecayUpper
  split_ifs <;> positivity

/-- The upper envelope has no more than one dyadic mesh of excess. -/
theorem certifiedDecayUpper_excess (base a b w : ℕ) (hbase : 0 < base) (hb : 0 < b) :
    (certifiedDecayUpper base a b w : ℝ)-rationalDecay base a b ≤ (2 : ℝ)^(-(w : ℝ)) := by
  unfold certifiedDecayUpper
  split_ifs with h
  · subst b
    rw [rationalDecay_one base a hbase]
    push_cast
    simp only [sub_self]
    positivity
  · let z := decayFloorNumerator base a b w
    obtain ⟨hlo,hhi⟩ := decayFloorNumerator_cert base a b w hbase hb
    have he := dyadic_decay_enclosure base a b w z hbase hb hlo hhi.le
    unfold decayUpperNumerator
    try dsimp only
    split_ifs with hz
    · have heq : rationalDecay base a b = (z : ℝ)/(2^w : ℕ) :=
        le_antisymm (dyadic_decay_upper base a b w z hbase hb hz.ge)
          (dyadic_decay_lower base a b w z hbase hb hz.le)
      push_cast
      change (z : ℝ)/(2 : ℝ)^w-rationalDecay base a b ≤ _
      push_cast at heq
      rw [heq]
      simp only [sub_self]
      positivity
    · push_cast
      change ((z : ℝ)+1)/(2 : ℝ)^w-rationalDecay base a b ≤ _
      have hloReal := he.1
      have hwidth := he.2.2
      push_cast at hloReal hwidth
      linarith

#print axioms decayFloorNumerator
#print axioms decayUpperNumerator
#print axioms certifiedDecayUpper
#print axioms decayFloorNumerator_cert
#print axioms decayUpperNumerator_cert
#print axioms certifiedDecayUpper_sound
#print axioms certifiedDecayUpper_nonneg
#print axioms certifiedDecayUpper_excess
end TrotterLongRangeResearch
