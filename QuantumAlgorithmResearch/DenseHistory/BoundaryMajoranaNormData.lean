import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaTailData
set_option backward.isDefEq.respectTransparency false
/-!
An actual finite rational upper bound for the Euclidean norm of an array.
The integer input is floor(mass * (2^b)^2), computed by Nat.div from the
reduced numerator/denominator of the ORIGINAL exact sum of squares. Nat.sqrt
then produces its integer floor root. Positive mass returns (root+1)/2^b;
zero mass returns exactly zero, matching the separate zero-observable branch.

No real square root enters any constructor. Real.sqrt occurs only in proofs.
At an exact square the positive branch still adds one, so it is an upper
approximation with an inclusive one-dyadic-step error, not an exact ceiling.
Precision b is supplied as finite data; this file does not choose a global
error schedule or prove a machine-time/bit-cost or elimination theorem.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaNormData

open scoped BigOperators

def mass (v : Array ℚ) : ℚ := BoundaryMajoranaTailData.tailMass v 0

theorem mass_eq_sum (v : Array ℚ) :
    mass v = ∑ i : Fin v.size, (BoundaryMajoranaTailData.coefficient v i.val)^2 := by
  simp only [mass, BoundaryMajoranaTailData.tailMass, Nat.zero_le, if_true]

theorem mass_nonneg (v : Array ℚ) : 0 ≤ mass v :=
  BoundaryMajoranaTailData.tailMass_nonneg v 0

def massNumerator (v : Array ℚ) : ℕ := (mass v).num.toNat
def massDenominator (v : Array ℚ) : ℕ := (mass v).den

theorem massDenominator_pos (v : Array ℚ) : 0 < massDenominator v := (mass v).den_pos

theorem mass_ratio (v : Array ℚ) :
    (massNumerator v : ℚ) / (massDenominator v : ℚ) = mass v := by
  have hn : 0 ≤ (mass v).num := Rat.num_nonneg.mpr (mass_nonneg v)
  have hi : ((mass v).num.toNat : ℤ) = (mass v).num := Int.toNat_of_nonneg hn
  have hq : ((mass v).num.toNat : ℚ) = ((mass v).num : ℚ) := by exact_mod_cast hi
  change ((mass v).num.toNat : ℚ) / (mass v).den = mass v
  rw [hq]
  exact (mass v).num_div_den

theorem mass_ratio_real (v : Array ℚ) :
    (massNumerator v : ℝ) / (massDenominator v : ℝ) = (mass v : ℝ) := by
  have he := congrArg (fun q : ℚ => (q : ℝ)) (mass_ratio v)
  push_cast at he
  exact he

/-- The actual finite integer division, not a real floor oracle. -/
def rootInput (v : Array ℚ) (b : ℕ) : ℕ :=
  massNumerator v * (2^b)^2 / massDenominator v

def root (v : Array ℚ) (b : ℕ) : ℕ := Nat.sqrt (rootInput v b)

theorem root_eq_massRoot (v : Array ℚ) (b : ℕ) :
    root v b = TaylorTreeRotation.massRoot (massNumerator v) (massDenominator v) b := rfl

/-- The same zero-mass branch as the finite measurement producer. -/
def normUpper (v : Array ℚ) (b : ℕ) : ℚ :=
  if mass v = 0 then 0 else ((root v b + 1 : ℕ) : ℚ) / (2 : ℚ)^b

theorem normUpper_zero (v : Array ℚ) (b : ℕ) (hm : mass v = 0) : normUpper v b = 0 :=
  if_pos hm

theorem normUpper_positive_formula (v : Array ℚ) (b : ℕ) (hm : 0 < mass v) :
    normUpper v b = ((root v b + 1 : ℕ) : ℚ) / (2 : ℚ)^b :=
  if_neg (ne_of_gt hm)

theorem normUpper_nonneg (v : Array ℚ) (b : ℕ) : 0 ≤ normUpper v b := by
  unfold normUpper
  split_ifs
  · exact le_rfl
  · positivity

/-- Both brackets are derived from the actual quotient/root, for arbitrary mass. -/
theorem root_bracket (v : Array ℚ) (b : ℕ) :
    (root v b : ℝ) / (2 : ℝ)^b ≤ Real.sqrt (mass v : ℝ) ∧
      Real.sqrt (mass v : ℝ) < ((root v b : ℝ) + 1) / (2 : ℝ)^b := by
  have hd : (0 : ℝ) < (massDenominator v : ℝ) := by
    exact_mod_cast massDenominator_pos v
  have hs : (0 : ℝ) < (2 : ℝ)^b := by positivity
  have hm : (0 : ℝ) ≤ (mass v : ℝ) := by exact_mod_cast mass_nonneg v
  have hlo : ((root v b : ℝ) / (2 : ℝ)^b)^2 ≤ (mass v : ℝ) := by
    rw [← mass_ratio_real v, div_pow]
    apply (div_le_div_iff₀ (sq_pos_of_pos hs) hd).mpr
    exact_mod_cast TaylorTreeRotation.massRoot_lower (massNumerator v) (massDenominator v) b
  have hhi : (mass v : ℝ) < (((root v b : ℝ) + 1) / (2 : ℝ)^b)^2 := by
    rw [← mass_ratio_real v, div_pow]
    apply (div_lt_div_iff₀ hd (sq_pos_of_pos hs)).mpr
    exact_mod_cast TaylorTreeRotation.massRoot_upper
      (massNumerator v) (massDenominator v) b (massDenominator_pos v)
  exact ⟨Real.le_sqrt_of_sq_le hlo, (Real.sqrt_lt hm (by positivity)).mpr hhi⟩

private theorem normUpper_cast (v : Array ℚ) (b : ℕ) (hm : mass v ≠ 0) :
    (normUpper v b : ℝ) = ((root v b : ℝ) + 1) / (2 : ℝ)^b := by
  simp [normUpper, hm]

theorem norm_le_normUpper (v : Array ℚ) (b : ℕ) :
    Real.sqrt (mass v : ℝ) ≤ (normUpper v b : ℝ) := by
  by_cases hm : mass v = 0
  · simp only [normUpper_zero v b hm, hm, Rat.cast_zero, Real.sqrt_zero, le_rfl]
  · rw [normUpper_cast v b hm]
    exact (root_bracket v b).2.le

theorem norm_lt_normUpper (v : Array ℚ) (b : ℕ) (hm : 0 < mass v) :
    Real.sqrt (mass v : ℝ) < (normUpper v b : ℝ) := by
  rw [normUpper_cast v b (ne_of_gt hm)]
  exact (root_bracket v b).2

theorem normUpper_error (v : Array ℚ) (b : ℕ) :
    (normUpper v b : ℝ) - Real.sqrt (mass v : ℝ) ≤ 1 / (2 : ℝ)^b := by
  by_cases hm : mass v = 0
  · rw [normUpper_zero v b hm, hm]
    simp only [Rat.cast_zero, Real.sqrt_zero, sub_self]
    positivity
  · rw [normUpper_cast v b hm]
    have hlo := (root_bracket v b).1
    have he : ((root v b : ℝ) + 1) / (2 : ℝ)^b =
        (root v b : ℝ) / (2 : ℝ)^b + 1 / (2 : ℝ)^b := by ring
    rw [he]
    linarith

/-- Materialized data from the actual array and supplied finite precision. -/
structure Data where
  precision : ℕ
  exactMass : ℚ
  floorInput : ℕ
  integerRoot : ℕ
  upper : ℚ

def produce (v : Array ℚ) (b : ℕ) : Data where
  precision := b
  exactMass := mass v
  floorInput := rootInput v b
  integerRoot := root v b
  upper := normUpper v b

theorem produce_integerRoot (v : Array ℚ) (b : ℕ) :
    (produce v b).integerRoot = Nat.sqrt (produce v b).floorInput := rfl

theorem produce_spec (v : Array ℚ) (b : ℕ) :
    0 ≤ (produce v b).upper ∧
      Real.sqrt ((produce v b).exactMass : ℝ) ≤ ((produce v b).upper : ℝ) ∧
      ((produce v b).upper : ℝ) - Real.sqrt ((produce v b).exactMass : ℝ) ≤
        1 / (2 : ℝ)^b :=
  ⟨normUpper_nonneg v b, norm_le_normUpper v b, normUpper_error v b⟩

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaNormData
