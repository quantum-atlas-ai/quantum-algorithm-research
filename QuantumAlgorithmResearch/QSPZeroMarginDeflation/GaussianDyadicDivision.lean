module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicDivisionModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicAccuracy

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Correctness and explicit radix-work certificates for shared long division.
All signed division is Euclidean (downward for a positive divisor). -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem natural_division_bit (D n : ℕ) (bit : Bool) (h : n = 0 → bit = true) :
    gaussianNaturalDivision D (Nat.bit bit n) =
      gaussianDivisionStep D bit (gaussianNaturalDivision D n) := by
  unfold gaussianNaturalDivision
  rw [Nat.binaryRec_eq bit n (.inr h)]

/-- G205: the same recursion constructs the quotient, remainder and bit count. -/
theorem gaussian_natural_division_correct (D n : ℕ) (hD : 0 < D) :
    let r := gaussianNaturalDivision D n
    r.remainder + D * r.quotient = n ∧ r.remainder < D ∧ r.rounds = n.size := by
  induction n using Nat.binaryRec' with
  | zero => simpa [gaussianNaturalDivision] using hD
  | bit bit n hb ih =>
    have hne : Nat.bit bit n ≠ 0 := Nat.bit_ne_zero_iff.mpr hb
    obtain ⟨hi, hr, hs⟩ := ih
    dsimp only at hi hr hs ⊢
    rw [natural_division_bit D n bit hb]
    dsimp only [gaussianDivisionStep]
    split_ifs with h
    · refine ⟨?_, ?_, ?_⟩
      · have hsub := Nat.sub_add_cancel h
        cases bit <;> simp [Nat.bit] at hsub ⊢ <;> nlinarith only [hi, hsub]
      · have hsub := Nat.sub_add_cancel h
        cases bit <;> simp [Nat.bit] at hsub ⊢ <;> nlinarith only [hr, hsub]
      · rw [hs, Nat.size_bit hne]
    · refine ⟨?_, Nat.lt_of_not_ge h, ?_⟩
      · cases bit <;> simp [Nat.bit] at ⊢ <;> nlinarith only [hi]
      · rw [hs, Nat.size_bit hne]

/-- G206: signed correction keeps Lean's exact Euclidean semantics. -/
theorem gaussian_signed_division_correct (n : ℤ) (D : ℕ) :
    let r := gaussianSignedDivision n D
    r.quotient = n / (D : ℤ) ∧ r.remainder = n % (D : ℤ) ∧
    r.rounds = if D = 0 then 0 else n.natAbs.size := by
  by_cases hD : D = 0
  · simp [gaussianSignedDivision, hD]
  have hd : 0 < D := Nat.pos_of_ne_zero hD
  have hdZ : (0 : ℤ) < D := by exact_mod_cast hd
  let r := gaussianNaturalDivision D n.natAbs
  have hc := gaussian_natural_division_correct D n.natAbs hd
  have he : (r.remainder : ℤ) + (D : ℤ) * (r.quotient : ℤ) = (n.natAbs : ℤ) := by
    exact_mod_cast hc.1
  have hr : (r.remainder : ℤ) < (D : ℤ) := by exact_mod_cast hc.2.1
  let out := gaussianSignedDivision n D
  have hinv : out.remainder + (D : ℤ) * out.quotient = n ∧
      0 ≤ out.remainder ∧ out.remainder < (D : ℤ) := by
    dsimp only [out, gaussianSignedDivision]
    rw [if_neg hD]
    by_cases hn : 0 ≤ n
    · simp only [if_pos hn]
      rw [Int.natCast_natAbs, abs_of_nonneg hn] at he
      exact ⟨he, by positivity, hr⟩
    · simp only [if_neg hn]
      rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hn)] at he
      by_cases hz : r.remainder = 0
      · simp only [show (gaussianNaturalDivision D n.natAbs).remainder = 0 from hz, if_true]
        simp only [hz, Nat.cast_zero, zero_add] at he
        exact ⟨by nlinarith only [he], le_refl _, hdZ⟩
      · simp only [show (gaussianNaturalDivision D n.natAbs).remainder ≠ 0 from hz, if_false]
        have hpos : (0 : ℤ) < r.remainder := by exact_mod_cast Nat.pos_of_ne_zero hz
        exact ⟨by nlinarith only [he], sub_nonneg.mpr hr.le, sub_lt_self _ hpos⟩
  have hu := (Int.ediv_emod_unique hdZ).mpr hinv
  refine ⟨hu.1.symm, hu.2.symm, ?_⟩
  dsimp only [gaussianSignedDivision]
  simp only [if_neg hD]
  split_ifs <;> exact hc.2.2

private theorem natural_division_le (D n : ℕ) (hD : 0 < D) :
    (gaussianNaturalDivision D n).quotient ≤ n ∧ (gaussianNaturalDivision D n).remainder ≤ n := by
  have h := (gaussian_natural_division_correct D n hD).1
  have hm : (gaussianNaturalDivision D n).quotient ≤ D * (gaussianNaturalDivision D n).quotient :=
    Nat.le_mul_of_pos_left _ hD
  constructor <;> nlinarith only [h, hm]

private theorem natural_division_work_bit (D n : ℕ) (bit : Bool) (h : n = 0 → bit = true) :
    gaussianNaturalDivisionWork D (Nat.bit bit n) = gaussianNaturalDivisionWork D n ++
      gaussianDivisionStepWork D bit (gaussianNaturalDivision D n) := by
  unfold gaussianNaturalDivisionWork
  rw [Nat.binaryRec_eq bit n (.inr h)]

/-- All recursively exposed unsigned operands fit the input/divisor word bound. -/
theorem gaussian_natural_division_work_bits (D n : ℕ) (hD : 0 < D) :
    ∀ z ∈ gaussianNaturalDivisionWork D n, z.size ≤ max n.size D.size := by
  induction n using Nat.binaryRec' with
  | zero =>
    intro z hz
    simp only [gaussianNaturalDivisionWork, Nat.binaryRec_zero, List.mem_singleton] at hz
    subst z
    exact le_max_right _ _
  | bit bit n hb ih =>
    have hne : Nat.bit bit n ≠ 0 := Nat.bit_ne_zero_iff.mpr hb
    have hsize := Nat.size_bit hne
    have hn : n ≤ Nat.bit bit n := by cases bit <;> simp [Nat.bit] <;> omega
    have hpre := natural_division_le D n hD
    have hpost := natural_division_le D (Nat.bit bit n) hD
    rw [natural_division_bit D n bit hb] at hpost
    have htrial : Nat.bit bit (gaussianNaturalDivision D n).remainder ≤ Nat.bit bit n := by
      cases bit <;> simp [Nat.bit] <;> omega
    have hq := Nat.size_le_size (hpre.1.trans hn)
    have hr := Nat.size_le_size (hpre.2.trans hn)
    have ht := Nat.size_le_size htrial
    have hoq := Nat.size_le_size hpost.1
    have hor := Nat.size_le_size hpost.2
    intro z hz
    rw [natural_division_work_bit D n bit hb] at hz
    simp only [List.mem_append] at hz
    rcases hz with hz | hz
    · exact (ih z hz).trans (by omega)
    · simp only [gaussianDivisionStepWork, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- G207: the negative correction also fits a linear input-word envelope. -/
theorem gaussian_signed_division_work_bits (n : ℤ) (D : ℕ) (hD : 0 < D) :
    ∀ z ∈ gaussianSignedDivisionWork n D,
      z.natAbs.size ≤ max n.natAbs.size D.size + 2 := by
  have hD0 : D ≠ 0 := Nat.ne_of_gt hD
  have hD0Z : (D : ℤ) ≠ 0 := by exact_mod_cast hD0
  have hdZ : (0 : ℤ) < D := by exact_mod_cast hD
  have hc := gaussian_signed_division_correct n D
  have hq : (gaussianSignedDivision n D).quotient.natAbs.size ≤ n.natAbs.size := by
    rw [hc.1]
    exact gaussian_integer_div_bits n D _ hD (le_refl _)
  have hr0 : 0 ≤ (gaussianSignedDivision n D).remainder := by
    rw [hc.2.1]; exact Int.emod_nonneg n hD0Z
  have hrD : (gaussianSignedDivision n D).remainder < (D : ℤ) := by
    rw [hc.2.1]; exact Int.emod_lt_of_pos n hdZ
  have hrabs : (gaussianSignedDivision n D).remainder.natAbs ≤ D := by
    have hh : |(gaussianSignedDivision n D).remainder| ≤ (D : ℤ) := by
      rw [abs_of_nonneg hr0]; exact hrD.le
    rw [← Int.natCast_natAbs] at hh
    exact_mod_cast hh
  have hr := Nat.size_le_size hrabs
  have hpre := Nat.size_le_size (natural_division_le D n.natAbs hD).1
  intro z hz
  simp only [gaussianSignedDivisionWork, if_neg hD0, List.mem_append] at hz
  rcases hz with hz | hz
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    simpa only [Int.natAbs_ofNat'] using
      (gaussian_natural_division_work_bits D n.natAbs hD w hw).trans (Nat.le_add_right _ 2)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_one, Nat.size_one] <;> omega

/-- G208: the returned quotient implements the previous literal rounding. -/
theorem gaussian_binary_round_correct (b : ℕ) (n : ℤ) (D : ℕ) :
    gaussianBinaryRound b n D = gaussianRationalRound b ((n : ℚ) / D) ∧
    (gaussianSignedDivision ((2 : ℤ) ^ b * n) D).rounds ≤ b + n.natAbs.size + 1 := by
  have hc := gaussian_signed_division_correct ((2 : ℤ) ^ b * n) D
  constructor
  · exact hc.1.trans (gaussian_unreduced_round_eq n D b)
  · rw [hc.2.2]
    split_ifs
    · omega
    · have hp : ((2 : ℤ) ^ b).natAbs.size ≤ b + 1 := by
        norm_num [Int.natAbs_pow, Nat.size_pow]
      exact (gaussian_integer_mul_bits ((2 : ℤ) ^ b) n (b + 1) n.natAbs.size hp
        (le_refl _)).trans (by omega)

/-- G209: the concrete exp consumer preserves every output integer. -/
theorem gaussian_binary_dyadic_exp_correct (a B b : ℕ) (x : GaussianDyadicScalar) :
    gaussianBinaryDyadicExp a x B b = gaussianIntegerDyadicExp a x B b ∧
    (‖gaussianScalarDecode a x‖ ≤ (B : ℝ) →
      ‖gaussianScalarDecode b (gaussianBinaryDyadicExp a x B b) -
        Complex.exp (gaussianScalarDecode a x)‖ ≤ 2 / (2 : ℝ) ^ b) := by
  have hround (n : ℤ) (D : ℕ) : gaussianBinaryRound b n D = ((2 : ℤ) ^ b * n) / (D : ℤ) :=
    (gaussian_signed_division_correct _ _).1
  have heq : gaussianBinaryDyadicExp a x B b = gaussianIntegerDyadicExp a x B b := by
    simp only [gaussianBinaryDyadicExp, gaussianIntegerDyadicExp, hround]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact gaussian_integer_dyadic_exp_error a B b x

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
