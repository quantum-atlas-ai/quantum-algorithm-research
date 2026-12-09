import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicRationalRotation
set_option backward.isDefEq.respectTransparency false
/-! # Actual binary-prefix slice masses and rotation requests

Finite list slices use zero padding implicitly: dropping beyond the row
returns the empty list. The executable probability is a rational quotient;
square roots occur only in the ideal branch-amplitude specification.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Mass of a bounded slice, including partial or wholly padded intervals. -/
def rowSliceMass (row : List ℚ) (lo hi : ℕ) : ℚ :=
  ((row.drop lo).take (hi-lo)).sum

def intervalMass (row : List ℚ) (lo width : ℕ) : ℚ :=
  ((row.drop lo).take width).sum

/-- The block with the prescribed higher prefix and `bit` lower bits free. -/
def prefixMass (row : List ℚ) (bit pref : ℕ) : ℚ :=
  intervalMass row (pref * 2^bit) (2^bit)

/-- The actual requested right-branch conditional probability. -/
def prefixProbability (row : List ℚ) (bit pref : ℕ) : ℚ :=
  prefixMass row bit (2*pref+1) / prefixMass row (bit+1) pref

/-- The actual compiler skips a zero-mass subtree instead of requesting it. -/
def prefixRequest (row : List ℚ) (bit pref : ℕ) : Option ℚ :=
  if prefixMass row (bit+1) pref = 0 then none else some (prefixProbability row bit pref)

theorem intervalMass_split (row : List ℚ) (lo left right : ℕ) :
    intervalMass row lo (left+right) = intervalMass row lo left + intervalMass row (lo+left) right := by
  simp only [intervalMass, List.take_add, List.sum_append, List.drop_drop]

theorem prefixMass_split (row : List ℚ) (bit pref : ℕ) :
    prefixMass row (bit+1) pref = prefixMass row bit (2*pref) + prefixMass row bit (2*pref+1) := by
  have hp : 2^(bit+1) = 2^bit+2^bit := by rw [pow_succ]; omega
  simp only [prefixMass, hp, intervalMass_split]
  congr 2 <;> ring

/-- These are precisely the emitter's [lo:mid] and [mid:hi] Python slices. -/
theorem prefix_actual_slices (row : List ℚ) (bit pref : ℕ) :
    rowSliceMass row (pref*2^(bit+1)) ((2*pref+1)*2^bit) = prefixMass row bit (2*pref) ∧
    rowSliceMass row ((2*pref+1)*2^bit) ((pref+1)*2^(bit+1)) = prefixMass row bit (2*pref+1) := by
  have hs : pref * 2^(bit+1) = (2*pref)*2^bit := by rw [pow_succ]; ring
  have hm : (2*pref+1)*2^bit = (2*pref)*2^bit+2^bit := by ring
  have hh : (pref+1)*2^(bit+1) = (2*pref+1)*2^bit+2^bit := by rw [pow_succ]; ring
  simp only [rowSliceMass, prefixMass, intervalMass, hs, hh, Nat.add_sub_cancel_left, hm]
  simp

theorem prefixMass_nonneg (row : List ℚ) (hn : ∀ x ∈ row, 0 ≤ x) (bit pref : ℕ) :
    0 ≤ prefixMass row bit pref := by
  apply List.sum_nonneg
  intro x hx
  exact hn x (List.mem_of_mem_drop (List.mem_of_mem_take hx))

theorem prefixMass_root (row : List ℚ) (s : ℕ) (hsize : row.length ≤ 2^s) :
    prefixMass row s 0 = row.sum := by
  simp [prefixMass, intervalMass, List.take_of_length_le hsize]

theorem prefixMass_padding (row : List ℚ) (bit pref : ℕ)
    (hpad : row.length ≤ pref*2^bit) : prefixMass row bit pref = 0 := by
  simp [prefixMass, intervalMass, List.drop_eq_nil_of_le hpad]

theorem prefixMass_leaf (row : List ℚ) (pref : ℕ) :
    prefixMass row 0 pref = row[pref]?.getD 0 := by
  induction row generalizing pref with
  | nil => simp [prefixMass, intervalMass]
  | cons a row ih =>
    cases pref with
    | zero => simp [prefixMass, intervalMass, List.take_one]
    | succ pref => simpa [prefixMass, intervalMass] using ih pref

theorem prefixMass_zero_children (row : List ℚ) (hn : ∀ x ∈ row, 0 ≤ x) (bit pref : ℕ)
    (hz : prefixMass row (bit+1) pref = 0) :
    prefixMass row bit (2*pref) = 0 ∧ prefixMass row bit (2*pref+1) = 0 := by
  have h := prefixMass_split row bit pref
  have hl := prefixMass_nonneg row hn bit (2*pref)
  have hr := prefixMass_nonneg row hn bit (2*pref+1)
  constructor <;> linarith

theorem prefixProbability_bounds (row : List ℚ) (hn : ∀ x ∈ row, 0 ≤ x) (bit pref : ℕ) :
    0 ≤ prefixProbability row bit pref ∧ prefixProbability row bit pref ≤ 1 := by
  have hm := prefixMass_nonneg row hn (bit+1) pref
  have hl := prefixMass_nonneg row hn bit (2*pref)
  have hr := prefixMass_nonneg row hn bit (2*pref+1)
  have hs := prefixMass_split row bit pref
  by_cases hz : prefixMass row (bit+1) pref = 0
  · simp [prefixProbability, hz]
  · have hp : 0 < prefixMass row (bit+1) pref := lt_of_le_of_ne hm (Ne.symm hz)
    exact ⟨div_nonneg hr hm, (div_le_one hp).mpr (by linarith)⟩

/-- The two positive ideal amplitudes, including zero-parent/padded cases.
This is the target specification of the rational request, not a free gate. -/
theorem prefix_branch_amplitudes (row : List ℚ) (hn : ∀ x ∈ row, 0 ≤ x) (bit pref : ℕ) :
    Real.sqrt (prefixMass row (bit+1) pref : ℝ) *
        Real.sqrt (1-(prefixProbability row bit pref : ℝ)) = Real.sqrt (prefixMass row bit (2*pref) : ℝ) ∧
    Real.sqrt (prefixMass row (bit+1) pref : ℝ) *
        Real.sqrt (prefixProbability row bit pref : ℝ) = Real.sqrt (prefixMass row bit (2*pref+1) : ℝ) := by
  have hm : 0 ≤ (prefixMass row (bit+1) pref : ℝ) := by exact_mod_cast prefixMass_nonneg row hn (bit+1) pref
  have hs : (prefixMass row (bit+1) pref : ℝ) =
      (prefixMass row bit (2*pref) : ℝ) + (prefixMass row bit (2*pref+1) : ℝ) := by
    exact_mod_cast prefixMass_split row bit pref
  by_cases hz : prefixMass row (bit+1) pref = 0
  · obtain ⟨hl,hr⟩ := prefixMass_zero_children row hn bit pref hz
    simp [hz, hl, hr]
  · have hne : (prefixMass row (bit+1) pref : ℝ) ≠ 0 := by exact_mod_cast hz
    simp only [prefixProbability, Rat.cast_div]
    rw [← Real.sqrt_mul hm, ← Real.sqrt_mul hm]
    constructor
    · congr 1
      field_simp
      nlinarith [hs]
    · congr 1
      exact mul_div_cancel₀ _ hne

/-- Zero-mass skips and every live request are derived from the actual row. -/
theorem prefix_request_endpoint (row : List ℚ) (hn : ∀ x ∈ row, 0 ≤ x) (bit pref : ℕ) :
    (prefixRequest row bit pref = none ↔ prefixMass row (bit+1) pref = 0) ∧
    (∀ p, prefixRequest row bit pref = some p →
      p = prefixProbability row bit pref ∧ 0 ≤ p ∧ p ≤ 1) := by
  have hb := prefixProbability_bounds row hn bit pref
  unfold prefixRequest
  split <;> simp_all

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
