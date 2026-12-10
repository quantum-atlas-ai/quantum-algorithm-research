import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicPrefixMass
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralWeightedSource
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Size
set_option backward.isDefEq.respectTransparency false
/-! # Rational reverse rows read from the same stationary source

The input is a dense rational kernel and positive stationary probabilities.
No normalized reverse row or prepared quantum output is an input field.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
open scoped BigOperators

/-- The actual `(n-1).bit_length()` used by the dense emitter. -/
def rowAddressBits (n : ℕ) : ℕ := Nat.size (n-1)

def rowRotationSlots (n : ℕ) : ℕ := n*(2^rowAddressBits n-1)

def rowSelectorBits (n precision : ℕ) : ℕ := precision+Nat.size (max 1 (rowRotationSlots n))+4

theorem rowAddressBits_capacity (n : ℕ) : n ≤ 2^rowAddressBits n := by
  have h := Nat.lt_size_self (n-1)
  unfold rowAddressBits
  omega

theorem rowSelectorBits_ge_two (n precision : ℕ) : 2 ≤ rowSelectorBits n precision := by
  unfold rowSelectorBits
  omega

/-- The numeric budget for all potential slots; this does not yet assert
the whole physical schedule's hybrid theorem or its gate count. -/
theorem row_slot_error_budget (n precision : ℕ) :
    12*(rowRotationSlots n : ℝ)/((2^rowSelectorBits n precision : ℕ) : ℝ) ≤
      1/((2^precision : ℕ) : ℝ) := by
  have hs : rowRotationSlots n < 2^Nat.size (max 1 (rowRotationSlots n)) :=
    (Nat.le_max_right _ _).trans_lt (Nat.lt_size_self _)
  have hs' : (rowRotationSlots n : ℝ) < 2^Nat.size (max 1 (rowRotationSlots n)) := by exact_mod_cast hs
  have hpow : (2 : ℝ)^rowSelectorBits n precision =
      2^precision * 2^Nat.size (max 1 (rowRotationSlots n)) * 16 := by
    simp [rowSelectorBits, pow_add]
    ring
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [hpow]
  calc
    _ ≤ ((16 : ℝ)*2^Nat.size (max 1 (rowRotationSlots n))) /
        (2^precision * 2^Nat.size (max 1 (rowRotationSlots n)) * 16) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (Nat.size (max 1 (rowRotationSlots n)))]
    _ = _ := by field_simp

def rationalReverseEntry {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (a x : Fin n) : ℚ := π x * P a x / π a

def rationalReverseRow {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (a : Fin n) : List ℚ := List.ofFn (rationalReverseEntry P π a)

theorem rationalReverseEntry_nonneg {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (hP : ∀ a x, 0 ≤ P a x) (hπ : ∀ x, 0 < π x) (a x : Fin n) :
    0 ≤ rationalReverseEntry P π a x :=
  div_nonneg (mul_nonneg (hπ x).le (hP a x)) (hπ a).le

theorem rationalReverseEntry_sum {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (hπ : ∀ x, 0 < π x) (hstationary : ∀ a, ∑ x, P a x * π x = π a) (a : Fin n) :
    ∑ x, rationalReverseEntry P π a x = 1 := by
  simp only [rationalReverseEntry, ← Finset.sum_div]
  simp_rw [mul_comm (π _) (P a _)]
  rw [hstationary, div_self (ne_of_gt (hπ a))]

theorem rationalReverseRow_nonneg {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (hP : ∀ a x, 0 ≤ P a x) (hπ : ∀ x, 0 < π x) (a : Fin n) :
    ∀ p ∈ rationalReverseRow P π a, 0 ≤ p := by
  intro p hp
  obtain ⟨x,rfl⟩ := List.mem_ofFn.mp hp
  exact rationalReverseEntry_nonneg P π hP hπ a x

theorem rationalReverseRow_sum {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (hπ : ∀ x, 0 < π x) (hstationary : ∀ a, ∑ x, P a x * π x = π a) (a : Fin n) :
    (rationalReverseRow P π a).sum = 1 := by
  simpa only [rationalReverseRow, List.sum_ofFn] using rationalReverseEntry_sum P π hπ hstationary a

theorem rationalReverseRow_root {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (hπ : ∀ x, 0 < π x) (hstationary : ∀ a, ∑ x, P a x * π x = π a) (a : Fin n) :
    prefixMass (rationalReverseRow P π a) (rowAddressBits n) 0 = 1 := by
  rw [prefixMass_root _ _ (by simpa [rationalReverseRow] using rowAddressBits_capacity n)]
  exact rationalReverseRow_sum P π hπ hstationary a

@[simp] theorem rationalReverseRow_length {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (a : Fin n) : (rationalReverseRow P π a).length = n := by simp [rationalReverseRow]

/-- Numerical reverse entries are the same stationary-ratio expression as
in the original general source, after casting actual rational input data. -/
theorem rationalReverseEntry_source {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (S : General.CouplingSource (Fin n)) (law : General.StationaryLaw S)
    (hP : ∀ a x, S.kernel a x = (P a x : ℝ)) (hπ : ∀ x, law.prob x = (π x : ℝ))
    (a x : Fin n) : (rationalReverseEntry P π a x : ℝ) =
      law.prob x * S.kernel a x / law.prob a := by
  simp only [rationalReverseEntry, Rat.cast_div, Rat.cast_mul, hP, hπ]

/-- Actual dense source validation implies the normalization and numeric
request bounds needed by the prefix emitter; no row certificate is given. -/
theorem rationalReverseRow_endpoint {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (hP : ∀ a x, 0 ≤ P a x) (hπ : ∀ x, 0 < π x)
    (hstationary : ∀ a, ∑ x, P a x * π x = π a) (a : Fin n) (bit pref : ℕ) :
    (rationalReverseRow P π a).length = n ∧
    (rationalReverseRow P π a).sum = 1 ∧
    (∀ p ∈ rationalReverseRow P π a, 0 ≤ p) ∧
    0 ≤ prefixProbability (rationalReverseRow P π a) bit pref ∧
      prefixProbability (rationalReverseRow P π a) bit pref ≤ 1 := by
  have hn := rationalReverseRow_nonneg P π hP hπ a
  exact ⟨rationalReverseRow_length P π a, rationalReverseRow_sum P π hπ hstationary a,
    hn, prefixProbability_bounds _ hn bit pref⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
