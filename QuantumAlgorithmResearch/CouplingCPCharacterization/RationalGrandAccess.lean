import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralGrandKraus
import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicCountsRoot
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
open scoped BigOperators

/-! Actual rational positions/values for the same original grand Kraus matrices.
The input functions are caller-owned classical algorithms. Matches records only
classical parameter identity, not correct quantum outputs or complexity.
Preimages are supplied classical lists, not an implemented reversible oracle.
The returned Gaussian rational describes an approximate matrix, not exact sqrt.
-/
structure RationalGrandData (n κ : ℕ) where
  probability : Fin κ → ℚ
  stationary : Fin n → ℚ
  image : Fin κ → Fin n → Fin n

def RationalGrandData.Matches {n κ : ℕ} (D : RationalGrandData n κ)
    {S : CouplingSource (Fin n)} (G : GrandRepresentation S κ) (π : StationaryLaw S) : Prop :=
  (∀ r, (D.probability r : ℝ) = G.probability r) ∧
  (∀ x, (D.stationary x : ℝ) = π.prob x) ∧
  (∀ r x, D.image r x = G.image r x)

def RationalGrandData.squaredWeight {n κ : ℕ} (D : RationalGrandData n κ)
    (r : Fin κ) (x a : Fin n) : ℚ := D.probability r*D.stationary x/D.stationary a

def RationalGrandData.value {n κ : ℕ} (D : RationalGrandData n κ)
    (b : ℕ) (r : Fin κ) (x a : Fin n) : ℚ :=
  if D.image r x = a then
    (Dyadic.rootCount (2^b) (D.squaredWeight r x a) : ℚ)/((2^b : ℕ) : ℚ) else 0


def RationalGrandData.rowPositions {n κ : ℕ} (D : RationalGrandData n κ)
    (r : Fin κ) (x : Fin n) : List (Fin n) := [D.image r x]

/-- Classical preimage data; this contract makes no generation or cost claim. -/
structure RationalPreimages {n κ : ℕ} (D : RationalGrandData n κ) where
  columns : Fin κ → Fin n → List (Fin n)
  nodup : ∀ r a, (columns r a).Nodup
  mem_iff : ∀ r a x, x ∈ columns r a ↔ D.image r x = a

def RationalGrandData.approxMatrix {n κ : ℕ} (D : RationalGrandData n κ)
    (b : ℕ) (r : Fin κ) : Matrix (Fin n) (Fin n) ℂ :=
  fun x a => (D.value b r x a : ℂ)


def RationalGrandData.packet {n κ : ℕ} (D : RationalGrandData n κ)
    (b : ℕ) (r : Fin κ) (x a : Fin n) : GaussianRat := (D.value b r x a, 0)

def RationalGrandData.rowPosition {n κ : ℕ} (D : RationalGrandData n κ)
    (r : Fin κ) (x : Fin n) (j : ℕ) : Option (Fin n) :=
  if j = 0 then some (D.image r x) else none

def RationalPreimages.columnPosition {n κ : ℕ} {D : RationalGrandData n κ}
    (P : RationalPreimages D) (r : Fin κ) (a : Fin n) (j : ℕ) : Option (Fin n) :=
  (P.columns r a)[j]?


theorem rowPosition_some_iff {n κ : ℕ} (D : RationalGrandData n κ)
    (r : Fin κ) (x a : Fin n) (j : ℕ) :
    D.rowPosition r x j = some a ↔ j = 0 ∧ D.image r x = a := by
  by_cases h : j = 0 <;> simp [RationalGrandData.rowPosition, h]

theorem columnPosition_some {n κ : ℕ} {D : RationalGrandData n κ}
    (P : RationalPreimages D) (r : Fin κ) (a x : Fin n) (j : ℕ)
    (h : P.columnPosition r a j = some x) : D.image r x = a :=
  (P.mem_iff r a x).mp (List.mem_of_getElem? h)

theorem columnPosition_exists_iff {n κ : ℕ} {D : RationalGrandData n κ}
    (P : RationalPreimages D) (r : Fin κ) (a x : Fin n) :
    (∃ j, P.columnPosition r a j = some x) ↔ D.image r x = a := by
  change (∃ j, (P.columns r a)[j]? = some x) ↔ _
  rw [← P.mem_iff r a x]
  exact List.mem_iff_getElem?.symm

theorem packet_matrix {n κ : ℕ} (D : RationalGrandData n κ)
    (b : ℕ) (r : Fin κ) (x a : Fin n) :
    gaussianRatComplex (D.packet b r x a) = D.approxMatrix b r x a := by
  simp [RationalGrandData.packet, RationalGrandData.approxMatrix, gaussianRatComplex]

theorem value_off_image {n κ : ℕ} (D : RationalGrandData n κ)
    (b : ℕ) (r : Fin κ) (x a : Fin n) (hi : D.image r x ≠ a) :
    D.value b r x a = 0 := by simp [RationalGrandData.value, hi]

theorem value_zero_probability {n κ : ℕ} (D : RationalGrandData n κ)
    (b : ℕ) (r : Fin κ) (hp : D.probability r = 0) :
    ∀ x a, D.value b r x a = 0 := by
  intro x a
  simp [RationalGrandData.value, RationalGrandData.squaredWeight, hp, Dyadic.rootCount]

theorem value_off_row {n κ : ℕ} (D : RationalGrandData n κ)
    (b : ℕ) (r : Fin κ) (x a : Fin n) (h : a ∉ D.rowPositions r x) :
    D.value b r x a = 0 := by
  apply value_off_image
  simpa [RationalGrandData.rowPositions, eq_comm] using h

theorem value_off_column {n κ : ℕ} (D : RationalGrandData n κ) (P : RationalPreimages D)
    (b : ℕ) (r : Fin κ) (x a : Fin n) (h : x ∉ P.columns r a) :
    D.value b r x a = 0 := by
  apply value_off_image
  exact fun hi => h ((P.mem_iff r a x).mpr hi)

variable {n κ : ℕ} (D : RationalGrandData n κ) {S : CouplingSource (Fin n)}
  (G : GrandRepresentation S κ) (π : StationaryLaw S) (hD : D.Matches G π)
include hD

theorem squaredWeight_cast (r : Fin κ) (x a : Fin n) :
    (D.squaredWeight r x a : ℝ) = G.probability r*π.prob x/π.prob a := by
  simp only [RationalGrandData.squaredWeight, Rat.cast_div, Rat.cast_mul, hD.1, hD.2.1]

theorem squaredWeight_nonneg (r : Fin κ) (x a : Fin n) :
    0 ≤ D.squaredWeight r x a := by
  have h : (0:ℝ) ≤ (D.squaredWeight r x a : ℝ) := by
    rw [squaredWeight_cast D G π hD]
    exact div_nonneg (mul_nonneg (G.nonneg r) (le_of_lt (π.positive x)))
      (le_of_lt (π.positive a))
  exact_mod_cast h

theorem value_bounds (b : ℕ) (r : Fin κ) (x a : Fin n) :
    0 ≤ D.value b r x a ∧
    (D.value b r x a : ℝ) ≤ (seedKraus G π r x a).re ∧
    (seedKraus G π r x a).re < (D.value b r x a : ℝ)+1/((2^b : ℕ) : ℝ) := by
  have hh : (0:ℝ) < ((2^b : ℕ) : ℝ) := by positivity
  have hq : (0:ℚ) < ((2^b : ℕ) : ℚ) := by positivity
  rw [seedKraus_original_entry]
  by_cases hi : D.image r x = a
  · have hg : G.image r x = a := (hD.2.2 r x).symm.trans hi
    have hb := Dyadic.rootCount_bounds (2^b) (D.squaredWeight r x a)
      (squaredWeight_nonneg D G π hD r x a)
    rw [squaredWeight_cast D G π hD] at hb
    simp only [RationalGrandData.value, if_pos hi, if_pos hg, Complex.ofReal_re,
      Rat.cast_div, Rat.cast_natCast]
    refine ⟨div_nonneg (by positivity) (le_of_lt hq), ?_, ?_⟩
    · exact (div_le_iff₀ hh).mpr (by simpa [mul_comm] using hb.1)
    · rw [← add_div]
      exact (lt_div_iff₀ hh).mpr (by simpa [mul_comm] using hb.2)
  · have hg : G.image r x ≠ a := by intro h; exact hi ((hD.2.2 r x).trans h)
    simp [RationalGrandData.value, hi, hg]

theorem value_error (b : ℕ) (r : Fin κ) (x a : Fin n) :
    ‖(D.value b r x a : ℂ)-seedKraus G π r x a‖ < 1/((2^b : ℕ) : ℝ) := by
  have hb := value_bounds D G π hD b r x a
  have hr : seedKraus G π r x a = ((seedKraus G π r x a).re : ℂ) := by
    rw [seedKraus_original_entry]
    split_ifs <;> simp
  have hc : (D.value b r x a : ℂ) = ((D.value b r x a : ℝ) : ℂ) := by norm_cast
  rw [hc, hr, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hb.2.1)]
  linarith [hb.2.2]

theorem squaredWeight_le_one_of_image (r : Fin κ) (x a : Fin n)
    (hi : D.image r x = a) : D.squaredWeight r x a ≤ 1 := by
  have hg : G.image r x = a := (hD.2.2 r x).symm.trans hi
  have hk_nonneg (z y : Fin n) : 0 ≤ S.kernel z y := by
    rw [grand_kernel G]
    exact Finset.sum_nonneg (fun r _ => by split_ifs <;> simp [G.nonneg])
  have hp : G.probability r ≤ S.kernel a x := by
    rw [grand_kernel G]
    have h := Finset.single_le_sum
      (s := (Finset.univ : Finset (Fin κ)))
      (f := fun j => if G.image j x = a then G.probability j else 0)
      (fun j _ => by split_ifs <;> simp [G.nonneg]) (Finset.mem_univ r)
    simpa only [if_pos hg] using h
  have hs : S.kernel a x*π.prob x ≤ π.prob a := by
    rw [← π.stationary a]
    exact Finset.single_le_sum
      (fun y _ => mul_nonneg (hk_nonneg a y) (le_of_lt (π.positive y))) (Finset.mem_univ x)
  have he : (D.squaredWeight r x a : ℝ) ≤ 1 := by
    rw [squaredWeight_cast D G π hD]
    exact (div_le_one (π.positive a)).mpr
      ((mul_le_mul_of_nonneg_right hp (le_of_lt (π.positive x))).trans hs)
  exact_mod_cast he

theorem value_numerator_bound (b : ℕ) (r : Fin κ) (x a : Fin n)
    (hi : D.image r x = a) :
    Dyadic.rootCount (2^b) (D.squaredWeight r x a) ≤ 2^b :=
  Dyadic.rootCount_le_half _ _ (squaredWeight_nonneg D G π hD r x a)
    (squaredWeight_le_one_of_image D G π hD r x a hi)


theorem value_le_one (b : ℕ) (r : Fin κ) (x a : Fin n) : D.value b r x a ≤ 1 := by
  by_cases hi : D.image r x = a
  · simp only [RationalGrandData.value, if_pos hi]
    apply (div_le_one (by positivity : (0:ℚ) < ((2^b : ℕ) : ℚ))).mpr
    exact_mod_cast value_numerator_bound D G π hD b r x a hi
  · simp [RationalGrandData.value, hi]

theorem rational_access_endpoint (P : RationalPreimages D) (b : ℕ) (r : Fin κ) :
    (∀ x, (D.rowPositions r x).length = 1 ∧ (D.rowPositions r x).Nodup) ∧
    (∀ a, (P.columns r a).Nodup) ∧
    (∀ x a, a ∉ D.rowPositions r x → D.value b r x a = 0) ∧
    (∀ x a, x ∉ P.columns r a → D.value b r x a = 0) ∧
    (∀ x a, 0 ≤ D.value b r x a ∧ D.value b r x a ≤ 1 ∧
      ‖D.approxMatrix b r x a-seedKraus G π r x a‖ < 1/((2^b : ℕ) : ℝ)) := by
  refine ⟨?_, P.nodup r, value_off_row D b r, value_off_column D P b r, ?_⟩
  · intro x
    simp [RationalGrandData.rowPositions]
  · intro x a
    exact ⟨(value_bounds D G π hD b r x a).1, value_le_one D G π hD b r x a,
      value_error D G π hD b r x a⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General
