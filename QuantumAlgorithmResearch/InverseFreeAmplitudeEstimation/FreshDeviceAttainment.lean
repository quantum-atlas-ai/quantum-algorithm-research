import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceKernel
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Explicit normalized pairs attaining the fresh-sign one-call recurrence

R56, Section 4, in the actual three-dimensional data coordinates of
`FreshDeviceKernel`.  The active/dormant plane is `(p, 0, q)`.  Normalization
is stated using its physical Hermitian Gram `star x ⬝ᵥ x = 1`, not the
unrelated supremum norm on an ordinary function type.

Every sign's output Gram is computed from the actual ordinary-query branch
with its arbitrary known left unitary.  No desired output law is a premise.
This module supplies the pair data for common-unitary transport; it does not
yet construct the iterated feedback protocol or its final measurement.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceAttainment

open Matrix
open FreshDeviceKernel
open scoped BigOperators

def bandA (c : ℝ) : ℝ := (1 + c) / 2
def bandB (c : ℝ) : ℝ := (1 - c) / 2
def clippedStep (c r : ℝ) : ℝ := max 0 (bandA c * r - bandB c)

def amplitudeA (r : ℝ) : ℝ := Real.sqrt ((1 + r) / 2)
def amplitudeB (r : ℝ) : ℝ := Real.sqrt ((1 - r) / 2)

theorem amplitudeA_sq (r : ℝ) (hr0 : 0 ≤ r) :
    amplitudeA r ^ 2 = (1 + r) / 2 := by
  exact Real.sq_sqrt (by linarith)

theorem amplitudeB_sq (r : ℝ) (hr1 : r ≤ 1) :
    amplitudeB r ^ 2 = (1 - r) / 2 := by
  exact Real.sq_sqrt (by linarith)

theorem amplitudes_normalized (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    amplitudeA r ^ 2 + amplitudeB r ^ 2 = 1 := by
  rw [amplitudeA_sq r hr0, amplitudeB_sq r hr1]
  ring

theorem amplitudes_overlap (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    amplitudeA r ^ 2 - amplitudeB r ^ 2 = r := by
  rw [amplitudeA_sq r hr0, amplitudeB_sq r hr1]
  ring

/-- Actual data vectors in the active/dormant plane. -/
def plane (p q : ℝ) : Fin 3 → ℂ := ![(p : ℂ), 0, (q : ℂ)]

theorem plane_inner (p q u v : ℝ) :
    star (plane p q) ⬝ᵥ plane u v = ((p * u + q * v : ℝ) : ℂ) := by
  rw [Matrix.vec3_dotProduct]
  simp [plane]

theorem plane_self (p q : ℝ) :
    star (plane p q) ⬝ᵥ plane p q = ((p ^ 2 + q ^ 2 : ℝ) : ℂ) := by
  rw [plane_inner]
  congr 1
  ring

/-- The sine term vanishes separately for each actual sign, before averaging. -/
theorem plane_sign_inner (t : ℝ) (s : Bool) (p q u v : ℝ) :
    star (plane p q) ⬝ᵥ (signBranch3 t s *ᵥ plane u v) =
      ((Real.cos t * (p * u) + q * v : ℝ) : ℂ) := by
  cases s <;>
    simp [signBranch3, rotation3, plane, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;> ring

theorem raw_branch_inner (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (s : Bool) (x y : Fin 3 → ℂ) :
    star (rawBranch3 K theta s *ᵥ x) ⬝ᵥ (rawBranch3 K phi s *ᵥ y) =
      star x ⬝ᵥ (signBranch3 (phi - theta) s *ᵥ y) := by
  simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    rawBranch3_cross K hK]

theorem raw_branch_preserves_inner
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta : ℝ) (s : Bool) (x y : Fin 3 → ℂ) :
    star (rawBranch3 K theta s *ᵥ x) ⬝ᵥ (rawBranch3 K theta s *ᵥ y) =
      star x ⬝ᵥ y := by
  have hU : (rawBranch3 K theta s)ᴴ * rawBranch3 K theta s = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (rawBranch3_unitary K hK theta s).1
  simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    hU, Matrix.vecMul_one]

theorem plane_raw_inner (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (s : Bool) (p q u v : ℝ) :
    star (rawBranch3 K theta s *ᵥ plane p q) ⬝ᵥ
        (rawBranch3 K phi s *ᵥ plane u v) =
      ((Real.cos (phi - theta) * (p * u) + q * v : ℝ) : ℂ) := by
  rw [raw_branch_inner K hK, plane_sign_inner]

def directLeft (r : ℝ) : Fin 3 → ℂ := plane (amplitudeA r) (amplitudeB r)
def directRight (r : ℝ) : Fin 3 → ℂ := plane (amplitudeA r) (-amplitudeB r)

theorem direct_pair_gram (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    star (directLeft r) ⬝ᵥ directLeft r = 1 ∧
    star (directRight r) ⬝ᵥ directRight r = 1 ∧
    star (directLeft r) ⬝ᵥ directRight r = (r : ℂ) := by
  have hn := amplitudes_normalized r hr0 hr1
  have ho := amplitudes_overlap r hr0 hr1
  constructor
  · rw [directLeft, plane_self]
    exact_mod_cast hn
  constructor
  · rw [directRight, plane_self, neg_sq]
    exact_mod_cast hn
  · rw [directLeft, directRight, plane_inner]
    have hreal : amplitudeA r * amplitudeA r + amplitudeB r * -amplitudeB r = r := by
      nlinarith [ho]
    exact_mod_cast hreal

theorem direct_raw_inner
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (s : Bool) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    star (rawBranch3 K theta s *ᵥ directLeft r) ⬝ᵥ
        (rawBranch3 K phi s *ᵥ directRight r) =
      ((bandA (Real.cos (phi - theta)) * r - bandB (Real.cos (phi - theta)) : ℝ) : ℂ) := by
  rw [directLeft, directRight, plane_raw_inner K hK]
  have hreal : Real.cos (phi - theta) * (amplitudeA r * amplitudeA r) +
      amplitudeB r * -amplitudeB r =
      bandA (Real.cos (phi - theta)) * r - bandB (Real.cos (phi - theta)) := by
    calc
      _ = Real.cos (phi - theta) * amplitudeA r ^ 2 - amplitudeB r ^ 2 := by ring
      _ = _ := by rw [amplitudeA_sq r hr0, amplitudeB_sq r hr1]; unfold bandA bandB; ring
  exact_mod_cast hreal

/-- R56's over-zero pair, with explicit real square-root coordinates. -/
def rotatedLeft (r z : ℝ) : Fin 3 → ℂ :=
  plane (amplitudeA r * amplitudeA z - amplitudeB r * amplitudeB z)
    (amplitudeA r * amplitudeB z + amplitudeB r * amplitudeA z)

def rotatedRight (r z : ℝ) : Fin 3 → ℂ :=
  plane (amplitudeA r * amplitudeA z + amplitudeB r * amplitudeB z)
    (amplitudeA r * amplitudeB z - amplitudeB r * amplitudeA z)

theorem rotated_pair_gram (r z : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    star (rotatedLeft r z) ⬝ᵥ rotatedLeft r z = 1 ∧
    star (rotatedRight r z) ⬝ᵥ rotatedRight r z = 1 ∧
    star (rotatedLeft r z) ⬝ᵥ rotatedRight r z = (r : ℂ) := by
  have hnr := amplitudes_normalized r hr0 hr1
  have hnz := amplitudes_normalized z hz0 hz1
  have hor := amplitudes_overlap r hr0 hr1
  constructor
  · rw [rotatedLeft, plane_self]
    have hreal :
        (amplitudeA r * amplitudeA z - amplitudeB r * amplitudeB z) ^ 2 +
          (amplitudeA r * amplitudeB z + amplitudeB r * amplitudeA z) ^ 2 = 1 := by
      calc
        _ = (amplitudeA r ^ 2 + amplitudeB r ^ 2) *
            (amplitudeA z ^ 2 + amplitudeB z ^ 2) := by ring
        _ = 1 := by rw [hnr, hnz]; norm_num
    exact_mod_cast hreal
  constructor
  · rw [rotatedRight, plane_self]
    have hreal :
        (amplitudeA r * amplitudeA z + amplitudeB r * amplitudeB z) ^ 2 +
          (amplitudeA r * amplitudeB z - amplitudeB r * amplitudeA z) ^ 2 = 1 := by
      calc
        _ = (amplitudeA r ^ 2 + amplitudeB r ^ 2) *
            (amplitudeA z ^ 2 + amplitudeB z ^ 2) := by ring
        _ = 1 := by rw [hnr, hnz]; norm_num
    exact_mod_cast hreal
  · rw [rotatedLeft, rotatedRight, plane_inner]
    have hreal :
        (amplitudeA r * amplitudeA z - amplitudeB r * amplitudeB z) *
            (amplitudeA r * amplitudeA z + amplitudeB r * amplitudeB z) +
          (amplitudeA r * amplitudeB z + amplitudeB r * amplitudeA z) *
            (amplitudeA r * amplitudeB z - amplitudeB r * amplitudeA z) = r := by
      calc
        _ = (amplitudeA r ^ 2 - amplitudeB r ^ 2) *
            (amplitudeA z ^ 2 + amplitudeB z ^ 2) := by ring
        _ = r := by rw [hor, hnz]; ring
    exact_mod_cast hreal

theorem rotated_raw_inner
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (s : Bool) (r z : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    star (rawBranch3 K theta s *ᵥ rotatedLeft r z) ⬝ᵥ
        (rawBranch3 K phi s *ᵥ rotatedRight r z) =
      ((bandA (Real.cos (phi - theta)) * r - bandB (Real.cos (phi - theta)) * z : ℝ) : ℂ) := by
  rw [rotatedLeft, rotatedRight, plane_raw_inner K hK]
  have hreal :
      Real.cos (phi - theta) *
          ((amplitudeA r * amplitudeA z - amplitudeB r * amplitudeB z) *
            (amplitudeA r * amplitudeA z + amplitudeB r * amplitudeB z)) +
        (amplitudeA r * amplitudeB z + amplitudeB r * amplitudeA z) *
          (amplitudeA r * amplitudeB z - amplitudeB r * amplitudeA z) =
        bandA (Real.cos (phi - theta)) * r - bandB (Real.cos (phi - theta)) * z := by
    calc
      _ = Real.cos (phi - theta) *
            (amplitudeA r ^ 2 * amplitudeA z ^ 2 - amplitudeB r ^ 2 * amplitudeB z ^ 2) +
          (amplitudeA r ^ 2 * amplitudeB z ^ 2 - amplitudeB r ^ 2 * amplitudeA z ^ 2) := by ring
      _ = _ := by
        rw [amplitudeA_sq r hr0, amplitudeB_sq r hr1,
          amplitudeA_sq z hz0, amplitudeB_sq z hz1]
        unfold bandA bandB
        ring
  exact_mod_cast hreal

def crossingParameter (c r : ℝ) : ℝ := bandA c * r / bandB c

theorem crossingParameter_bounds (c r : ℝ) (hc0 : 0 ≤ c) (hr0 : 0 ≤ r)
    (hcross : bandA c * r < bandB c) :
    0 < bandB c ∧ 0 ≤ crossingParameter c r ∧ crossingParameter c r < 1 := by
  have ha : 0 ≤ bandA c := by unfold bandA; linarith
  have har : 0 ≤ bandA c * r := mul_nonneg ha hr0
  have hb : 0 < bandB c := lt_of_le_of_lt har hcross
  refine ⟨hb, div_nonneg har (le_of_lt hb), ?_⟩
  exact (div_lt_one hb).mpr hcross

def canonicalLeft (c r : ℝ) : Fin 3 → ℂ :=
  if bandB c ≤ bandA c * r then directLeft r else rotatedLeft r (crossingParameter c r)

def canonicalRight (c r : ℝ) : Fin 3 → ℂ :=
  if bandB c ≤ bandA c * r then directRight r else rotatedRight r (crossingParameter c r)

theorem canonical_pair_gram (c r : ℝ) (hc0 : 0 ≤ c) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    star (canonicalLeft c r) ⬝ᵥ canonicalLeft c r = 1 ∧
    star (canonicalRight c r) ⬝ᵥ canonicalRight c r = 1 ∧
    star (canonicalLeft c r) ⬝ᵥ canonicalRight c r = (r : ℂ) := by
  by_cases h : bandB c ≤ bandA c * r
  · simpa only [canonicalLeft, canonicalRight, if_pos h] using direct_pair_gram r hr0 hr1
  · have hz := crossingParameter_bounds c r hc0 hr0 (lt_of_not_ge h)
    simpa only [canonicalLeft, canonicalRight, if_neg h] using
      rotated_pair_gram r (crossingParameter c r) hr0 hr1 hz.2.1 (le_of_lt hz.2.2)

/-- Each returned sign attains the clipped one-call overlap on actual outputs. -/
theorem canonical_raw_inner
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hc0 : 0 ≤ Real.cos (phi - theta)) (s : Bool) :
    star (rawBranch3 K theta s *ᵥ canonicalLeft (Real.cos (phi - theta)) r) ⬝ᵥ
        (rawBranch3 K phi s *ᵥ canonicalRight (Real.cos (phi - theta)) r) =
      (clippedStep (Real.cos (phi - theta)) r : ℂ) := by
  let c := Real.cos (phi - theta)
  change star (rawBranch3 K theta s *ᵥ canonicalLeft c r) ⬝ᵥ
      (rawBranch3 K phi s *ᵥ canonicalRight c r) = (clippedStep c r : ℂ)
  by_cases h : bandB c ≤ bandA c * r
  · rw [canonicalLeft, canonicalRight, if_pos h, if_pos h,
      direct_raw_inner K hK theta phi s r hr0 hr1]
    have hnonneg : 0 ≤ bandA c * r - bandB c := by linarith
    change ((bandA c * r - bandB c : ℝ) : ℂ) =
      ((max (0 : ℝ) (bandA c * r - bandB c) : ℝ) : ℂ)
    rw [max_eq_right hnonneg]
  · have hlt : bandA c * r < bandB c := lt_of_not_ge h
    have hz := crossingParameter_bounds c r hc0 hr0 hlt
    rw [canonicalLeft, canonicalRight, if_neg h, if_neg h,
      rotated_raw_inner K hK theta phi s r (crossingParameter c r)
        hr0 hr1 hz.2.1 (le_of_lt hz.2.2)]
    have hcancel : bandB c * crossingParameter c r = bandA c * r := by
      unfold crossingParameter
      simpa only [mul_comm] using div_mul_cancel₀ (bandA c * r) (ne_of_gt hz.1)
    have hnonpos : bandA c * r - bandB c ≤ 0 := by linarith
    change ((bandA c * r - bandB c * crossingParameter c r : ℝ) : ℂ) =
      ((max (0 : ℝ) (bandA c * r - bandB c) : ℝ) : ℂ)
    rw [hcancel, sub_self, max_eq_left hnonpos]

/-- The actual inputs and every sign's actual outputs are normalized pairs. -/
theorem canonical_actual_pair_data
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hc0 : 0 ≤ Real.cos (phi - theta)) :
    star (canonicalLeft (Real.cos (phi - theta)) r) ⬝ᵥ
        canonicalLeft (Real.cos (phi - theta)) r = 1 ∧
    star (canonicalRight (Real.cos (phi - theta)) r) ⬝ᵥ
        canonicalRight (Real.cos (phi - theta)) r = 1 ∧
    star (canonicalLeft (Real.cos (phi - theta)) r) ⬝ᵥ
        canonicalRight (Real.cos (phi - theta)) r = (r : ℂ) ∧
    ∀ s : Bool,
      star (rawBranch3 K theta s *ᵥ canonicalLeft (Real.cos (phi - theta)) r) ⬝ᵥ
          (rawBranch3 K theta s *ᵥ canonicalLeft (Real.cos (phi - theta)) r) = 1 ∧
      star (rawBranch3 K phi s *ᵥ canonicalRight (Real.cos (phi - theta)) r) ⬝ᵥ
          (rawBranch3 K phi s *ᵥ canonicalRight (Real.cos (phi - theta)) r) = 1 ∧
      star (rawBranch3 K theta s *ᵥ canonicalLeft (Real.cos (phi - theta)) r) ⬝ᵥ
          (rawBranch3 K phi s *ᵥ canonicalRight (Real.cos (phi - theta)) r) =
        (clippedStep (Real.cos (phi - theta)) r : ℂ) := by
  have hgram := canonical_pair_gram (Real.cos (phi - theta)) r hc0 hr0 hr1
  refine ⟨hgram.1, hgram.2.1, hgram.2.2, ?_⟩
  intro s
  refine ⟨?_, ?_, canonical_raw_inner K hK theta phi r hr0 hr1 hc0 s⟩
  · rw [raw_branch_preserves_inner K hK]
    exact hgram.1
  · rw [raw_branch_preserves_inner K hK]
    exact hgram.2.1

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceAttainment
