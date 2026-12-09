module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralFloorModel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentGram

@[expose] public section

open Qatlib.Concepts.OrderedOracle.TiSdpBridge

/-! Algebraic interfaces for the Hermitian profile determined by the input.
The paired representation includes complex coefficients and the DC term once.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators ComplexOrder

/-- Absolute mass counts each nonzero frequency and its conjugate. -/
def hermitianProfileMass {m : ℕ} (a : Fin (m + 1) → ℂ) : ℝ :=
  ∑ i, if i.val = 0 then ‖a i‖ else 2 * ‖a i‖

/-- The existing integer-window convention has the expected paired form. -/
theorem complex_laurent_pair_eval {m : ℕ} (a : Fin (m + 1) → ℂ) (z : ℂ) :
    complexLaurentEval a z = ∑ i : Fin (m + 1), if i.val = 0 then a i
      else a i * z ^ (i.val : ℤ) + star (a i) * z ^ (-(i.val : ℤ)) := by
  classical
  unfold complexLaurentEval
  rw [sum_laurent_window]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi
    subst i
    simp [complexLaurentCoefficient]
  · rw [if_neg hi, if_neg hi, complexLaurentCoefficient_nat]
    have hn : complexLaurentCoefficient a (-(i.val : ℤ)) = star (a i) := by
      simp only [complexLaurentCoefficient, Int.natAbs_neg, Int.natAbs_natCast,
        dif_pos i.isLt]
      rw [if_pos (by omega : -(i.val : ℤ) < 0)]
    rw [hn]

/-- Actual finite evaluations commute with coefficient subtraction. -/
theorem complex_laurent_sub {m : ℕ} (a b : Fin (m + 1) → ℂ) (z : ℂ) :
    complexLaurentEval (fun i => a i - b i) z =
      complexLaurentEval a z - complexLaurentEval b z := by
  simp_rw [complex_laurent_pair_eval]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val = 0
  · simp [hi]
  · simp only [if_neg hi, star_sub]
    ring

/-- Division by a real input-derived budget preserves Hermitian symmetry. -/
theorem complex_laurent_div_real {m : ℕ} (a : Fin (m + 1) → ℂ)
    (M : ℝ) (z : ℂ) :
    complexLaurentEval (fun i => a i / (M : ℂ)) z =
      complexLaurentEval a z / (M : ℂ) := by
  simp_rw [complex_laurent_pair_eval]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val = 0
  · simp [hi]
  · simp [hi]
    ring

/-- DC is present once, on every argument including zero. -/
theorem complex_laurent_dc {m : ℕ} (c z : ℂ) :
    complexLaurentEval (fun i : Fin (m + 1) => if i.val = 0 then c else 0) z = c := by
  classical
  rw [complex_laurent_pair_eval]
  calc
    _ = ∑ i : Fin (m + 1), if i = 0 then c else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = 0
      · subst i; simp
      · have hv : i.val ≠ 0 := by
          intro hv; apply hi; exact Fin.ext hv
        simp [hi, hv]
    _ = c := by simp

/-- The finite coefficient budget is positive for arbitrary input. -/
theorem general_floor_scale_two_le {d : ℕ} (p : Fin (d + 1) → ℂ) :
    2 ≤ generalFloorScale p := by
  unfold generalFloorScale
  nlinarith [sq_nonneg (∑ i, (|(p i).re| + |(p i).im|))]

/-- The profile is the normalized floored defect of the original input. -/
theorem general_floor_profile_circle {d : ℕ} (p : Fin (d + 1) → ℂ) (η : ℝ)
    (z : ℂ) (hz : ‖z‖ = 1) :
    complexLaurentEval (generalFloorProfile p η) z =
      (((1 + η - ‖(generalFloorInput p).eval z‖ ^ 2) / generalFloorScale p : ℝ) : ℂ) := by
  unfold generalFloorProfile
  rw [complex_laurent_div_real, complex_laurent_sub, complex_laurent_dc,
    complexLaurentEval_genTrace _ (gramOuter_posSemidef p).isHermitian,
    matrixLaurent_outer_eq_abs_sq p hz]
  simp only [generalFloorInput, laurentCoefficientPolynomial_eval]
  push_cast
  rfl

/-- The actual DC coefficient of the profile is real. -/
theorem general_floor_profile_dc_real {d : ℕ} (p : Fin (d + 1) → ℂ) (η : ℝ) :
    (generalFloorProfile p η 0).im = 0 := by
  simp [generalFloorProfile, genTrace_zero, gramOuter_trace, Complex.div_ofReal]

/-- On the circle the true finite profile is bounded by its absolute mass. -/
theorem hermitian_profile_circle_norm {m : ℕ} (a : Fin (m + 1) → ℂ)
    (z : ℂ) (hz : ‖z‖ = 1) : ‖complexLaurentEval a z‖ ≤ hermitianProfileMass a := by
  classical
  rw [complex_laurent_pair_eval]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i.val = 0
  · simp only [hi, if_true, le_refl]
  · simp only [hi, if_false]
    apply (norm_add_le _ _).trans
    simp [hz, two_mul]

/-- The valid input promise gives a derived positive floor gap and circle
upper bound. Neither the gap nor a factor is an input certificate. -/
theorem general_floor_profile_bounds {d : ℕ} (p : Fin (d + 1) → ℂ) (η : ℝ)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) :
    let M := generalFloorScale p
    0 < η / M ∧ η / M ≤ 1 ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      η / M ≤ (complexLaurentEval (generalFloorProfile p η) z).re ∧
      (complexLaurentEval (generalFloorProfile p η) z).re ≤ 1) := by
  dsimp only
  have hM2 := general_floor_scale_two_le p
  have hM : 0 < generalFloorScale p := by linarith
  refine ⟨div_pos hη hM, (div_le_one hM).mpr (by linarith), ?_⟩
  intro z hz
  rw [general_floor_profile_circle p η z hz, Complex.ofReal_re]
  have hn := hP z hz
  have hn0 := norm_nonneg ((generalFloorInput p).eval z)
  have hsq : ‖(generalFloorInput p).eval z‖ ^ 2 ≤ 1 := by nlinarith
  constructor
  · exact (div_le_div_iff_of_pos_right hM).mpr (by linarith)
  · exact (div_le_one hM).mpr (by nlinarith [sq_nonneg ‖(generalFloorInput p).eval z‖])

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
