import QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicityTransportConsumers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.BlockDefs
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.Transport
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.TransportDefs
set_option backward.isDefEq.respectTransparency false
/-!
# Independent directional-matrix transport consumers

All outer products, all four matrix blocks, the whole-matrix normalization,
and the expected scalar error are restated literally. The expected types take
raw sums of squared complex norms, not a supplied unitary or transport identity.
The isometry is chosen before all scalar coefficients, and the elimination
witness is chosen before both directions and every closed-interval weight.

These named declarations test the specified directional matrix family only.
They do not assert a CP/TNI superoperator twirl or complete normal form.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix
namespace Qatlib.Tests.TrotterFiniteMultiplicityTransportRegression

open QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity

/-- Independently reconstructed rectangular complex outer product. -/
def literalOuter {l m : ℕ} (u : Fin l → ℂ) (v : Fin m → ℂ) :
    Matrix (Fin l) (Fin m) ℂ := fun i j => u i * star (v j)

/-- All four directional blocks, including the perpendicular high projector. -/
def literalDirectionalBlock (l m : ℕ) (u : Fin l → ℂ) (v : Fin m → ℂ)
    (ell mass tail : ℝ) (z : ℂ) : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ :=
  Matrix.fromBlocks
    ((ell : ℂ) • literalOuter u u)
    (z • literalOuter u v)
    (star z • literalOuter v u)
    (((-ell - mass : ℝ) : ℂ) • literalOuter v v +
      (tail : ℂ) • ((1 : Matrix (Fin m) (Fin m) ℂ) - literalOuter v v))

/-- The normalized directional matrix is expanded independently of Q, L and R. -/
def literalDirectionalError (l m : ℕ) (u : Fin l → ℂ) (v : Fin m → ℂ)
    (C e b nParam c w : ℝ) : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ :=
  (((1 + (C - 1) * w)⁻¹ : ℝ) : ℂ) •
    literalDirectionalBlock l m u v
      ((C - 1) * w * (1 - w) - (m : ℝ) * e * w + b * (1 - w))
      (((m : ℝ) - 1) * (e * w + nParam * (1 - w)))
      (e * w + nParam * (1 - w))
      (((c - (1 + (C - 1) * w)) * Real.sqrt (w * (1 - w)) : ℝ) : ℂ)

/-- Full scalar error, with the perpendicular mass and both max branches. -/
def literalError (m : ℕ) (C e b nParam c w : ℝ) : ℝ :=
  max (((m : ℝ) - 1) * (e * w + nParam * (1 - w)))
    (((((m : ℝ) - 1) * (e * w + nParam * (1 - w))) +
      Real.sqrt ((2 * ((C - 1) * w * (1 - w) - (m : ℝ) * e * w +
        b * (1 - w)) + ((m : ℝ) - 1) * (e * w + nParam * (1 - w))) ^ 2 +
        4 * ((c - (1 + (C - 1) * w)) ^ 2 * w * (1 - w)))) / 2) /
    (1 + (C - 1) * w)

/-- One internally constructed frame works for every coefficient quadruple. -/
theorem one_frame_literal_expected_type
    (l n : ℕ) (u : Fin l → ℂ) (v : Fin (n + 1) → ℂ)
    (hu : (∑ i, ‖u i‖ ^ 2) = 1) (hv : (∑ j, ‖v j‖ ^ 2) = 1) :
    ∃ J : Matrix (Fin l ⊕ Fin (n + 1)) (Fin 2 ⊕ Fin n) ℂ,
      J.Isometry ∧ ∀ (ell mass tail : ℝ) (z : ℂ),
        literalDirectionalBlock l (n + 1) u v ell mass tail z =
          J * (Matrix.fromBlocks
            (!![(ell : ℂ), z; star z, ((-ell - mass : ℝ) : ℂ)] :
              Matrix (Fin 2) (Fin 2) ℂ)
            0 0 ((tail : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))) * Jᴴ :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.exists_directional_isometry l n u v hu hv

/-- Normalized literal type keeps arbitrary real mass and tail and empty high tail. -/
theorem normalized_literal_expected_type
    (l m : ℕ) (hm : 1 ≤ m) (u : Fin l → ℂ) (v : Fin m → ℂ)
    (hu : (∑ i, ‖u i‖ ^ 2) = 1) (hv : (∑ j, ‖v j‖ ^ 2) = 1)
    (ell mass tail q : ℝ) (z : ℂ) (hq : 0 < q) :
    Matrix.traceNorm
      (((q⁻¹ : ℝ) : ℂ) • literalDirectionalBlock l m u v ell mass tail z) / 2 =
      (max |mass| (Real.sqrt ((2 * ell + mass) ^ 2 + 4 * ‖z‖ ^ 2)) +
        ((m - 1 : ℕ) : ℝ) * |tail|) / (2 * q) :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.normalized_directionalBlock_half_traceNorm l m hm u v hu hv ell mass tail q z hq

/-- Balance is explicit; it is not inferred from an arbitrary free mass parameter. -/
theorem balanced_literal_expected_type
    (l m : ℕ) (hm : 1 ≤ m) (u : Fin l → ℂ) (v : Fin m → ℂ)
    (hu : (∑ i, ‖u i‖ ^ 2) = 1) (hv : (∑ j, ‖v j‖ ^ 2) = 1)
    (ell mass tail q : ℝ) (z : ℂ) (hq : 0 < q) (hmass : 0 ≤ mass)
    (hbalance : ((m - 1 : ℕ) : ℝ) * tail = mass) :
    Matrix.traceNorm
      (((q⁻¹ : ℝ) : ℂ) • literalDirectionalBlock l m u v ell mass tail z) / 2 =
      max mass ((mass + Real.sqrt ((2 * ell + mass) ^ 2 + 4 * ‖z‖ ^ 2)) / 2) / q :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.balanced_directionalBlock_half_traceNorm l m hm u v hu hv
    ell mass tail q z hq hmass hbalance

/-- Actual directional scalar matrix equals the independent full error formula. -/
theorem directional_scalar_literal_expected_type
    (l m : ℕ) (hm : 1 ≤ m) (u : Fin l → ℂ) (v : Fin m → ℂ)
    (hu : (∑ i, ‖u i‖ ^ 2) = 1) (hv : (∑ j, ‖v j‖ ^ 2) = 1)
    (C e b nParam c w : ℝ) (hQ : 0 < 1 + (C - 1) * w)
    (hR : 0 ≤ ((m : ℝ) - 1) * (e * w + nParam * (1 - w)))
    (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    Matrix.traceNorm (literalDirectionalError l m u v C e b nParam c w) / 2 =
      literalError m C e b nParam c w :=
  directionalErrorMatrix_half_traceNorm l m hm u v hu hv C e b nParam c w hQ hR hw hw1

/-- No external direction-dependent witness: one e' works before all u, v and w. -/
theorem elimination_directions_literal_expected_type
    (l m : ℕ) (hm : 1 ≤ m) (C e b nParam c : ℝ)
    (hC : 1 ≤ C) (he : 0 ≤ e) (hb : 0 ≤ b) (hn : 0 ≤ nParam)
    (ha : 0 ≤ C - (m : ℝ) * e)
    (hd : 0 ≤ 1 - b - ((m : ℝ) - 1 / (m : ℝ)) * nParam)
    (hc : c ^ 2 ≤ (C - (m : ℝ) * e) *
      (1 - b - ((m : ℝ) - 1 / (m : ℝ)) * nParam)) :
    ∃ e' : ℝ, 0 ≤ e' ∧ e' ≤ e ∧ 0 ≤ C - (m : ℝ) * e' ∧
      c ^ 2 ≤ C - (m : ℝ) * e' ∧
      ∀ (u : Fin l → ℂ) (v : Fin m → ℂ),
        (∑ i, ‖u i‖ ^ 2) = 1 → (∑ j, ‖v j‖ ^ 2) = 1 →
        ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
          Matrix.traceNorm (literalDirectionalError l m u v C e' 0 0 c w) / 2 ≤
            Matrix.traceNorm (literalDirectionalError l m u v C e b nParam c w) / 2 :=
  finite_elimination_directions l m hm C e b nParam c hC he hb hn ha hd hc

/-- Two non-basis complex coordinates, with the second coordinate purely imaginary. -/
def phaseLow : Fin 2 → ℂ :=
  ![(((Real.sqrt 2 / 2 : ℝ) : ℂ)), Complex.I * (((Real.sqrt 2 / 2 : ℝ) : ℂ))]

/-- A genuine complex direction with an additional zero coordinate. -/
def phaseHigh : Fin 3 → ℂ :=
  ![(((Real.sqrt 2 / 2 : ℝ) : ℂ)), Complex.I * (((Real.sqrt 2 / 2 : ℝ) : ℂ)), 0]

/-- A one-dimensional low basis direction with a genuinely complex phase. -/
def positivePhase : Fin 1 → ℂ := fun _ => Complex.I

/-- One-dimensional high direction with nontrivial phase. -/
def negativePhase : Fin 1 → ℂ := fun _ => -Complex.I

theorem phaseLow_normalized : (∑ i, ‖phaseLow i‖ ^ 2) = 1 := by
  norm_num [phaseLow, Fin.sum_univ_two, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem phaseHigh_normalized : (∑ i, ‖phaseHigh i‖ ^ 2) = 1 := by
  norm_num [phaseHigh, Fin.sum_univ_succ, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem positivePhase_normalized : (∑ i, ‖positivePhase i‖ ^ 2) = 1 := by
  norm_num [positivePhase, Fin.sum_univ_one]

theorem negativePhase_normalized : (∑ i, ‖negativePhase i‖ ^ 2) = 1 := by
  norm_num [negativePhase, Fin.sum_univ_one]

/-- The one-low/one-high frame does not require a nonempty perpendicular space. -/
theorem single_low_high_frame_no_tail :
    ∃ J : Matrix (Fin 1 ⊕ Fin 1) (Fin 2 ⊕ Fin 0) ℂ,
      J.Isometry ∧ ∀ (ell mass tail : ℝ) (z : ℂ),
        literalDirectionalBlock 1 1 positivePhase negativePhase ell mass tail z =
          J * Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.fullBlock 0 ell mass tail z * Jᴴ := by
  simpa only [Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.fullBlock, Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.arrow] using
    one_frame_literal_expected_type 1 0 positivePhase negativePhase
      positivePhase_normalized negativePhase_normalized

/-- Concrete non-basis directions still obtain a frame before choosing its coefficients. -/
theorem complex_frame_all_coefficients :
    ∃ J : Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 2) ℂ,
      J.Isometry ∧ ∀ (ell mass tail : ℝ) (z : ℂ),
        literalDirectionalBlock 2 3 phaseLow phaseHigh ell mass tail z =
          J * Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.fullBlock 2 ell mass tail z * Jᴴ := by
  simpa only [Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.fullBlock, Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.arrow] using
    one_frame_literal_expected_type 2 2 phaseLow phaseHigh
      phaseLow_normalized phaseHigh_normalized

/-- A zero high coordinate retains the full perpendicular population. -/
theorem zero_high_coordinate_retains_tail (ell mass tail : ℝ) (z : ℂ) :
    literalDirectionalBlock 2 3 phaseLow phaseHigh ell mass tail z
      (Sum.inr (2 : Fin 3)) (Sum.inr (2 : Fin 3)) = (tail : ℂ) := by
  simp [literalDirectionalBlock, literalOuter, phaseHigh]

/-- Extra zero low-space directions are genuine zero rows, not omitted successful mass. -/
theorem zero_low_coordinate_is_zero_row
    (l m : ℕ) (u : Fin l → ℂ) (v : Fin m → ℂ) (i : Fin l) (hui : u i = 0)
    (ell mass tail : ℝ) (z : ℂ) (j : Fin l ⊕ Fin m) :
    literalDirectionalBlock l m u v ell mass tail z (Sum.inl i) j = 0 := by
  cases j <;> simp [literalDirectionalBlock, literalOuter, hui]

/-- In high multiplicity one the empty tail needs no sign or value restriction. -/
theorem single_high_arbitrary_tail
    (l : ℕ) (u : Fin l → ℂ) (hu : (∑ i, ‖u i‖ ^ 2) = 1)
    (ell mass tail q : ℝ) (z : ℂ) (hq : 0 < q) :
    Matrix.traceNorm
      (((q⁻¹ : ℝ) : ℂ) • literalDirectionalBlock l 1 u negativePhase ell mass tail z) / 2 =
      max |mass| (Real.sqrt ((2 * ell + mass) ^ 2 + 4 * ‖z‖ ^ 2)) / (2 * q) := by
  simpa only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero] using
    normalized_literal_expected_type l 1 (by norm_num) u negativePhase hu
      negativePhase_normalized ell mass tail q z hq

/-- A common complex phase on both directions cannot affect the actual half norm. -/
theorem simultaneous_phase_does_not_change_norm
    (l m : ℕ) (hm : 1 ≤ m) (u : Fin l → ℂ) (v : Fin m → ℂ)
    (hu : (∑ i, ‖u i‖ ^ 2) = 1) (hv : (∑ j, ‖v j‖ ^ 2) = 1)
    (ell mass tail q : ℝ) (z : ℂ) (hq : 0 < q) :
    Matrix.traceNorm
      (((q⁻¹ : ℝ) : ℂ) • literalDirectionalBlock l m
        (fun i => Complex.I * u i) (fun j => Complex.I * v j) ell mass tail z) / 2 =
      Matrix.traceNorm
        (((q⁻¹ : ℝ) : ℂ) • literalDirectionalBlock l m u v ell mass tail z) / 2 := by
  have hu' : (∑ i, ‖Complex.I * u i‖ ^ 2) = 1 := by
    simpa only [norm_mul, Complex.norm_I, one_mul] using hu
  have hv' : (∑ j, ‖Complex.I * v j‖ ^ 2) = 1 := by
    simpa only [norm_mul, Complex.norm_I, one_mul] using hv
  rw [normalized_literal_expected_type l m hm _ _ hu' hv' ell mass tail q z hq,
    normalized_literal_expected_type l m hm u v hu hv ell mass tail q z hq]

private theorem sqrt_eight : Real.sqrt (8 : ℝ) = 2 * Real.sqrt 2 := by
  have h := Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) (2 : ℝ)
  norm_num at h
  exact h

/-- A 5×5 example with genuinely complex u, v and z, a zero coordinate and a zero low direction. -/
theorem complex_five_dimensional_case :
    Matrix.traceNorm
      ((((2 : ℝ)⁻¹ : ℝ) : ℂ) •
        literalDirectionalBlock 2 3 phaseLow phaseHigh 0 2 1 Complex.I) / 2 =
      (1 + Real.sqrt 2) / 2 := by
  have hs : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  calc
    _ = (max |(2 : ℝ)|
        (Real.sqrt ((2 * 0 + 2) ^ 2 + 4 * ‖(Complex.I : ℂ)‖ ^ 2)) +
        ((3 - 1 : ℕ) : ℝ) * |(1 : ℝ)|) / (2 * 2) :=
      normalized_literal_expected_type 2 3 (by norm_num) phaseLow phaseHigh
        phaseLow_normalized phaseHigh_normalized 0 2 1 2 Complex.I (by norm_num)
    _ = _ := by
      norm_num [Complex.norm_I]
      rw [sqrt_eight, max_eq_right (by linarith : (2 : ℝ) ≤ 2 * Real.sqrt 2)]
      ring

/-- Negative mass is allowed by the unbalanced norm theorem. -/
theorem single_high_negative_mass :
    Matrix.traceNorm
      (literalDirectionalBlock 2 1 phaseLow negativePhase 0 (-2) (-7) 0) / 2 = 1 := by
  have h := single_high_arbitrary_tail 2 phaseLow phaseLow_normalized
    0 (-2) (-7) 1 0 (by norm_num)
  norm_num at h ⊢
  linarith

/-- Empty high tail, zero total mass, but both diagonal and coherence error are nonzero. -/
theorem single_high_zero_mass_nonzero_arrow :
    Matrix.traceNorm
      (literalDirectionalBlock 2 1 phaseLow negativePhase 1 0 (-7) Complex.I) / 2 =
      Real.sqrt 2 := by
  have h := single_high_arbitrary_tail 2 phaseLow phaseLow_normalized
    1 0 (-7) 1 Complex.I (by norm_num)
  have hmax : max |(0 : ℝ)|
      (Real.sqrt ((2 * 1 + 0) ^ 2 + 4 * ‖(Complex.I : ℂ)‖ ^ 2)) =
      Real.sqrt ((2 * 1 + 0) ^ 2 + 4 * ‖(Complex.I : ℂ)‖ ^ 2) :=
    max_eq_right (by simpa only [abs_zero] using
      Real.sqrt_nonneg ((2 * (1 : ℝ) + 0) ^ 2 + 4 * ‖(Complex.I : ℂ)‖ ^ 2))
  rw [hmax] at h
  norm_num [Complex.norm_I] at h
  rw [sqrt_eight] at h
  linarith

/-- Free mass cannot be identified with a nonexistent perpendicular tail. -/
theorem no_balance_shortcut :
    Matrix.traceNorm
      (literalDirectionalBlock 2 1 phaseLow negativePhase (-1/2) 1 0 0) / 2 =
        (1/2 : ℝ) ∧
      Matrix.traceNorm
        (literalDirectionalBlock 2 1 phaseLow negativePhase (-1/2) 1 0 0) / 2 <
          Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.errorNumerator (-1/2) 1 0 := by
  have h := single_high_arbitrary_tail 2 phaseLow phaseLow_normalized
    (-1/2) 1 0 1 0 (by norm_num)
  norm_num [Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.errorNumerator] at h ⊢
  constructor <;> linarith

/-- The m=1 directional scalar family retains arbitrary real depolarization and signed c. -/
theorem single_high_arbitrary_depolarization
    (l : ℕ) (u : Fin l → ℂ) (hu : (∑ i, ‖u i‖ ^ 2) = 1)
    (C e b nParam c w : ℝ) (hQ : 0 < 1 + (C - 1) * w)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    Matrix.traceNorm
      (literalDirectionalError l 1 u negativePhase C e b nParam c w) / 2 =
      literalError 1 C e b 0 c w := by
  have h := directional_scalar_literal_expected_type l 1 (by norm_num) u negativePhase
    hu negativePhase_normalized C e b nParam c w hQ (by norm_num) hw hw1
  simpa only [literalError, Nat.cast_one, sub_self, zero_mul, add_zero] using h

/-- The low spectral endpoint is tested on actual non-basis complex directions. -/
theorem scalar_low_endpoint :
    Matrix.traceNorm
      (directionalErrorMatrix 2 2 phaseLow phaseLow 2 (1/4) (1/4) (1/4) (-3/4) 0) / 2 =
      (1/2 : ℝ) := by
  have h := directionalErrorMatrix_half_traceNorm 2 2 (by norm_num) phaseLow phaseLow
    phaseLow_normalized phaseLow_normalized 2 (1/4) (1/4) (1/4) (-3/4) 0
    (by norm_num [Q]) (by norm_num [R]) (by norm_num) (by norm_num)
  have h9 : Real.sqrt (9 : ℝ) = 3 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  have h16 : Real.sqrt (16 : ℝ) = 4 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [err, Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.errorNumerator, Q, L, R, Real.sqrt_div, h9, h16] at h ⊢
  linarith

/-- The high endpoint needs no nonnegative coherence assumption at its zero off-diagonal weight. -/
theorem scalar_high_endpoint :
    Matrix.traceNorm
      (directionalErrorMatrix 2 2 phaseLow phaseLow 2 (1/4) (1/4) (1/4) (-3/4) 1) / 2 =
      (1/4 : ℝ) := by
  have h := directionalErrorMatrix_half_traceNorm 2 2 (by norm_num) phaseLow phaseLow
    phaseLow_normalized phaseLow_normalized 2 (1/4) (1/4) (1/4) (-3/4) 1
    (by norm_num [Q]) (by norm_num [R]) (by norm_num) (by norm_num)
  have h9 : Real.sqrt (9 : ℝ) = 3 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  have h16 : Real.sqrt (16 : ℝ) = 4 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [err, Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.errorNumerator, Q, L, R, Real.sqrt_div, h9, h16] at h ⊢
  linarith

/-- Explicit nonzero scalar nParam=7 and c=-1/2 retain the e'-before-all-directions quantifier. -/
theorem single_high_elimination_all_directions :
    ∃ e' : ℝ, 0 ≤ e' ∧ e' ≤ (1/4 : ℝ) ∧ 0 ≤ 2 - (1 : ℝ) * e' ∧
      (-1/2 : ℝ) ^ 2 ≤ 2 - (1 : ℝ) * e' ∧
      ∀ (u : Fin 2 → ℂ) (v : Fin 1 → ℂ),
        (∑ i, ‖u i‖ ^ 2) = 1 → (∑ j, ‖v j‖ ^ 2) = 1 →
        ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
          Matrix.traceNorm (literalDirectionalError 2 1 u v 2 e' 0 0 (-1/2) w) / 2 ≤
            Matrix.traceNorm
              (literalDirectionalError 2 1 u v 2 (1/4) (1/4) 7 (-1/2) w) / 2 := by
  simpa only [Nat.cast_one] using
    elimination_directions_literal_expected_type 2 1 (by norm_num) 2 (1/4) (1/4) 7 (-1/2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)

/-- Two normalized low basis choices for the interpretation-boundary test. -/
def lowBasisZero : Fin 2 → ℂ := ![1, 0]
def lowBasisOne : Fin 2 → ℂ := ![0, 1]
def highBasis : Fin 1 → ℂ := ![1]

theorem interpretation_boundary_directions_normalized :
    (∑ i, ‖lowBasisZero i‖ ^ 2) = 1 ∧
      (∑ i, ‖lowBasisOne i‖ ^ 2) = 1 ∧
      (∑ j, ‖highBasis j‖ ^ 2) = 1 := by
  norm_num [lowBasisZero, lowBasisOne, highBasis, Fin.sum_univ_two, Fin.sum_univ_one]

/-- At w=0 the same pure high input leaves u unspecified. With b>0 the low entry
can nevertheless depend on u: transport is not a claim of one fixed CP map. -/
theorem pure_high_low_entry_counterexample :
    directionalErrorMatrix 2 1 lowBasisZero highBasis 2 0 (1/2) 0 0 0
        (Sum.inl (0 : Fin 2)) (Sum.inl (0 : Fin 2)) = (1/2 : ℂ) ∧
      directionalErrorMatrix 2 1 lowBasisOne highBasis 2 0 (1/2) 0 0 0
        (Sum.inl (0 : Fin 2)) (Sum.inl (0 : Fin 2)) = 0 := by
  constructor <;>
    norm_num [directionalErrorMatrix, Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.directionalBlock, Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.directionOuter, Q, L, R,
      lowBasisZero, lowBasisOne, highBasis]

/-- This concrete inequality prevents identifying every directional family at b>0
with one input-independent physical channel. It does not contradict norm transport. -/
theorem pure_high_direction_family_not_single_matrix :
    directionalErrorMatrix 2 1 lowBasisZero highBasis 2 0 (1/2) 0 0 0 ≠
      directionalErrorMatrix 2 1 lowBasisOne highBasis 2 0 (1/2) 0 0 0 := by
  intro h
  have hentry := congrArg
    (fun A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ =>
      A (Sum.inl (0 : Fin 2)) (Sum.inl (0 : Fin 2))) h
  rw [pure_high_low_entry_counterexample.1, pure_high_low_entry_counterexample.2] at hentry
  norm_num at hentry

end Qatlib.Tests.TrotterFiniteMultiplicityTransportRegression
