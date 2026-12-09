import QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicityBlockConsumers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.Block
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.BlockDefs
/-!
# Independent actual-matrix consumers for the finite-multiplicity block bridge

The expected matrices and scalar error below are written out independently.
No CP/PSD assumption, eigenvalue certificate, supplied unitary, or nonempty
perpendicular space is admitted. These are named declarations so their axiom
closures remain visible to an import-time audit.

This checks the block trace-norm bridge, not the arbitrary-success-map twirl,
complete Choi normal form, or physical input-dependent unitary transport.
-/
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.TrotterFiniteMultiplicityBlockRegression

open QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity

/-- Independent literal normalized complex error matrix, including every tail coordinate. -/
def literalScalarMatrix (m : ℕ) (C e b nParam c w : ℝ) :
    Matrix (Fin 2 ⊕ Fin (m - 1)) (Fin 2 ⊕ Fin (m - 1)) ℂ :=
  (((1 + (C - 1) * w)⁻¹ : ℝ) : ℂ) •
    Matrix.fromBlocks
      !![(((C - 1) * w * (1 - w) - (m : ℝ) * e * w + b * (1 - w) : ℝ) : ℂ),
          (((c - (1 + (C - 1) * w)) * Real.sqrt (w * (1 - w)) : ℝ) : ℂ);
        star ((((c - (1 + (C - 1) * w)) * Real.sqrt (w * (1 - w)) : ℝ) : ℂ)),
          ((-((C - 1) * w * (1 - w) - (m : ℝ) * e * w + b * (1 - w)) -
            (((m : ℝ) - 1) * (e * w + nParam * (1 - w))) : ℝ) : ℂ)]
      0 0
      ((((e * w + nParam * (1 - w) : ℝ) : ℂ)) •
        (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℂ))

/-- Independent full scalar half-error expression, not an alias of `err`. -/
def literalError (m : ℕ) (C e b nParam c w : ℝ) : ℝ :=
  max (((m : ℝ) - 1) * (e * w + nParam * (1 - w)))
    (((((m : ℝ) - 1) * (e * w + nParam * (1 - w))) +
      Real.sqrt ((2 * ((C - 1) * w * (1 - w) - (m : ℝ) * e * w +
        b * (1 - w)) + ((m : ℝ) - 1) * (e * w + nParam * (1 - w))) ^ 2 +
        4 * ((c - (1 + (C - 1) * w)) ^ 2 * w * (1 - w)))) / 2) /
    (1 + (C - 1) * w)

/-- Literal 2×2 expected type. The mass is any real number, not assumed positive. -/
theorem arrow_literal_expected_type (ell mass : ℝ) (z : ℂ) :
    Matrix.traceNorm
      (!![(ell : ℂ), z; star z, ((-ell - mass : ℝ) : ℂ)] :
        Matrix (Fin 2) (Fin 2) ℂ) =
      max |mass| (Real.sqrt ((2 * ell + mass) ^ 2 + 4 * ‖z‖ ^ 2)) := by
  simpa only [Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.arrow] using Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.arrow_traceNorm ell mass z

/-- Literal unbalanced expected type: no sign of mass or tail, and no balance premise. -/
theorem normalized_literal_expected_type
    (n : ℕ) (ell mass tail q : ℝ) (z : ℂ) (hq : 0 < q) :
    Matrix.traceNorm
      (((q⁻¹ : ℝ) : ℂ) •
        (Matrix.fromBlocks
          (!![(ell : ℂ), z; star z, ((-ell - mass : ℝ) : ℂ)] :
            Matrix (Fin 2) (Fin 2) ℂ)
          0 0 ((tail : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)))) / 2 =
      (max |mass| (Real.sqrt ((2 * ell + mass) ^ 2 + 4 * ‖z‖ ^ 2)) +
        (n : ℝ) * |tail|) / (2 * q) := by
  simpa only [Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.fullBlock, Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.arrow] using
    Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.normalized_fullBlock_half_traceNorm n ell mass tail q z hq

/-- Literal balanced expected type: the tail sum identity is required explicitly. -/
theorem balanced_literal_expected_type
    (n : ℕ) (ell mass tail q : ℝ) (z : ℂ) (hq : 0 < q)
    (hmass : 0 ≤ mass) (hbalance : (n : ℝ) * tail = mass) :
    Matrix.traceNorm
      (((q⁻¹ : ℝ) : ℂ) •
        (Matrix.fromBlocks
          (!![(ell : ℂ), z; star z, ((-ell - mass : ℝ) : ℂ)] :
            Matrix (Fin 2) (Fin 2) ℂ)
          0 0 ((tail : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)))) / 2 =
      max mass ((mass +
        Real.sqrt ((2 * ell + mass) ^ 2 + 4 * ‖z‖ ^ 2)) / 2) / q := by
  simpa only [Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.fullBlock, Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.arrow, Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.errorNumerator] using
    Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.balanced_fullBlock_half_traceNorm n ell mass tail q z hq hmass hbalance

/-- Full independent scalar-to-matrix expected type, with signed coherence and no CP input. -/
theorem scalar_literal_expected_type
    (m : ℕ) (hm : 1 ≤ m) (C e b nParam c w : ℝ)
    (hQ : 0 < 1 + (C - 1) * w)
    (hR : 0 ≤ ((m : ℝ) - 1) * (e * w + nParam * (1 - w)))
    (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    Matrix.traceNorm (literalScalarMatrix m C e b nParam c w) / 2 =
      literalError m C e b nParam c w := by
  simpa only [literalScalarMatrix, literalError, scalarErrorMatrix, Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.fullBlock,
    Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.arrow, err, Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.errorNumerator, Q, L, R] using
    scalarErrorMatrix_half_traceNorm m hm C e b nParam c w hQ hR hw hw1

/-- Empty perpendicular space: an arbitrary (even negative) tail is invisible. -/
theorem zero_tail_dimension (ell tail q : ℝ) (z : ℂ) (hq : 0 < q) :
    Matrix.traceNorm (((q⁻¹ : ℝ) : ℂ) • Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.fullBlock 0 ell 0 tail z) / 2 =
      Real.sqrt ((2 * ell) ^ 2 + 4 * ‖z‖ ^ 2) / (2 * q) := by
  have h := Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.normalized_fullBlock_half_traceNorm 0 ell 0 tail q z hq
  simpa [max_eq_right (Real.sqrt_nonneg ((2 * ell) ^ 2 + 4 * ‖z‖ ^ 2))] using h

/-- Omitting balance would make the balanced conclusion false, already in dimension zero. -/
theorem balance_is_necessary :
    Matrix.traceNorm (Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.fullBlock 0 0 1 (-7) 0) / 2 = (1 / 2 : ℝ) ∧
      Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.errorNumerator 0 1 0 = 1 := by
  constructor
  · have h := Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.normalized_fullBlock_half_traceNorm 0 0 1 (-7) 1 0 (by norm_num)
    norm_num at h ⊢
    linarith
  · norm_num [Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.errorNumerator]

/-- Both upper-block eigenvalues are negative; dropping the max branch gives a wrong answer. -/
theorem both_negative_block :
    Matrix.traceNorm (Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.fullBlock 2 (-1) 2 1 0) / 2 = 2 := by
  have h := Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.normalized_fullBlock_half_traceNorm 2 (-1) 2 1 1 0 (by norm_num)
  norm_num at h
  exact h

/-- A zero block eigenvalue is legal; no strictly positive/negative spectrum is assumed. -/
theorem zero_block_eigenvalue :
    Matrix.traceNorm (Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.fullBlock 2 0 2 1 0) / 2 = 2 := by
  have h := Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.normalized_fullBlock_half_traceNorm 2 0 2 1 1 0 (by norm_num)
  norm_num at h
  exact h

private theorem sqrt_eight : Real.sqrt (8 : ℝ) = 2 * Real.sqrt 2 := by
  have h := Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) (2 : ℝ)
  norm_num at h
  exact h

/-- Non-real off-diagonal entry and genuinely nontrivial positive normalization. -/
theorem genuinely_complex_coherence :
    Matrix.traceNorm
      ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.fullBlock 2 0 2 1 Complex.I) / 2 =
      (1 + Real.sqrt 2) / 2 := by
  have hs : (1 : ℝ) ≤ Real.sqrt 2 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  calc
    _ = (max |(2 : ℝ)|
        (Real.sqrt ((2 * 0 + 2) ^ 2 + 4 * ‖(Complex.I : ℂ)‖ ^ 2)) +
        (2 : ℝ) * |(1 : ℝ)|) / (2 * 2) :=
      Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.normalized_fullBlock_half_traceNorm 2 0 2 1 2 Complex.I (by norm_num)
    _ = _ := by
      norm_num [Complex.norm_I]
      rw [sqrt_eight, max_eq_right (by linarith : (2 : ℝ) ≤ 2 * Real.sqrt 2)]
      ring

/-- Zero total tail mass does not force either diagonal error or coherence to vanish. -/
theorem zero_mass_nonzero_arrow (tail : ℝ) :
    Matrix.traceNorm (Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.fullBlock 0 1 0 tail Complex.I) / 2 = Real.sqrt 2 := by
  have h := zero_tail_dimension 1 tail 1 Complex.I (by norm_num)
  norm_num [Complex.norm_I] at h
  rw [sqrt_eight] at h
  linarith

/-- The unbalanced theorem retains negative mass; the balanced theorem must not assume this case. -/
theorem negative_mass_unbalanced :
    Matrix.traceNorm (Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.fullBlock 0 0 (-2) (-7) 0) / 2 = 1 := by
  have h := Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.normalized_fullBlock_half_traceNorm 0 0 (-2) (-7) 1 0 (by norm_num)
  norm_num at h
  exact h

/-- A symbolic positive scale is tested, rather than just setting the normalizer to one. -/
theorem positive_scaling (q : ℝ) (hq : 0 < q) :
    Matrix.traceNorm (((q⁻¹ : ℝ) : ℂ) • Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.fullBlock 2 (-1) 2 1 0) / 2 = 2 / q := by
  calc
    _ = (max |(2 : ℝ)| (Real.sqrt ((2 * (-1) + 2) ^ 2 + 4 * ‖(0 : ℂ)‖ ^ 2)) +
        (2 : ℝ) * |(1 : ℝ)|) / (2 * q) :=
      Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.normalized_fullBlock_half_traceNorm 2 (-1) 2 1 q 0 hq
    _ = _ := by norm_num; field_simp [ne_of_gt hq]; ring

/-- In the m=1 scalar model nParam is any real number; no nonnegativity premise is added. -/
theorem single_high_arbitrary_depolarization
    (C e b nParam c w : ℝ) (hQ : 0 < 1 + (C - 1) * w)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    Matrix.traceNorm (literalScalarMatrix 1 C e b nParam c w) / 2 =
      literalError 1 C e b 0 c w := by
  have h := scalar_literal_expected_type 1 (by norm_num) C e b nParam c w hQ
    (by norm_num) hw hw1
  simpa only [literalError, Nat.cast_one, sub_self, zero_mul, add_zero] using h

/-- Signed coherence is retained at every closed-interval input, without a positivity shortcut. -/
theorem signed_coherence_all_weights (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    Matrix.traceNorm (literalScalarMatrix 2 2 (1/4) (1/4) (1/4) (-3/4) w) / 2 =
      literalError 2 2 (1/4) (1/4) (1/4) (-3/4) w := by
  apply scalar_literal_expected_type 2 (by norm_num) 2 (1/4) (1/4) (1/4) (-3/4) w
  · nlinarith
  · norm_num; nlinarith
  · exact hw
  · exact hw1

/-- Actual low-endpoint matrix error, including all perpendicular mass. -/
theorem scalar_low_endpoint :
    Matrix.traceNorm (scalarErrorMatrix 2 2 (1/4) (1/4) (1/4) (-3/4) 0) / 2 =
      (1 / 2 : ℝ) := by
  have h := scalarErrorMatrix_half_traceNorm 2 (by norm_num) 2
    (1/4) (1/4) (1/4) (-3/4) 0 (by norm_num [Q])
    (by norm_num [R]) (by norm_num) (by norm_num)
  have h9 : Real.sqrt (9 : ℝ) = 3 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  have h16 : Real.sqrt (16 : ℝ) = 4 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [err, Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.errorNumerator, Q, L, R, Real.sqrt_div, h9, h16] at h ⊢
  linarith

/-- Actual high-endpoint matrix error; negative c is not rejected at a zero coherence input. -/
theorem scalar_high_endpoint :
    Matrix.traceNorm (scalarErrorMatrix 2 2 (1/4) (1/4) (1/4) (-3/4) 1) / 2 =
      (1 / 4 : ℝ) := by
  have h := scalarErrorMatrix_half_traceNorm 2 (by norm_num) 2
    (1/4) (1/4) (1/4) (-3/4) 1 (by norm_num [Q])
    (by norm_num [R]) (by norm_num) (by norm_num)
  have h9 : Real.sqrt (9 : ℝ) = 3 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  have h16 : Real.sqrt (16 : ℝ) = 4 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [err, Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.errorNumerator, Q, L, R, Real.sqrt_div, h9, h16] at h ⊢
  linarith

/-- The missing-balance corner is a strict inequality, not just different closed forms. -/
theorem no_balance_shortcut :
    Matrix.traceNorm (Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.fullBlock 0 (-1/2) 1 0 0) / 2 = (1 / 2 : ℝ) ∧
      Matrix.traceNorm (Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.fullBlock 0 (-1/2) 1 0 0) / 2 <
        Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.errorNumerator (-1/2) 1 0 := by
  have h := Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.normalized_fullBlock_half_traceNorm 0 (-1/2) 1 0 1 0 (by norm_num)
  norm_num [Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.errorNumerator] at h ⊢
  constructor <;> linarith

/-- Replacing positive normalization by mere nonzero normalization would give a wrong sign. -/
theorem positive_normalization_is_necessary :
    Matrix.traceNorm
      ((((-2 : ℝ)⁻¹ : ℝ) : ℂ) • Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.fullBlock 0 1 0 0 0) / 2 = (1 / 2 : ℝ) ∧
      Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.errorNumerator 1 0 0 / (-2) = (-1 / 2 : ℝ) := by
  have h := Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.normalized_fullBlock_half_traceNorm 0 1 0 0 1 0 (by norm_num)
  norm_num at h
  have hnorm : Matrix.traceNorm (Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.fullBlock 0 1 0 0 0) = 2 := by linarith
  constructor
  · rw [Matrix.traceNorm_smul, hnorm]
    norm_num
  · norm_num [Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.errorNumerator]

/-- Complete independent matrix-level elimination contract, not an `err` comparison.
The same leakage witness precedes all closed-interval weights. -/
theorem matrix_elimination_literal_expected_type
    (m : ℕ) (hm : 1 ≤ m) (C e b nParam c : ℝ)
    (hC : 1 ≤ C) (he : 0 ≤ e) (hb : 0 ≤ b) (hn : 0 ≤ nParam)
    (ha : 0 ≤ C - (m : ℝ) * e)
    (hd : 0 ≤ 1 - b - ((m : ℝ) - 1 / (m : ℝ)) * nParam)
    (hc : c ^ 2 ≤ (C - (m : ℝ) * e) *
      (1 - b - ((m : ℝ) - 1 / (m : ℝ)) * nParam)) :
    ∃ e' : ℝ, 0 ≤ e' ∧ e' ≤ e ∧ 0 ≤ C - (m : ℝ) * e' ∧
      c ^ 2 ≤ C - (m : ℝ) * e' ∧ ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
        Matrix.traceNorm (literalScalarMatrix m C e' 0 0 c w) / 2 ≤
          Matrix.traceNorm (literalScalarMatrix m C e b nParam c w) / 2 := by
  simpa only [literalScalarMatrix, scalarErrorMatrix, Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.fullBlock, Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.arrow, Q, L, R] using
    finite_elimination_matrix m hm C e b nParam c hC he hb hn ha hd hc

/-- The composed matrix theorem admits m=1, signed coherence and nonzero nParam=7. -/
theorem single_high_matrix_elimination :
    ∃ e' : ℝ, 0 ≤ e' ∧ e' ≤ (1/4 : ℝ) ∧ 0 ≤ 2 - (1 : ℝ) * e' ∧
      (-1/2 : ℝ) ^ 2 ≤ 2 - (1 : ℝ) * e' ∧
      ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
        Matrix.traceNorm (literalScalarMatrix 1 2 e' 0 0 (-1/2) w) / 2 ≤
          Matrix.traceNorm (literalScalarMatrix 1 2 (1/4) (1/4) 7 (-1/2) w) / 2 := by
  simpa only [Nat.cast_one] using
    matrix_elimination_literal_expected_type 1 (by norm_num) 2 (1/4) (1/4) 7 (-1/2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)

end Qatlib.Tests.TrotterFiniteMultiplicityBlockRegression
