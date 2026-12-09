import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechEvenConstant
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliProductIncidenceNodup
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliProductEvenConstant
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Constants for site-distinct commuting Pauli interactions

The incidence estimate counts each physical site once in each interaction.
Its k-squared coefficient gives a uniform high-temperature window beta K k
at most one quarter. The original arbitrary-word constants remain available.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable def pauliProductNodupParentEvenComparisonConstant (β K : ℝ) (k : ℕ) : ℝ :=
  sechEvenComparisonConstant β K (pauliProductIncidenceNodupConstant β K k)

theorem pauliProductNodupParentEvenComparisonConstant_pos (β K : ℝ) (k : ℕ) :
    0 < pauliProductNodupParentEvenComparisonConstant β K k :=
  sechEvenComparisonConstant_pos β K _

theorem pauliProductNodupParentEvenComparisonConstant_one_le (β K : ℝ) (k : ℕ) :
    1 ≤ pauliProductNodupParentEvenComparisonConstant β K k :=
  sechEvenComparisonConstant_one_le β K _

@[simp] theorem pauliProductNodupParentEvenComparisonConstant_zero_strength (β : ℝ) (k : ℕ) :
    pauliProductNodupParentEvenComparisonConstant β 0 k = 1 := by
  simp [pauliProductNodupParentEvenComparisonConstant, pauliProductIncidenceNodupConstant]

@[simp] theorem pauliProductNodupParentEvenComparisonConstant_zero_length (β K : ℝ) :
    pauliProductNodupParentEvenComparisonConstant β K 0 = 1 := by
  simp [pauliProductNodupParentEvenComparisonConstant, pauliProductIncidenceNodupConstant]

@[simp] theorem pauliProductNodupParentEvenComparisonConstant_zero_beta (K : ℝ) (k : ℕ) :
    pauliProductNodupParentEvenComparisonConstant 0 K k = 1 := by
  simp [pauliProductNodupParentEvenComparisonConstant]

/-- The exact scalar coefficient after combining the two incident multiplier costs. -/
theorem pauliProductNodupParentEvenComparisonConstant_eq
    (β K : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    pauliProductNodupParentEvenComparisonConstant β K k =
      1 + ((k : ℝ) ^ 2 * (|β| * K) ^ 2 / 2) * Real.exp ((k : ℝ) * (|β| * K)) *
        incidentGaussianRecoveryConstant β K ^ 2 := by
  have hexp : Real.exp (|β| * K / 2) ^ 2 *
      (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2 = Real.exp ((k : ℝ) * (|β| * K)) := by
    rw [← pow_mul, ← pow_add, show 2 + (k - 1) * 2 = 2 * k by omega,
      ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [pauliProductNodupParentEvenComparisonConstant,
    sechEvenComparisonConstant_eq β K _ (pauliProductIncidenceNodupConstant_nonneg β K k)]
  unfold pauliProductIncidenceNodupConstant
  calc
    _ = 1 + ((k : ℝ) ^ 2 * (|β| * K) ^ 2 / 2) *
        (Real.exp (|β| * K / 2) ^ 2 * (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2) *
        incidentGaussianRecoveryConstant β K ^ 2 := by rw [mul_pow, sq_abs]; ring
    _ = _ := by rw [hexp]

/-- A parameter-only quadratic envelope, retaining the explicit exponential dependence. -/
theorem pauliProductNodupParentEvenComparisonConstant_le_scalarEnvelope
    (β K : ℝ) (hK : 0 ≤ K) (k : ℕ) (hk : 1 ≤ k) :
    pauliProductNodupParentEvenComparisonConstant β K k ≤
      1 + 2 * (k : ℝ) ^ 2 * (|β| * K) ^ 2 *
        Real.exp (((k : ℝ) + 2) * (|β| * K) + 3 * (|β| * K) ^ 2) := by
  rw [pauliProductNodupParentEvenComparisonConstant_eq β K k hk]
  have hrec0 : 0 ≤ incidentGaussianRecoveryConstant β K := by
    unfold incidentGaussianRecoveryConstant
    positivity
  have hs : incidentGaussianRecoveryConstant β K ^ 2 ≤
      (2 * Real.exp (|β| * K + 3 * (|β| * K) ^ 2 / 2)) ^ 2 := by
    nlinarith [incidentGaussianRecoveryConstant_le_scalarEnvelope β K hK,
      Real.exp_pos (|β| * K + 3 * (|β| * K) ^ 2 / 2)]
  calc
    _ ≤ 1 + ((k : ℝ) ^ 2 * (|β| * K) ^ 2 / 2) * Real.exp ((k : ℝ) * (|β| * K)) *
        (2 * Real.exp (|β| * K + 3 * (|β| * K) ^ 2 / 2)) ^ 2 := by
      gcongr
    _ = _ := by
      rw [mul_pow (2 : ℝ) (Real.exp (|β| * K + 3 * (|β| * K) ^ 2 / 2)) 2,
        ← Real.exp_nat_mul]
      push_cast
      rw [show ((k : ℝ) + 2) * (|β| * K) + 3 * (|β| * K) ^ 2 =
          (k : ℝ) * (|β| * K) + 2 * (|β| * K + 3 * (|β| * K) ^ 2 / 2) by ring,
        Real.exp_add]
      ring

/-- Explicit relative error in the weak-coupling regime; independent of system size. -/
noncomputable def pauliProductNodupHighTemperatureError (β K : ℝ) (k : ℕ) : ℝ :=
  2 * Real.exp 1 * (k : ℝ) ^ 2 * (|β| * K) ^ 2

theorem pauliProductNodupHighTemperatureError_nonneg (β K : ℝ) (k : ℕ) :
    0 ≤ pauliProductNodupHighTemperatureError β K k := by
  unfold pauliProductNodupHighTemperatureError
  positivity

theorem pauliProductNodupParentEvenComparisonConstant_le_highTemperature
    (β K : ℝ) (hK : 0 ≤ K) (k : ℕ) (hk : 1 ≤ k)
    (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4) :
    pauliProductNodupParentEvenComparisonConstant β K k ≤
      1 + pauliProductNodupHighTemperatureError β K k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hb0 : 0 ≤ |β| * K := mul_nonneg (abs_nonneg β) hK
  have hb : |β| * K ≤ 1 / 4 := by nlinarith
  have hb2 : (|β| * K) ^ 2 ≤ 1 / 16 := by nlinarith
  have he : ((k : ℝ) + 2) * (|β| * K) + 3 * (|β| * K) ^ 2 ≤ 1 := by
    nlinarith
  calc
    _ ≤ 1 + 2 * (k : ℝ) ^ 2 * (|β| * K) ^ 2 *
        Real.exp (((k : ℝ) + 2) * (|β| * K) + 3 * (|β| * K) ^ 2) :=
      pauliProductNodupParentEvenComparisonConstant_le_scalarEnvelope β K hK k hk
    _ ≤ 1 + 2 * (k : ℝ) ^ 2 * (|β| * K) ^ 2 * Real.exp 1 := by
      gcongr
    _ = _ := by unfold pauliProductNodupHighTemperatureError; ring

/-- The same linear temperature window gives an explicit 3/8 error. -/
theorem pauliProductNodupHighTemperatureError_le_three_eighths
    (β K : ℝ) (hK : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4) :
    pauliProductNodupHighTemperatureError β K k ≤ 3 / 8 := by
  have hb0 : 0 ≤ |β| * K := mul_nonneg (abs_nonneg β) hK
  have hkb0 : 0 ≤ |β| * K * (k : ℝ) := mul_nonneg hb0 (Nat.cast_nonneg _)
  have hs := mul_self_le_mul_self hkb0 hsmall
  have hb : (k : ℝ) ^ 2 * (|β| * K) ^ 2 ≤ 1 / 16 := by nlinarith only [hs]
  unfold pauliProductNodupHighTemperatureError
  calc
    _ ≤ 2 * 3 * (k : ℝ) ^ 2 * (|β| * K) ^ 2 := by
      gcongr
      exact Real.exp_one_lt_three.le
    _ ≤ 3 / 8 := by nlinarith

theorem pauliProductNodupParentEvenComparisonConstant_le_eleven_eighths
    (β K : ℝ) (hK : 0 ≤ K) (k : ℕ) (hk : 1 ≤ k)
    (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4) :
    pauliProductNodupParentEvenComparisonConstant β K k ≤ 11 / 8 := by
  have hc := pauliProductNodupParentEvenComparisonConstant_le_highTemperature β K hK k hk hsmall
  have he := pauliProductNodupHighTemperatureError_le_three_eighths β K hK k hsmall
  linarith

/-- The exact squared scale controlling the even-time relative deviation. -/
noncomputable def pauliProductNodupEvenRelativeError (β K : ℝ) (k : ℕ) : ℝ :=
  sechComparisonScale β K (pauliProductIncidenceNodupConstant β K k) ^ 2

theorem pauliProductNodupEvenRelativeError_nonneg (β K : ℝ) (k : ℕ) :
    0 ≤ pauliProductNodupEvenRelativeError β K k := sq_nonneg _

theorem pauliProductNodupParentEvenComparisonConstant_eq_one_add_error (β K : ℝ) (k : ℕ) :
    pauliProductNodupParentEvenComparisonConstant β K k =
      1 + pauliProductNodupEvenRelativeError β K k := rfl

@[simp] theorem pauliProductNodupEvenRelativeError_zero_strength (β : ℝ) (k : ℕ) :
    pauliProductNodupEvenRelativeError β 0 k = 0 := by
  simp [pauliProductNodupEvenRelativeError, sechComparisonScale, pauliProductIncidenceNodupConstant]

@[simp] theorem pauliProductNodupEvenRelativeError_zero_length (β K : ℝ) :
    pauliProductNodupEvenRelativeError β K 0 = 0 := by
  simp [pauliProductNodupEvenRelativeError, sechComparisonScale, pauliProductIncidenceNodupConstant]

theorem pauliProductNodupEvenRelativeError_le_highTemperature
    (β K : ℝ) (hK : 0 ≤ K) (k : ℕ) (hk : 1 ≤ k)
    (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4) :
    pauliProductNodupEvenRelativeError β K k ≤ pauliProductNodupHighTemperatureError β K k := by
  have h := pauliProductNodupParentEvenComparisonConstant_le_highTemperature β K hK k hk hsmall
  rw [pauliProductNodupParentEvenComparisonConstant_eq_one_add_error] at h
  linarith

theorem pauliProductNodupEvenRelativeError_le_three_eighths
    (β K : ℝ) (hK : 0 ≤ K) (k : ℕ) (hk : 1 ≤ k)
    (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4) :
    pauliProductNodupEvenRelativeError β K k ≤ 3 / 8 := by
  have h := pauliProductNodupParentEvenComparisonConstant_le_eleven_eighths β K hK k hk hsmall
  rw [pauliProductNodupParentEvenComparisonConstant_eq_one_add_error] at h
  linarith

/-- The new error is exactly the old arbitrary-word error divided by k when k is positive. -/
theorem pauliProductNodupEvenRelativeError_mul_length_eq (β K : ℝ) (k : ℕ) :
    (k : ℝ) * pauliProductNodupEvenRelativeError β K k =
      pauliProductEvenRelativeError β K k := by
  by_cases hk : k = 0
  · subst k
    simp
  have hk1 : 1 ≤ k := by omega
  have ho := pauliProductParentEvenComparisonConstant_eq β K k hk1
  have hn := pauliProductNodupParentEvenComparisonConstant_eq β K k hk1
  rw [pauliProductParentEvenComparisonConstant_eq_one_add_error] at ho
  rw [pauliProductNodupParentEvenComparisonConstant_eq_one_add_error] at hn
  linear_combination (k : ℝ) * hn - ho

theorem pauliProductNodupEvenRelativeError_le_original (β K : ℝ) (k : ℕ) :
    pauliProductNodupEvenRelativeError β K k ≤ pauliProductEvenRelativeError β K k := by
  by_cases hk : k = 0
  · subst k
    simp
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  rw [← pauliProductNodupEvenRelativeError_mul_length_eq]
  nlinarith [pauliProductNodupEvenRelativeError_nonneg β K k]

theorem pauliProductNodupParentEvenComparisonConstant_le_original (β K : ℝ) (k : ℕ) :
    pauliProductNodupParentEvenComparisonConstant β K k ≤
      pauliProductParentEvenComparisonConstant β K k := by
  rw [pauliProductNodupParentEvenComparisonConstant_eq_one_add_error,
    pauliProductParentEvenComparisonConstant_eq_one_add_error]
  have h := pauliProductNodupEvenRelativeError_le_original β K k
  linarith

/-- The explicit high-temperature envelope gains the same exact factor k. -/
theorem pauliProductNodupHighTemperatureError_mul_length_eq (β K : ℝ) (k : ℕ) :
    (k : ℝ) * pauliProductNodupHighTemperatureError β K k =
      pauliProductHighTemperatureError β K k := by
  unfold pauliProductNodupHighTemperatureError pauliProductHighTemperatureError
  ring

end QuantumAlgorithmResearch.GibbsParentHamiltonian
