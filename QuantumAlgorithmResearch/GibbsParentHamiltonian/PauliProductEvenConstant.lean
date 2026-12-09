import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechEvenConstant
import QuantumAlgorithmResearch.GibbsParentHamiltonian.CommutingPauliRefinedComparison
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Explicit even-time constants for the actual commuting Pauli product model

The original word-length and site-strength parameters give a dimension-free
quadratic high-temperature error. Only scalar consequences are stated here;
physical source and gap consumers are connected in their separate modules.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable def pauliProductParentEvenComparisonConstant (β K : ℝ) (k : ℕ) : ℝ :=
  sechEvenComparisonConstant β K (pauliProductIncidenceRefinedConstant β K k)

theorem pauliProductParentEvenComparisonConstant_pos (β K : ℝ) (k : ℕ) :
    0 < pauliProductParentEvenComparisonConstant β K k :=
  sechEvenComparisonConstant_pos β K _

/-- The even-time estimate removes the linear scale loss without changing the model. -/
theorem pauliProductParentEvenComparisonConstant_le_refined (β K : ℝ) (k : ℕ) :
    pauliProductParentEvenComparisonConstant β K k ≤
      pauliProductParentRefinedComparisonConstant β K k := by
  unfold pauliProductParentEvenComparisonConstant pauliProductParentRefinedComparisonConstant
  exact sechEvenComparisonConstant_le_optimized β K _

theorem pauliProductParentEvenComparisonConstant_le_legacy
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) :
    pauliProductParentEvenComparisonConstant β K k ≤
      pauliProductParentComparisonConstant β K k :=
  (pauliProductParentEvenComparisonConstant_le_refined β K k).trans
    (pauliProductParentRefinedComparisonConstant_le_legacy β K hK0 k)

theorem pauliProductParentEvenComparisonConstant_one_le (β K : ℝ) (k : ℕ) :
    1 ≤ pauliProductParentEvenComparisonConstant β K k :=
  sechEvenComparisonConstant_one_le β K _

@[simp] theorem pauliProductParentEvenComparisonConstant_zero_strength (β : ℝ) (k : ℕ) :
    pauliProductParentEvenComparisonConstant β 0 k = 1 := by
  simp [pauliProductParentEvenComparisonConstant, pauliProductIncidenceRefinedConstant]

@[simp] theorem pauliProductParentEvenComparisonConstant_zero_length (β K : ℝ) :
    pauliProductParentEvenComparisonConstant β K 0 = 1 := by
  simp [pauliProductParentEvenComparisonConstant, pauliProductIncidenceRefinedConstant]

@[simp] theorem pauliProductParentEvenComparisonConstant_zero_beta (K : ℝ) (k : ℕ) :
    pauliProductParentEvenComparisonConstant 0 K k = 1 := by
  simp [pauliProductParentEvenComparisonConstant]

/-- The exact scalar coefficient after combining the two incident multiplier costs. -/
theorem pauliProductParentEvenComparisonConstant_eq
    (β K : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    pauliProductParentEvenComparisonConstant β K k =
      1 + ((k : ℝ) ^ 3 * (|β| * K) ^ 2 / 2) * Real.exp ((k : ℝ) * (|β| * K)) *
        incidentGaussianRecoveryConstant β K ^ 2 := by
  have hexp : Real.exp (|β| * K / 2) ^ 2 *
      (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2 = Real.exp ((k : ℝ) * (|β| * K)) := by
    rw [← pow_mul, ← pow_add, show 2 + (k - 1) * 2 = 2 * k by omega,
      ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [pauliProductParentEvenComparisonConstant,
    sechEvenComparisonConstant_eq β K _ (pauliProductIncidenceRefinedConstant_nonneg β K k)]
  unfold pauliProductIncidenceRefinedConstant
  calc
    _ = 1 + ((k : ℝ) ^ 3 * (|β| * K) ^ 2 / 2) *
        (Real.exp (|β| * K / 2) ^ 2 * (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2) *
        incidentGaussianRecoveryConstant β K ^ 2 := by rw [mul_pow, sq_abs]; ring
    _ = _ := by rw [hexp]

theorem incidentGaussianRecoveryConstant_le_scalarEnvelope
    (β K : ℝ) (hK : 0 ≤ K) :
    incidentGaussianRecoveryConstant β K ≤
      2 * Real.exp (|β| * K + 3 * (|β| * K) ^ 2 / 2) := by
  have hb : 0 ≤ |β| * K := mul_nonneg (abs_nonneg β) hK
  have he : Real.exp (β ^ 2 * K ^ 2 / 2) ≤
      Real.exp (|β| * K + 3 * (|β| * K) ^ 2 / 2) := by
    apply Real.exp_le_exp.mpr
    rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg (β * K)]
  unfold incidentGaussianRecoveryConstant
  rw [show |β| * K + 3 * β ^ 2 * K ^ 2 / 2 =
      |β| * K + 3 * (|β| * K) ^ 2 / 2 by rw [mul_pow, sq_abs]; ring]
  linarith

/-- A parameter-only quadratic envelope, retaining the explicit exponential dependence. -/
theorem pauliProductParentEvenComparisonConstant_le_scalarEnvelope
    (β K : ℝ) (hK : 0 ≤ K) (k : ℕ) (hk : 1 ≤ k) :
    pauliProductParentEvenComparisonConstant β K k ≤
      1 + 2 * (k : ℝ) ^ 3 * (|β| * K) ^ 2 *
        Real.exp (((k : ℝ) + 2) * (|β| * K) + 3 * (|β| * K) ^ 2) := by
  rw [pauliProductParentEvenComparisonConstant_eq β K k hk]
  have hrec0 : 0 ≤ incidentGaussianRecoveryConstant β K := by
    unfold incidentGaussianRecoveryConstant
    positivity
  have hs : incidentGaussianRecoveryConstant β K ^ 2 ≤
      (2 * Real.exp (|β| * K + 3 * (|β| * K) ^ 2 / 2)) ^ 2 := by
    nlinarith [incidentGaussianRecoveryConstant_le_scalarEnvelope β K hK,
      Real.exp_pos (|β| * K + 3 * (|β| * K) ^ 2 / 2)]
  calc
    _ ≤ 1 + ((k : ℝ) ^ 3 * (|β| * K) ^ 2 / 2) * Real.exp ((k : ℝ) * (|β| * K)) *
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
noncomputable def pauliProductHighTemperatureError (β K : ℝ) (k : ℕ) : ℝ :=
  2 * Real.exp 1 * (k : ℝ) ^ 3 * (|β| * K) ^ 2

theorem pauliProductHighTemperatureError_nonneg (β K : ℝ) (k : ℕ) :
    0 ≤ pauliProductHighTemperatureError β K k := by
  unfold pauliProductHighTemperatureError
  positivity

theorem pauliProductParentEvenComparisonConstant_le_highTemperature
    (β K : ℝ) (hK : 0 ≤ K) (k : ℕ) (hk : 1 ≤ k)
    (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4) :
    pauliProductParentEvenComparisonConstant β K k ≤
      1 + pauliProductHighTemperatureError β K k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hb0 : 0 ≤ |β| * K := mul_nonneg (abs_nonneg β) hK
  have hb : |β| * K ≤ 1 / 4 := by nlinarith
  have hb2 : (|β| * K) ^ 2 ≤ 1 / 16 := by nlinarith
  have he : ((k : ℝ) + 2) * (|β| * K) + 3 * (|β| * K) ^ 2 ≤ 1 := by
    nlinarith
  calc
    _ ≤ 1 + 2 * (k : ℝ) ^ 3 * (|β| * K) ^ 2 *
        Real.exp (((k : ℝ) + 2) * (|β| * K) + 3 * (|β| * K) ^ 2) :=
      pauliProductParentEvenComparisonConstant_le_scalarEnvelope β K hK k hk
    _ ≤ 1 + 2 * (k : ℝ) ^ 3 * (|β| * K) ^ 2 * Real.exp 1 := by
      gcongr
    _ = _ := by unfold pauliProductHighTemperatureError; ring

/-- A stronger but elementary temperature window gives an explicit 3/8 error. -/
theorem pauliProductHighTemperatureError_le_three_eighths
    (β K : ℝ) (hK : 0 ≤ K) (k : ℕ) (hk : 1 ≤ k)
    (hsmall : |β| * K * (k : ℝ) ^ 2 ≤ 1 / 4) :
    pauliProductHighTemperatureError β K k ≤ 3 / 8 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hb0 : 0 ≤ |β| * K := mul_nonneg (abs_nonneg β) hK
  have hs := mul_self_le_mul_self (mul_nonneg hb0 (sq_nonneg (k : ℝ))) hsmall
  have hp : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hk1 (by omega)
  have hb : (k : ℝ) ^ 3 * (|β| * K) ^ 2 ≤ 1 / 16 := by
    nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg (|β| * K))]
  unfold pauliProductHighTemperatureError
  calc
    _ ≤ 2 * 3 * (k : ℝ) ^ 3 * (|β| * K) ^ 2 := by
      gcongr
      exact Real.exp_one_lt_three.le
    _ ≤ 3 / 8 := by nlinarith

theorem pauliProductParentEvenComparisonConstant_le_eleven_eighths
    (β K : ℝ) (hK : 0 ≤ K) (k : ℕ) (hk : 1 ≤ k)
    (hsmall : |β| * K * (k : ℝ) ^ 2 ≤ 1 / 4) :
    pauliProductParentEvenComparisonConstant β K k ≤ 11 / 8 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hb0 : 0 ≤ |β| * K := mul_nonneg (abs_nonneg β) hK
  have hkpow : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hweak : |β| * K * (k : ℝ) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hkpow hb0).trans hsmall
  have hc := pauliProductParentEvenComparisonConstant_le_highTemperature β K hK k hk hweak
  have he := pauliProductHighTemperatureError_le_three_eighths β K hK k hk hsmall
  linarith

/-- The exact squared scale controlling the even-time relative deviation. -/
noncomputable def pauliProductEvenRelativeError (β K : ℝ) (k : ℕ) : ℝ :=
  sechComparisonScale β K (pauliProductIncidenceRefinedConstant β K k) ^ 2

theorem pauliProductEvenRelativeError_nonneg (β K : ℝ) (k : ℕ) :
    0 ≤ pauliProductEvenRelativeError β K k := sq_nonneg _

theorem pauliProductParentEvenComparisonConstant_eq_one_add_error (β K : ℝ) (k : ℕ) :
    pauliProductParentEvenComparisonConstant β K k =
      1 + pauliProductEvenRelativeError β K k := rfl

@[simp] theorem pauliProductEvenRelativeError_zero_strength (β : ℝ) (k : ℕ) :
    pauliProductEvenRelativeError β 0 k = 0 := by
  simp [pauliProductEvenRelativeError, sechComparisonScale, pauliProductIncidenceRefinedConstant]

@[simp] theorem pauliProductEvenRelativeError_zero_length (β K : ℝ) :
    pauliProductEvenRelativeError β K 0 = 0 := by
  simp [pauliProductEvenRelativeError, sechComparisonScale, pauliProductIncidenceRefinedConstant]

theorem pauliProductEvenRelativeError_le_highTemperature
    (β K : ℝ) (hK : 0 ≤ K) (k : ℕ) (hk : 1 ≤ k)
    (hsmall : |β| * K * (k : ℝ) ≤ 1 / 4) :
    pauliProductEvenRelativeError β K k ≤ pauliProductHighTemperatureError β K k := by
  have h := pauliProductParentEvenComparisonConstant_le_highTemperature β K hK k hk hsmall
  rw [pauliProductParentEvenComparisonConstant_eq_one_add_error] at h
  linarith

theorem pauliProductEvenRelativeError_le_three_eighths
    (β K : ℝ) (hK : 0 ≤ K) (k : ℕ) (hk : 1 ≤ k)
    (hsmall : |β| * K * (k : ℝ) ^ 2 ≤ 1 / 4) :
    pauliProductEvenRelativeError β K k ≤ 3 / 8 := by
  have h := pauliProductParentEvenComparisonConstant_le_eleven_eighths β K hK k hk hsmall
  rw [pauliProductParentEvenComparisonConstant_eq_one_add_error] at h
  linarith

end QuantumAlgorithmResearch.GibbsParentHamiltonian
