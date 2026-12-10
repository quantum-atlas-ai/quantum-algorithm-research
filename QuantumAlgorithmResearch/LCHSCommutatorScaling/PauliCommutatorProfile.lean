import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGram
import QuantumAlgorithmResearch.LCHSCommutatorScaling.ActualAmplifiedMPFProfileModel
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
/-! # Exact Pauli nested commutator profile and finite rational MPF bounds

Formalizes `mpf-route.tex` Section 5 (Proposition 5.1 and Theorem 5.2) for the
rescaled anticommuting Pauli family `H = ω • P` and `L = a • (1 - Q)`:
- exact elementary and two-step cycle commutators on `P`, `Q`, and `P * Q`;
- closed-form recurrences for the even and odd nested commutator norm sums
  `S_{2r}(z)` and `S_{2r+1}(z)`;
- the sharp quadratic dominance `D(z)^2 ≤ B(z) / 2`;
- two-sided polynomial bounds `P_m(z) ≤ Φ_m(z) ≤ c_{m,θ} P_m(z)` for the finite
  rational multiproduct profile `Φ_m(z)` on the certified disk `ρ^2 B(z) ≤ θ^2 < 1`.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Matrix commutator `[A, B] = A * B - B * A`. -/
def matComm (A B : Matrix I I ℂ) : Matrix I I ℂ := A * B - B * A

/-- The Hamiltonian generator `H = ω • P` in the Pauli commutator model. -/
def pauliHamiltonian (P : Matrix I I ℂ) (ω : ℝ) : Matrix I I ℂ :=
  (ω : ℂ) • P

/-- The dissipative generator `L = a • (1 - Q)` in the Pauli commutator model. -/
def pauliDissipator (Q : Matrix I I ℂ) (a : ℝ) : Matrix I I ℂ :=
  (a : ℂ) • (1 - Q)

/-- Squared frequency-dissipation base `B(z) = 4 (ω^2 + a^2 z^2)` (Proposition 5.1). -/
def pauliProfileBase (a ω z : ℝ) : ℝ :=
  4 * (ω ^ 2 + a ^ 2 * z ^ 2)

/-- Odd-order profile factor `D(z) = 2 a ω z (ω + a z) / (ω^2 + a^2 z^2)` (Proposition 5.1). -/
def pauliProfileOddFactor (a ω z : ℝ) : ℝ :=
  2 * a * ω * z * (ω + a * z) / (ω ^ 2 + a ^ 2 * z ^ 2)

/-- Closed-form even-order commutator norm sum `S_{2r}(z) = 4 a ω z B(z)^{r-1}` (Proposition 5.1). -/
def pauliProfileEvenCommutatorSum (a ω z : ℝ) (r : ℕ) : ℝ :=
  4 * a * ω * z * (pauliProfileBase a ω z) ^ (r - 1)

/-- Closed-form odd-order commutator norm sum `S_{2r+1}(z) = 8 a ω z (ω + a z) B(z)^{r-1}`. -/
def pauliProfileOddCommutatorSum (a ω z : ℝ) (r : ℕ) : ℝ :=
  8 * a * ω * z * (ω + a * z) * (pauliProfileBase a ω z) ^ (r - 1)

/-- The profile API agrees with the amplification model after reordering its parameters. -/
theorem pauliProfileEvenCommutatorSum_eq_model (a ω z : ℝ) (r : ℕ) :
    pauliProfileEvenCommutatorSum a ω z r = pauliEvenCommutatorSum r ω a z := rfl

/-- Odd-order sums have the same value in both independently developed models. -/
theorem pauliProfileOddCommutatorSum_eq_model (a ω z : ℝ) (r : ℕ) :
    pauliProfileOddCommutatorSum a ω z r = pauliOddCommutatorSum r ω a z := rfl

/-- Degree-`2m` positive-coefficient leading polynomial `P_m(z) = B(z)^m D(z)` (Theorem 5.2). -/
def mpfLeadingPolynomial (m : ℕ) (a ω z : ℝ) : ℝ :=
  (pauliProfileBase a ω z) ^ m * pauliProfileOddFactor a ω z

/-- Finite rational MPF profile `Φ_m(z)` (Theorem 5.2, Eq. (10)). -/
def mpfRationalProfile (m : ℕ) (a ω ρ z : ℝ) : ℝ :=
  let B := pauliProfileBase a ω z
  let D := pauliProfileOddFactor a ω z
  let tz := ρ ^ 2 * B
  B ^ m * ∑ ℓ ∈ Finset.Icc 1 m,
    ((ρ * D) ^ (ℓ - 1) * D / (Nat.factorial ℓ : ℝ)) *
      ∑ q ∈ Finset.range ℓ,
        (Nat.choose (m - 1) (ℓ - 1 - q) : ℝ) * (tz ^ q / (1 - tz) ^ (q + 1))

/-- Order-and-margin constant `c_{m,θ}` depending only on `m` and `θ` (Theorem 5.2). -/
def mpfProfileConstant (m : ℕ) (θ : ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc 1 m,
    ((θ / Real.sqrt 2) ^ (ℓ - 1) / (Nat.factorial ℓ : ℝ)) *
      ∑ q ∈ Finset.range ℓ,
        (Nat.choose (m - 1) (ℓ - 1 - q) : ℝ) * ((θ ^ 2) ^ q / (1 - θ ^ 2) ^ (q + 1))

omit [DecidableEq I] in
private theorem reverse_product_local (P Q : Matrix I I ℂ)
    (hPQ : P * Q = -(Q * P)) : Q * P = -(P * Q) := by
  rw [hPQ, neg_neg]

private theorem product_relations_local (P Q : Matrix I I ℂ)
    (hP : P * P = 1) (hQ : Q * Q = 1) (hPQ : P * Q = -(Q * P)) :
    Q * (P * Q) = -P ∧ (P * Q) * Q = P ∧
      (P * Q) * P = -Q ∧ P * (P * Q) = Q ∧
      (P * Q) * (P * Q) = -(1 : Matrix I I ℂ) := by
  have hQP := reverse_product_local P Q hPQ
  have h1 : Q * (P * Q) = -P := by
    rw [← mul_assoc, hQP, neg_mul, mul_assoc, hQ, mul_one]
  have h2 : (P * Q) * Q = P := by rw [mul_assoc, hQ, mul_one]
  have h3 : (P * Q) * P = -Q := by
    rw [mul_assoc, hQP, mul_neg, ← mul_assoc, hP, one_mul]
  have h4 : P * (P * Q) = Q := by rw [← mul_assoc, hP, one_mul]
  have h5 : (P * Q) * (P * Q) = -(1 : Matrix I I ℂ) := by
    rw [← mul_assoc, h3, neg_mul, hQ]
  exact ⟨h1, h2, h3, h4, h5⟩

omit [DecidableEq I] in
theorem matComm_smul_right (A X : Matrix I I ℂ) (c : ℂ) :
    matComm A (c • X) = c • matComm A X := by
  unfold matComm
  rw [mul_smul_comm, smul_mul_assoc, smul_sub]

/-- Proposition 5.1: exact elementary commutator table for `H = ω • P` and `L = a • (1 - Q)`. -/
theorem pauli_elementary_commutators (P Q : Matrix I I ℂ) (a ω : ℝ)
    (hP : P * P = 1) (hQ : Q * Q = 1) (hPQ : P * Q = -(Q * P)) :
    let H := pauliHamiltonian P ω
    let L := pauliDissipator Q a
    matComm H H = 0 ∧
    matComm L L = 0 ∧
    matComm H L = ((-2 * a * ω : ℝ) : ℂ) • (P * Q) ∧
    matComm L H = ((2 * a * ω : ℝ) : ℂ) • (P * Q) ∧
    matComm H (P * Q) = ((2 * ω : ℝ) : ℂ) • Q ∧
    matComm L (P * Q) = ((2 * a : ℝ) : ℂ) • P ∧
    matComm H Q = ((2 * ω : ℝ) : ℂ) • (P * Q) ∧
    matComm L Q = 0 ∧
    matComm H P = 0 ∧
    matComm L P = ((2 * a : ℝ) : ℂ) • (P * Q) := by
  obtain ⟨h1, h2, h3, h4, _⟩ := product_relations_local P Q hP hQ hPQ
  have hQP := reverse_product_local P Q hPQ
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold matComm
    exact sub_self _
  · unfold matComm
    exact sub_self _
  · unfold matComm pauliHamiltonian pauliDissipator
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, hQP]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    push_cast
    ring
  · unfold matComm pauliHamiltonian pauliDissipator
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, hQP]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    push_cast
    ring
  · unfold matComm pauliHamiltonian
    simp only [smul_mul_assoc, mul_smul_comm, h3, h4]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    push_cast
    ring
  · unfold matComm pauliDissipator
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h1, h2]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    push_cast
    ring
  · unfold matComm pauliHamiltonian
    simp only [smul_mul_assoc, mul_smul_comm, hQP]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    push_cast
    ring
  · unfold matComm pauliDissipator
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hQ]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  · unfold matComm pauliHamiltonian
    simp only [smul_mul_assoc, mul_smul_comm, hP, sub_self]
  · unfold matComm pauliDissipator
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hQP]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    push_cast
    ring

/-- Proposition 5.1: every two-step nested commutator on `P * Q` either vanishes
(mixed `H, L` steps) or multiplies `P * Q` by `4 ω^2` (two `H` steps) or `4 a^2` (two `L` steps). -/
theorem pauli_two_step_cycle_commutator (P Q : Matrix I I ℂ) (a ω : ℝ)
    (hP : P * P = 1) (hQ : Q * Q = 1) (hPQ : P * Q = -(Q * P)) :
    let H := pauliHamiltonian P ω
    let L := pauliDissipator Q a
    matComm H (matComm H (P * Q)) = ((4 * ω ^ 2 : ℝ) : ℂ) • (P * Q) ∧
    matComm L (matComm H (P * Q)) = 0 ∧
    matComm H (matComm L (P * Q)) = 0 ∧
    matComm L (matComm L (P * Q)) = ((4 * a ^ 2 : ℝ) : ℂ) • (P * Q) := by
  have helem := pauli_elementary_commutators P Q a ω hP hQ hPQ
  dsimp only at helem ⊢
  obtain ⟨_, _, _, _, hHPQ, hLPQ, hHQ, hLQ, hHP, hLP⟩ := helem
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hHPQ, matComm_smul_right, hHQ, smul_smul]
    congr 1
    push_cast
    ring
  · rw [hHPQ, matComm_smul_right, hLQ, smul_zero]
  · rw [hLPQ, matComm_smul_right, hHP, smul_zero]
  · rw [hLPQ, matComm_smul_right, hLP, smul_smul]
    congr 1
    push_cast
    ring

/-- Proposition 5.1 & Theorem 5.2: closed-form recurrences for `S_{2r}(z)`, `S_{2r+1}(z)`,
and the degree-`2r` polynomial `P_r(z)`. -/
theorem pauli_commutator_profile_recurrences (a ω z : ℝ) (r : ℕ) (hr : 1 ≤ r)
    (hω : 0 < ω) :
    pauliProfileEvenCommutatorSum a ω z (r + 1) =
      pauliProfileEvenCommutatorSum a ω z r * pauliProfileBase a ω z ∧
    pauliProfileOddCommutatorSum a ω z r =
      pauliProfileEvenCommutatorSum a ω z r * (2 * (ω + a * z)) ∧
    pauliProfileOddCommutatorSum a ω z r =
      pauliProfileOddFactor a ω z * (pauliProfileBase a ω z) ^ r ∧
    mpfLeadingPolynomial r a ω z =
      2 * (4 : ℝ) ^ r * a * ω * z * (ω + a * z) * (ω ^ 2 + a ^ 2 * z ^ 2) ^ (r - 1) := by
  have hden : 0 < ω ^ 2 + a ^ 2 * z ^ 2 := by positivity
  have hpow : (pauliProfileBase a ω z) ^ r =
      (pauliProfileBase a ω z) ^ (r - 1) * pauliProfileBase a ω z := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ]
  have hpow_inner : (ω ^ 2 + a ^ 2 * z ^ 2) ^ r =
      (ω ^ 2 + a ^ 2 * z ^ 2) ^ (r - 1) * (ω ^ 2 + a ^ 2 * z ^ 2) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold pauliProfileEvenCommutatorSum
    rw [Nat.add_sub_cancel, hpow]
    ring
  · unfold pauliProfileOddCommutatorSum pauliProfileEvenCommutatorSum
    ring
  · unfold pauliProfileOddCommutatorSum pauliProfileOddFactor
    rw [hpow]
    unfold pauliProfileBase
    field_simp [hden.ne']
    ring
  · unfold mpfLeadingPolynomial pauliProfileOddFactor pauliProfileBase
    rw [mul_pow, hpow_inner]
    field_simp [hden.ne']

/-- The odd profile factor satisfies `D(z)^2 ≤ B(z) / 2` for all real `a, ω, z` with `ω ≠ 0`. -/
theorem pauli_odd_factor_sq_le_half_base (a ω z : ℝ) (hω : 0 < ω) :
    (pauliProfileOddFactor a ω z) ^ 2 ≤ pauliProfileBase a ω z / 2 := by
  have hden : 0 < ω ^ 2 + a ^ 2 * z ^ 2 := by positivity
  unfold pauliProfileOddFactor pauliProfileBase
  rw [div_pow, div_le_div_iff₀ (pow_pos hden 2) (by norm_num : (0 : ℝ) < 2)]
  have hdiff : 4 * (ω ^ 2 + a ^ 2 * z ^ 2) * (ω ^ 2 + a ^ 2 * z ^ 2) ^ 2 -
      (2 * a * ω * z * (ω + a * z)) ^ 2 * 2 =
      4 * (ω ^ 2 - a ^ 2 * z ^ 2) ^ 2 * (ω ^ 2 + a ^ 2 * z ^ 2) +
        8 * a ^ 2 * ω ^ 2 * z ^ 2 * (ω - a * z) ^ 2 := by ring
  have hnonneg : 0 ≤ 4 * (ω ^ 2 - a ^ 2 * z ^ 2) ^ 2 * (ω ^ 2 + a ^ 2 * z ^ 2) +
      8 * a ^ 2 * ω ^ 2 * z ^ 2 * (ω - a * z) ^ 2 := by positivity
  linarith

/-- Nonnegative square-root form `D(z) ≤ √B(z) / √2` (Theorem 5.2). -/
theorem pauli_odd_factor_le_sqrt_base (a ω z : ℝ) (hω : 0 < ω) :
    pauliProfileOddFactor a ω z ≤ Real.sqrt (pauliProfileBase a ω z) / Real.sqrt 2 := by
  have hB : 0 ≤ pauliProfileBase a ω z := by
    unfold pauliProfileBase
    positivity
  have hsq := pauli_odd_factor_sq_le_half_base a ω z hω
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_div hB] at hsqrt
  exact (le_abs_self _).trans hsqrt

/-- Theorem 5.2: two-sided polynomial bounds `P_m(z) ≤ Φ_m(z) ≤ c_{m,θ} P_m(z)` on the
certified step disk `ρ^2 B(z) ≤ θ^2 < 1`. -/
theorem mpf_rational_profile_two_sided_bounds (m : ℕ) (hm : 1 ≤ m)
    (a ω z ρ θ : ℝ) (ha : 0 ≤ a) (hω : 0 < ω) (hz : 0 ≤ z)
    (hρ : 0 ≤ ρ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (htz : ρ ^ 2 * pauliProfileBase a ω z ≤ θ ^ 2) :
    mpfLeadingPolynomial m a ω z ≤ mpfRationalProfile m a ω ρ z ∧
    mpfRationalProfile m a ω ρ z ≤
      mpfProfileConstant m θ * mpfLeadingPolynomial m a ω z := by
  let B := pauliProfileBase a ω z
  let D := pauliProfileOddFactor a ω z
  let tz := ρ ^ 2 * B
  have hden : 0 < ω ^ 2 + a ^ 2 * z ^ 2 := by positivity
  have hB_pos : 0 < B := by
    dsimp [B, pauliProfileBase]
    positivity
  have hD_nonneg : 0 ≤ D := by
    dsimp [D, pauliProfileOddFactor]
    positivity
  have htz_nonneg : 0 ≤ tz := by
    dsimp [tz]
    positivity
  have hθ2_lt_one : θ ^ 2 < 1 := by
    nlinarith
  have h1_sub_θ2 : 0 < 1 - θ ^ 2 := sub_pos.mpr hθ2_lt_one
  have h1_sub_tz_ge : 1 - θ ^ 2 ≤ 1 - tz := sub_le_sub_left htz 1
  have h1_sub_tz_pos : 0 < 1 - tz := lt_of_lt_of_le h1_sub_θ2 h1_sub_tz_ge
  have h1_sub_tz_le_one : 1 - tz ≤ 1 := sub_le_self 1 htz_nonneg
  constructor
  · -- Lower bound: P_m(z) ≤ Φ_m(z) by isolating the ℓ = 1, q = 0 summand
    unfold mpfLeadingPolynomial mpfRationalProfile
    dsimp only
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hB_pos.le m)
    have h1_mem : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
    have hterm_nonneg : ∀ ℓ ∈ Finset.Icc 1 m,
        0 ≤ ((ρ * D) ^ (ℓ - 1) * D / (Nat.factorial ℓ : ℝ)) *
          ∑ q ∈ Finset.range ℓ,
            (Nat.choose (m - 1) (ℓ - 1 - q) : ℝ) * (tz ^ q / (1 - tz) ^ (q + 1)) := by
      intro ℓ _
      apply mul_nonneg
      · positivity
      · apply Finset.sum_nonneg
        intro q _
        positivity
    have hsingle := Finset.single_le_sum hterm_nonneg h1_mem
    have h1_eval :
        ((ρ * D) ^ (1 - 1) * D / (Nat.factorial 1 : ℝ)) *
          ∑ q ∈ Finset.range 1,
            (Nat.choose (m - 1) (1 - 1 - q) : ℝ) * (tz ^ q / (1 - tz) ^ (q + 1)) =
        D / (1 - tz) := by
      simp only [tsub_self, pow_zero, one_mul, Nat.factorial_one, Nat.cast_one, div_one,
        Finset.sum_range_one, Nat.choose_zero_right, zero_add, pow_one]
      ring
    rw [h1_eval] at hsingle
    have hD_le : D ≤ D / (1 - tz) := by
      rw [le_div_iff₀ h1_sub_tz_pos]
      calc
        D * (1 - tz) ≤ D * 1 := mul_le_mul_of_nonneg_left h1_sub_tz_le_one hD_nonneg
        _ = D := mul_one D
    exact hD_le.trans hsingle
  · -- Upper bound: Φ_m(z) ≤ c_{m,θ} P_m(z)
    have hρD_le : ρ * D ≤ θ / Real.sqrt 2 := by
      have hD_sqrt := pauli_odd_factor_le_sqrt_base a ω z hω
      have hρB : ρ * Real.sqrt B ≤ θ := by
        have hsq : (ρ * Real.sqrt B) ^ 2 ≤ θ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hB_pos.le]
          exact htz
        have hsqrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hθ₀] at hsqrt
      calc
        ρ * D ≤ ρ * (Real.sqrt B / Real.sqrt 2) :=
          mul_le_mul_of_nonneg_left hD_sqrt hρ
        _ = (ρ * Real.sqrt B) / Real.sqrt 2 := by ring
        _ ≤ θ / Real.sqrt 2 :=
          div_le_div_of_nonneg_right hρB (Real.sqrt_nonneg 2)
    unfold mpfRationalProfile mpfProfileConstant mpfLeadingPolynomial
    dsimp only
    rw [show (∑ ℓ ∈ Finset.Icc 1 m,
          ((θ / Real.sqrt 2) ^ (ℓ - 1) / (Nat.factorial ℓ : ℝ)) *
            ∑ q ∈ Finset.range ℓ,
              (Nat.choose (m - 1) (ℓ - 1 - q) : ℝ) * ((θ ^ 2) ^ q / (1 - θ ^ 2) ^ (q + 1))) *
        (B ^ m * D) =
      B ^ m * (D * ∑ ℓ ∈ Finset.Icc 1 m,
          ((θ / Real.sqrt 2) ^ (ℓ - 1) / (Nat.factorial ℓ : ℝ)) *
            ∑ q ∈ Finset.range ℓ,
              (Nat.choose (m - 1) (ℓ - 1 - q) : ℝ) * ((θ ^ 2) ^ q / (1 - θ ^ 2) ^ (q + 1))) by ring]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hB_pos.le m)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ℓ _
    rw [show D * (((θ / Real.sqrt 2) ^ (ℓ - 1) / (Nat.factorial ℓ : ℝ)) *
          ∑ q ∈ Finset.range ℓ,
            (Nat.choose (m - 1) (ℓ - 1 - q) : ℝ) * ((θ ^ 2) ^ q / (1 - θ ^ 2) ^ (q + 1))) =
        ((θ / Real.sqrt 2) ^ (ℓ - 1) * D / (Nat.factorial ℓ : ℝ)) *
          ∑ q ∈ Finset.range ℓ,
            (Nat.choose (m - 1) (ℓ - 1 - q) : ℝ) * ((θ ^ 2) ^ q / (1 - θ ^ 2) ^ (q + 1)) by ring]
    apply mul_le_mul
    · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hρD_le (ℓ - 1)) hD_nonneg
    · apply Finset.sum_le_sum
      intro q _
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply div_le_div₀ (by positivity)
      · exact pow_le_pow_left₀ htz_nonneg htz q
      · positivity
      · exact pow_le_pow_left₀ h1_sub_θ2.le h1_sub_tz_ge (q + 1)
    · apply Finset.sum_nonneg
      intro q _
      positivity
    · positivity

end QuantumAlgorithmResearch.LCHSCommutatorScaling
