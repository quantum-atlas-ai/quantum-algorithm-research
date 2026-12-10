module

public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!

# Standard-representation denominator boundary

This module certifies the rational arithmetic of the standard-representation
family used by the normalized Kronecker question.  For `n ≥ 4` the four
constituents of the tensor square of the standard representation of `S_n`
have dimensions `1`, `n - 1`, `n(n - 3) / 2` and `(n - 1)(n - 2) / 2`.  Their
normalized masses and the exact-recovery thresholds below are the quantities
compared with an additive tolerance.

The representation-theoretic identification of these dimensions with Kronecker
multiplicities is proved in
the research draft.
Nothing here asserts a classical algorithm, or a hardness result, for a
general triple of partitions.
-/

namespace QuantumAlgorithmResearch.NormalizedKroneckerDequantization

set_option autoImplicit false

/-- Dimension of the standard representation of `S_n`. -/
public def stdDim (n : ℕ) : ℕ := n - 1

/-- Hook-length dimension of the partition `(n - 2, 2)`. -/
public def pairDim (n : ℕ) : ℕ := n * (n - 3) / 2

/-- Hook-length dimension of the partition `(n - 2, 1, 1)`. -/
public def wedgeDim (n : ℕ) : ℕ := (n - 1) * (n - 2) / 2

/-- Normalized mass `d_λ / d_μ²` of the trivial constituent. -/
public def normalizedTrivial (n : ℕ) : ℚ :=
  1 / ((stdDim n : ℚ) * stdDim n)

/-- Normalized mass of the standard constituent. -/
public def normalizedStd (n : ℕ) : ℚ :=
  (stdDim n : ℚ) / ((stdDim n : ℚ) * stdDim n)

/-- Normalized mass of the `(n - 2, 2)` constituent. -/
public def normalizedPair (n : ℕ) : ℚ :=
  (pairDim n : ℚ) / ((stdDim n : ℚ) * stdDim n)

/-- Normalized mass of the `(n - 2, 1, 1)` constituent. -/
public def normalizedWedge (n : ℕ) : ℚ :=
  (wedgeDim n : ℚ) / ((stdDim n : ℚ) * stdDim n)

/-- Additive tolerance on `p` that puts the induced error on an integer
multiplicity strictly below `1 / 2`, namely `dOut / (2 dLeft dRight)`. -/
public def recoveryThreshold (dOut dLeft dRight : ℚ) : ℚ :=
  dOut / (2 * dLeft * dRight)

/-- Shift identity used to compare the two quadratic hook products. -/
public theorem pair_shift (n : ℕ) (hn : 3 ≤ n) :
    (n - 1) * (n - 2) = n * (n - 3) + 2 := by
  have h1 : 1 ≤ n := by omega
  have h2 : 2 ≤ n := by omega
  apply Nat.cast_injective (R := ℤ)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h1,
    Nat.cast_sub h2, Nat.cast_sub hn]
  ring

/-- Two consecutive integers have an even product. -/
public theorem two_dvd_mul_pred (m : ℕ) : 2 ∣ m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hstep : (m + 1) * m = m * (m - 1) + 2 * m := by
        cases m with
        | zero => simp
        | succ k =>
            apply Nat.cast_injective (R := ℤ)
            have hk : 1 ≤ k + 1 := by omega
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hk]
            ring
      rw [Nat.add_sub_cancel, hstep]
      exact Nat.dvd_add ih (dvd_mul_right 2 m)

/-- The product `n(n - 3)` is even for every `n ≥ 3`. -/
public theorem two_dvd_pair_product (n : ℕ) (hn : 3 ≤ n) : 2 ∣ n * (n - 3) := by
  have hw : 2 ∣ (n - 1) * (n - 2) := two_dvd_mul_pred (n - 1)
  rw [pair_shift n hn] at hw
  exact (Nat.dvd_add_left (dvd_refl 2)).mp hw

/-- `pairDim` is exactly the integer `n(n - 3) / 2`. -/
public theorem pairDim_spec (n : ℕ) (hn : 4 ≤ n) :
    2 * pairDim n = n * (n - 3) := by
  simpa [pairDim] using Nat.mul_div_cancel' (two_dvd_pair_product n (by omega))

/-- `wedgeDim` is exactly the integer `(n - 1)(n - 2) / 2`. -/
public theorem wedgeDim_spec (n : ℕ) (hn : 2 ≤ n) :
    2 * wedgeDim n = (n - 1) * (n - 2) := by
  have hsub : (n - 1) - 1 = n - 2 := by omega
  unfold wedgeDim
  rw [← hsub]
  exact Nat.mul_div_cancel' (two_dvd_mul_pred (n - 1))

/-- Twice the sum of the four constituent dimensions equals twice `(n - 1)²`. -/
public theorem doubled_constituent_polynomial (n : ℕ) (hn : 4 ≤ n) :
    2 + 2 * (n - 1) + n * (n - 3) + (n - 1) * (n - 2) =
      2 * ((n - 1) * (n - 1)) := by
  have h1 : 1 ≤ n := by omega
  have h2 : 2 ≤ n := by omega
  have h3 : 3 ≤ n := by omega
  apply Nat.cast_injective (R := ℤ)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h1,
    Nat.cast_sub h2, Nat.cast_sub h3]
  ring

/-- The four constituent dimensions add up to the square of the standard dimension. -/
public theorem constituent_dim_sum (n : ℕ) (hn : 4 ≤ n) :
    1 + stdDim n + pairDim n + wedgeDim n = stdDim n * stdDim n := by
  have hp := pairDim_spec n hn
  have hw := wedgeDim_spec n (by omega)
  have hpoly := doubled_constituent_polynomial n hn
  have hmul :
      2 * (1 + (n - 1) + pairDim n + wedgeDim n) =
        2 + 2 * (n - 1) + 2 * pairDim n + 2 * wedgeDim n := by
    calc
      2 * (1 + (n - 1) + pairDim n + wedgeDim n)
          = 2 * (1 + (n - 1) + pairDim n) + 2 * wedgeDim n := by
            rw [Nat.mul_add]
      _ = 2 * (1 + (n - 1)) + 2 * pairDim n + 2 * wedgeDim n := by
            rw [Nat.mul_add]
      _ = 2 * 1 + 2 * (n - 1) + 2 * pairDim n + 2 * wedgeDim n := by
            rw [Nat.mul_add]
      _ = 2 + 2 * (n - 1) + 2 * pairDim n + 2 * wedgeDim n := by
            rw [Nat.mul_one]
  rw [hp, hw] at hmul
  have hmul' :
      2 * (1 + stdDim n + pairDim n + wedgeDim n) =
        2 * (stdDim n * stdDim n) := by
    unfold stdDim
    exact hmul.trans hpoly
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul'

/-- Closed form of the wedge normalized mass. -/
public theorem normalizedWedge_formula (n : ℕ) (hn : 4 ≤ n) :
    normalizedWedge n = ((n - 2 : ℕ) : ℚ) / (2 * ((n - 1 : ℕ) : ℚ)) := by
  unfold normalizedWedge stdDim wedgeDim
  have hsub : (n - 1) - 1 = n - 2 := by omega
  rw [← hsub]
  rw [Nat.cast_div (two_dvd_mul_pred (n - 1)) (by norm_num : ((2 : ℕ) : ℚ) ≠ 0)]
  rw [hsub]
  have hden : ((n - 1 : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (show n - 1 ≠ 0 by omega)
  field_simp [hden]
  simp [Nat.cast_mul]
  ac_rfl

/-- The trivial normalized mass is `1 / (n - 1)²`. -/
public theorem normalizedTrivial_formula (n : ℕ) (hn : 2 ≤ n) :
    normalizedTrivial n = 1 / (((n - 1 : ℕ) : ℚ) * ((n - 1 : ℕ) : ℚ)) := by
  have _hn1 : 1 ≤ n := by omega
  simp [normalizedTrivial, stdDim]

/-- For `n ≥ 4` the trivial mass is at most `1 / 9`. -/
public theorem normalizedTrivial_le_one_ninth (n : ℕ) (hn : 4 ≤ n) :
    normalizedTrivial n ≤ (1 : ℚ) / 9 := by
  rw [normalizedTrivial_formula n (by omega)]
  have hsq : (9 : ℚ) ≤ ((n - 1 : ℕ) : ℚ) * ((n - 1 : ℕ) : ℚ) := by
    have ha : 3 ≤ n - 1 := by omega
    exact_mod_cast Nat.mul_le_mul ha ha
  have hpos : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) * ((n - 1 : ℕ) : ℚ) := by
    have : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < n - 1 by omega)
    positivity
  rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℚ) < 9)]
  simpa using hsq

/-- For `n ≥ 4` the wedge mass is at least `1 / 3`, with equality at `n = 4`. -/
public theorem normalizedWedge_ge_one_third (n : ℕ) (hn : 4 ≤ n) :
    (1 : ℚ) / 3 ≤ normalizedWedge n := by
  rw [normalizedWedge_formula n hn]
  have hden : (0 : ℚ) < 2 * ((n - 1 : ℕ) : ℚ) := by
    have : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < n - 1 by omega)
    positivity
  rw [le_div_iff₀ hden]
  have hcross : (2 : ℚ) * ((n - 1 : ℕ) : ℚ) ≤ ((n - 2 : ℕ) : ℚ) * 3 := by
    exact_mod_cast (show 2 * (n - 1) ≤ (n - 2) * 3 by omega)
  have hrew :
      (1 : ℚ) / 3 * (2 * ((n - 1 : ℕ) : ℚ)) =
        (2 * ((n - 1 : ℕ) : ℚ)) / 3 := by ring
  rw [hrew, div_le_iff₀ (by norm_num : (0 : ℚ) < 3)]
  exact hcross

/-- The wedge mass stays strictly below `1 / 2`. -/
public theorem normalizedWedge_lt_one_half (n : ℕ) (hn : 4 ≤ n) :
    normalizedWedge n < (1 : ℚ) / 2 := by
  rw [normalizedWedge_formula n hn]
  have hden : (0 : ℚ) < 2 * ((n - 1 : ℕ) : ℚ) := by
    have : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < n - 1 by omega)
    positivity
  rw [div_lt_iff₀ hden]
  have hrew : (1 / 2 : ℚ) * (2 * ((n - 1 : ℕ) : ℚ)) = ((n - 1 : ℕ) : ℚ) := by ring
  rw [hrew]
  exact_mod_cast (show n - 2 < n - 1 by omega)

/-- Zero is a legal additive estimate of the trivial mass once the tolerance
reaches `1 / 9`, and it is illegal for the wedge mass while the tolerance stays
below `1 / 3`. -/
public theorem zeroEstimator_splits_family (n : ℕ) (hn : 4 ≤ n) :
    normalizedTrivial n ≤ (1 : ℚ) / 9 ∧
      (1 : ℚ) / 3 ≤ normalizedWedge n ∧
      normalizedWedge n < (1 : ℚ) / 2 ∧
      normalizedTrivial n < normalizedWedge n := by
  refine ⟨normalizedTrivial_le_one_ninth n hn, normalizedWedge_ge_one_third n hn,
    normalizedWedge_lt_one_half n hn, ?_⟩
  have hlt : normalizedTrivial n ≤ (1 : ℚ) / 9 := normalizedTrivial_le_one_ninth n hn
  have hgt : (1 : ℚ) / 3 ≤ normalizedWedge n := normalizedWedge_ge_one_third n hn
  have hninth : (1 : ℚ) / 9 < (1 : ℚ) / 3 := by norm_num
  exact lt_of_le_of_lt hlt (lt_of_lt_of_le hninth hgt)

/-- The four normalized masses sum to one. -/
public theorem normalizedFamily_sums_to_one (n : ℕ) (hn : 4 ≤ n) :
    normalizedTrivial n + normalizedStd n + normalizedPair n + normalizedWedge n = 1 := by
  have hsum := constituent_dim_sum n hn
  have hpos : (0 : ℚ) < (stdDim n : ℚ) := by
    exact_mod_cast (show 0 < stdDim n by unfold stdDim; omega)
  unfold normalizedTrivial normalizedStd normalizedPair normalizedWedge
  set s : ℚ := (stdDim n : ℚ)
  set p : ℚ := (pairDim n : ℚ)
  set w : ℚ := (wedgeDim n : ℚ)
  have hD : s * s ≠ 0 := mul_ne_zero hpos.ne' hpos.ne'
  have hcast :
      ((1 + stdDim n + pairDim n + wedgeDim n : ℕ) : ℚ) = (1 : ℚ) + s + p + w := by
    simp [s, p, w, Nat.cast_add]
  have hnum : (1 : ℚ) + s + p + w = s * s := by
    rw [← hcast]
    have hs : ((stdDim n * stdDim n : ℕ) : ℚ) = s * s := by
      simp [s]
    rw [← hs]
    exact_mod_cast hsum
  calc
    (1 : ℚ) / (s * s) + s / (s * s) + p / (s * s) + w / (s * s)
        = ((1 : ℚ) + s + p + w) / (s * s) := by
          rw [← add_div, ← add_div, ← add_div]
    _ = (s * s) / (s * s) := by rw [hnum]
    _ = 1 := div_self hD

/-- Sampling the trivial constituent against two standard inputs multiplies an
additive error on `p` by exactly `(n - 1)²`. -/
public theorem trivial_output_denominator (n : ℕ) (hn : 2 ≤ n) :
    (stdDim n : ℚ) * stdDim n / 1 = ((n - 1 : ℕ) : ℚ) ^ 2 := by
  have _hn1 : 1 ≤ n := by omega
  unfold stdDim
  simp [pow_two]

/-- Fixing the trivial constituent as the sampled output at `n = 6` gives
error amplification `25`, above the smallest constituent dimension `1`. -/
public theorem reordering_bound_fails_at_six :
    (stdDim 6 : ℚ) * stdDim 6 / 1 = 25 ∧ (1 : ℚ) < (stdDim 6 : ℚ) * stdDim 6 / 1 := by
  unfold stdDim
  norm_num

/-- Exact-recovery threshold of the trivial constituent. -/
public theorem trivialRecovery_formula (n : ℕ) (hn : 2 ≤ n) :
    recoveryThreshold 1 (stdDim n) (stdDim n) =
      1 / (2 * ((n - 1 : ℕ) : ℚ) * ((n - 1 : ℕ) : ℚ)) := by
  have _hn1 : 1 ≤ n := by omega
  unfold recoveryThreshold stdDim
  rfl

/-- Every constituent dimension in the family is at least `1`. -/
public theorem constituent_dims_ge_one (n : ℕ) (hn : 4 ≤ n) :
    1 ≤ stdDim n ∧ 1 ≤ pairDim n ∧ 1 ≤ wedgeDim n := by
  refine ⟨?_, ?_, ?_⟩
  · unfold stdDim
    omega
  · have hprod : 2 ≤ n * (n - 3) := by
      have hmul : 4 * 1 ≤ n * (n - 3) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hspec := pairDim_spec n hn
    have : 2 ≤ 2 * pairDim n := by simpa [hspec] using hprod
    exact Nat.le_of_mul_le_mul_left this (by decide : 0 < 2)
  · have hprod : 2 ≤ (n - 1) * (n - 2) := by
      have hmul : 3 * 2 ≤ (n - 1) * (n - 2) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hspec := wedgeDim_spec n (by omega)
    have : 2 ≤ 2 * wedgeDim n := by simpa [hspec] using hprod
    exact Nat.le_of_mul_le_mul_left this (by decide : 0 < 2)

/-- The trivial constituent has the smallest exact-recovery threshold of the four. -/
public theorem trivialRecovery_is_smallest (n : ℕ) (hn : 4 ≤ n) :
    recoveryThreshold 1 (stdDim n) (stdDim n)
        ≤ recoveryThreshold (stdDim n) (stdDim n) (stdDim n) ∧
      recoveryThreshold 1 (stdDim n) (stdDim n)
        ≤ recoveryThreshold (pairDim n) (stdDim n) (stdDim n) ∧
      recoveryThreshold 1 (stdDim n) (stdDim n)
        ≤ recoveryThreshold (wedgeDim n) (stdDim n) (stdDim n) := by
  obtain ⟨hs, hp, hw⟩ := constituent_dims_ge_one n hn
  have hD : (0 : ℚ) < 2 * (stdDim n : ℚ) * (stdDim n : ℚ) := by
    have hstd : (0 : ℚ) < (stdDim n : ℚ) := by exact_mod_cast (show 0 < stdDim n by omega)
    positivity
  unfold recoveryThreshold
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff_of_pos_right hD]
    exact_mod_cast hs
  · rw [div_le_div_iff_of_pos_right hD]
    exact_mod_cast hp
  · rw [div_le_div_iff_of_pos_right hD]
    exact_mod_cast hw

/-- The wedge exact-recovery threshold is at least the constant `1 / 6`. -/
public theorem wedgeRecovery_ge_one_sixth (n : ℕ) (hn : 4 ≤ n) :
    (1 : ℚ) / 6 ≤ recoveryThreshold (wedgeDim n) (stdDim n) (stdDim n) := by
  have hpos : (0 : ℚ) < (stdDim n : ℚ) := by
    exact_mod_cast (show 0 < stdDim n by unfold stdDim; omega)
  unfold recoveryThreshold
  have hhalf :
      (wedgeDim n : ℚ) / (2 * (stdDim n : ℚ) * stdDim n) =
        normalizedWedge n / 2 := by
    unfold normalizedWedge
    field_simp [hpos.ne']
  rw [hhalf, le_div_iff₀ (by norm_num : (0 : ℚ) < 2)]
  have hscale : (1 : ℚ) / 6 * 2 = 1 / 3 := by norm_num
  rw [hscale]
  exact normalizedWedge_ge_one_third n hn

/-- Counting mass of the falling factorial of the number of fixed points. -/
public theorem fallingFixedPointMass (n k : ℕ) (hk : k ≤ n) :
    n.choose k * k.factorial * (n - k).factorial = n.factorial :=
  Nat.choose_mul_factorial_mul_factorial hk

/-- Counting mass of the number of 2-cycles: `∑_σ T(σ) = n! / 2`. -/
public theorem transpositionCycleMass (n : ℕ) (hn : 2 ≤ n) :
    2 * (n.choose 2 * (n - 2).factorial) = n.factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := n) (k := 2) hn
  rw [Nat.factorial_two] at h
  have hcomm :
      2 * (n.choose 2 * (n - 2).factorial) =
        n.choose 2 * 2 * (n - 2).factorial := by
    rw [Nat.mul_left_comm, Nat.mul_assoc]
  exact hcomm.trans h

/-- Counting mass of ordered pairs of disjoint 2-cycles. -/
public theorem orderedDisjointTranspositionMass (n : ℕ) (hn : 4 ≤ n) :
    4 * (n.choose 2 * (n - 2).choose 2 * (n - 4).factorial) = n.factorial := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (n := n) (k := 2) (by omega)
  have h2 :=
    Nat.choose_mul_factorial_mul_factorial (n := n - 2) (k := 2) (by omega)
  rw [Nat.factorial_two] at h1 h2
  rw [← h2] at h1
  have hcomm :
      n.choose 2 * 2 * ((n - 2).choose 2 * 2 * (n - 4).factorial) =
        4 * (n.choose 2 * (n - 2).choose 2 * (n - 4).factorial) := by
    have hfour : 4 = 2 * 2 := by decide
    rw [hfour]
    ac_rfl
  exact hcomm.symm.trans h1

/-- Power moments follow from the stable falling-factorial moments `E[X^{\underline k}] = 1`. -/
public theorem powerMoments_from_falling
    (ex1 ex2 ex3 ex4 : ℚ) (h1 : ex1 = 1) (h2 : ex2 = 1) (h3 : ex3 = 1) (h4 : ex4 = 1) :
    ex1 = 1 ∧ ex2 + ex1 = 2 ∧ ex3 + 3 * ex2 + ex1 = 5 ∧
      ex4 + 6 * ex3 + 7 * ex2 + ex1 = 15 := by
  rw [h1, h2, h3, h4]
  norm_num

/-- The second moment of the number of 2-cycles is `3 / 4` once `E[T] = 1 / 2`
and `E[T(T - 1)] = 1 / 4`. -/
public theorem transpositionSecondMoment (eT eTfall : ℚ) (hT : eT = 1 / 2) (hFall : eTfall = 1 / 4) :
    eTfall + eT = 3 / 4 := by
  rw [hT, hFall]
  norm_num

/-- Substituting the stable moments makes the trivial multiplicity equal to `1`. -/
public theorem trivialMultiplicity_under_stable_moments (eX eX2 : ℚ) (hX : eX = 1) (hX2 : eX2 = 2) :
    eX2 - 2 * eX + 1 = 1 := by
  rw [hX, hX2]
  norm_num

/-- Substituting the stable moments makes the standard multiplicity equal to `1`. -/
public theorem standardMultiplicity_under_stable_moments
    (eX eX2 eX3 : ℚ) (hX : eX = 1) (hX2 : eX2 = 2) (hX3 : eX3 = 5) :
    eX3 - 3 * eX2 + 3 * eX - 1 = 1 := by
  rw [hX, hX2, hX3]
  norm_num

/-- Substituting the stable moments makes the squared wedge class function have mass `1`. -/
public theorem wedgeNorm_under_stable_moments
    (eX eX2 eX3 eX4 eT eTX eTX2 eT2 : ℚ)
    (hX : eX = 1) (hX2 : eX2 = 2) (hX3 : eX3 = 5) (hX4 : eX4 = 15)
    (hT : eT = 1 / 2) (hTX : eTX = 1 / 2) (hTX2 : eTX2 = 1) (hT2 : eT2 = 3 / 4) :
    (1 / 4) * (eX4 - 6 * eX3 + 13 * eX2 - 12 * eX + 4) -
        (eTX2 - 3 * eTX + 2 * eT) + eT2 = 1 := by
  rw [hX, hX2, hX3, hX4, hT, hTX, hTX2, hT2]
  norm_num

/-- Substituting the stable moments makes the symmetric-square second moment equal to `3`. -/
public theorem symmetricSquareNorm_under_stable_moments
    (eX2sq eTx2 eT2 : ℚ) (hX : eX2sq = 7) (hT : eTx2 = 1 / 2) (hT2 : eT2 = 3 / 4) :
    eX2sq / 4 + eTx2 + eT2 = 3 := by
  rw [hX, hT, hT2]
  norm_num

end QuantumAlgorithmResearch.NormalizedKroneckerDequantization
