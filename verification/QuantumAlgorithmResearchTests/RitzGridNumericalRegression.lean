import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NumericalStability
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerAngle
set_option backward.isDefEq.respectTransparency false
open QuantumAlgorithmResearch.RitzQuantumAccess
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- Full frozen types from the canonical statement.
example (N : ℕ) [NeZero N] (k l : Fin N) (hne : (k,l) ≠ (0,0))
    (u v η : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hη : 0 ≤ η)
    (hsmall : η ≤ 1 / (N : ℝ)^2)
    (huerr : |u - 3*(1-(q1AliasCos N k)^2)/(1+2*(q1AliasCos N k)^2)| ≤ η)
    (hverr : |v - 3*(1-(q1AliasCos N l)^2)/(1+2*(q1AliasCos N l)^2)| ≤ η) :
    let t₁ := 3*(1-(q1AliasCos N k)^2)/(1+2*(q1AliasCos N k)^2)
    let t₂ := 3*(1-(q1AliasCos N l)^2)/(1+2*(q1AliasCos N l)^2)
    let T := t₁+t₂
    2/(N : ℝ)^2 ≤ u+v ∧
      |t₁/T-u/(u+v)| ≤ (3/4 : ℝ)*(N : ℝ)^2*η ∧
      |t₂/T-v/(u+v)| ≤ (3/4 : ℝ)*(N : ℝ)^2*η := q1_frequency_coarse_ratio_stability
  N k l hne u v η hu hv hη hsmall huerr hverr

example (r : GaussianLogFraction) (N k a : ℕ) :
    (q1AngleScan r N k a).numerator = r.numerator*(k : ℤ) ∧
    (q1AngleScan r N k a).denominator = (r.denominator : ℤ)*(N : ℤ) ∧
    (q1AngleScan r N k a).quotient =
      ((2 : ℤ)^a*(r.numerator*(k : ℤ))) /
        ((((r.denominator : ℤ)*(N : ℤ)).natAbs : ℕ) : ℤ) := q1_angle_scan_value r N k a

example (N : ℕ) [NeZero N] (k : Fin N) (a p : ℕ) :
    0 < (q1AngleScan (gaussianIntegerPi p) N k.val a).denominator := q1_angle_scan_positive_denominator
  N k a p

example (N : ℕ) [NeZero N] (k : Fin N) (a p : ℕ) :
    (q1AngleScan (gaussianIntegerPi p) N k.val a).coreCharge ≤
      192*(a+32*(p+8)^2+2*N.size+8)^2 := q1_angle_scan_core_charge
  N k a p

example (N : ℕ) [NeZero N] (k : Fin N) (a p : ℕ) :
    let r := q1AngleScan (gaussianIntegerPi p) N k.val a
    let W := 16*(p+8)^2+N.size
    r.numerator.natAbs.size ≤ W ∧ r.denominator.natAbs.size ≤ W ∧
      r.quotient.natAbs.size ≤ a+W+1 := q1_angle_scan_words
  N k a p

example (N : ℕ) [NeZero N] (k : Fin N) (a p : ℕ) :
    |((q1AngleScan (gaussianIntegerPi p) N k.val a).quotient : ℝ)/(2 : ℝ)^a-
      Real.pi*(k.val : ℝ)/(N : ℝ)| ≤
      1/(2 : ℝ)^a+1/(2 : ℝ)^(p+2) := q1_angle_scan_error
  N k a p

example (N : ℕ) [NeZero N] (a p : ℕ) :
    (q1AngleScan (gaussianIntegerPi p) N 0 a).quotient = 0 := q1_angle_scan_zero N a p

example (N : ℕ) [NeZero N] (k : Fin N) (a p b : ℕ) :
    |(q1AngleCosineNumerator N k a p b : ℝ)/(2 : ℝ)^b-q1AliasCos N k| ≤
      2/(2 : ℝ)^b+1/(2 : ℝ)^a+1/(2 : ℝ)^(p+2) := q1_angle_cosine_error
  N k a p b

example (N : ℕ) [NeZero N] (k : Fin N) (a p b : ℕ) :
    -1 ≤ (q1AngleCosineNumerator N k a p b : ℝ)/(2 : ℝ)^b ∧
      (q1AngleCosineNumerator N k a p b : ℝ)/(2 : ℝ)^b ≤ 1 := q1_angle_cosine_bounds
  N k a p b

example (N : ℕ) [NeZero N] (a p b : ℕ) :
    q1AngleCosineNumerator N (0 : Fin N) a p b = (2 : ℤ)^b := q1_angle_cosine_zero N a p b

-- Exact constant branch includes N=1 and output width zero.
example (a p : ℕ) : q1AngleCosineNumerator 1 (0 : Fin 1) a p 0 = 1 := by
  simpa using q1_angle_cosine_zero 1 a p 0

-- Retain a negative-cosine label at zero precision.
example : -1 ≤ (q1AngleCosineNumerator 4 (3 : Fin 4) 0 0 0 : ℝ) ∧
    (q1AngleCosineNumerator 4 (3 : Fin 4) 0 0 0 : ℝ) ≤ 1 := by
  simpa using q1_angle_cosine_bounds 4 (3 : Fin 4) 0 0 0

example (a p b : ℕ) :
    |(q1AngleCosineNumerator 4 (3 : Fin 4) a p b : ℝ)/(2 : ℝ)^b -
      q1AliasCos 4 (3 : Fin 4)| ≤
      2/(2 : ℝ)^b + 1/(2 : ℝ)^a + 1/(2 : ℝ)^(p+2) :=
  q1_angle_cosine_error 4 (3 : Fin 4) a p b

#print axioms q1_frequency_coarse_ratio_stability
#print axioms q1_angle_scan_value
#print axioms q1_angle_scan_core_charge
#print axioms q1_angle_scan_words
#print axioms q1_angle_scan_error
#print axioms q1_angle_cosine_error
#print axioms q1_angle_cosine_bounds

-- Distinct signed directions consume exact parameters at both tolerance endpoints.
private theorem signed_ratio_regression (η : ℝ) (hη : 0 ≤ η) (hsmall : η ≤ 1/16) :
    let t₁ := 3*(1-(q1AliasCos 4 (1 : Fin 4))^2)/(1+2*(q1AliasCos 4 (1 : Fin 4))^2)
    let t₂ := 3*(1-(q1AliasCos 4 (3 : Fin 4))^2)/(1+2*(q1AliasCos 4 (3 : Fin 4))^2)
    1/8 ≤ t₁+t₂ ∧
      |t₁/(t₁+t₂)-t₁/(t₁+t₂)| ≤ 12*η ∧
      |t₂/(t₁+t₂)-t₂/(t₁+t₂)| ≤ 12*η := by
  have h₁ := q1_frequency_t_lower 4 (1 : Fin 4) (by decide)
  have h₂ := q1_frequency_t_lower 4 (3 : Fin 4) (by decide)
  have h := q1_frequency_coarse_ratio_stability 4 (1 : Fin 4) (3 : Fin 4)
    (by decide)
    (3*(1-(q1AliasCos 4 (1 : Fin 4))^2)/(1+2*(q1AliasCos 4 (1 : Fin 4))^2))
    (3*(1-(q1AliasCos 4 (3 : Fin 4))^2)/(1+2*(q1AliasCos 4 (3 : Fin 4))^2)) η
    (by linarith) (by linarith) hη (by norm_num; exact hsmall)
    (by simpa using hη) (by simpa using hη)
  norm_num at h ⊢
  exact h

example :
    1/8 ≤ 3*(1-(q1AliasCos 4 (1 : Fin 4))^2)/(1+2*(q1AliasCos 4 (1 : Fin 4))^2) +
      3*(1-(q1AliasCos 4 (3 : Fin 4))^2)/(1+2*(q1AliasCos 4 (3 : Fin 4))^2) :=
  (signed_ratio_regression 0 (by norm_num) (by norm_num)).1

example :
    let t₁ := 3*(1-(q1AliasCos 4 (1 : Fin 4))^2)/(1+2*(q1AliasCos 4 (1 : Fin 4))^2)
    let t₂ := 3*(1-(q1AliasCos 4 (3 : Fin 4))^2)/(1+2*(q1AliasCos 4 (3 : Fin 4))^2)
    |t₁/(t₁+t₂)-t₁/(t₁+t₂)| ≤ 12*(1/16 : ℝ) :=
  (signed_ratio_regression (1/16) (by norm_num) (by norm_num)).2.1
