import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerR
set_option backward.isDefEq.respectTransparency false
open QuantumAlgorithmResearch.RitzQuantumAccess

-- Complete frozen G34 types, with actual integer programs and all parameters.
example (z : ℤ) (b k d : ℕ) :
    let D := 4*(2:ℕ)^(2*b)
    let A := D-(z*z).toNat
    let m := (q1RootScan A D k).lower
    q1DyadicRNumerator z b k d =
      ((2:ℤ)^d*(3*z*(2:ℤ)^k)) /
        ((2*(2:ℕ)^b*(m+1):ℕ):ℤ) :=
  q1_dyadic_r_value z b k d

example (z : ℤ) (b k d : ℕ) (hz : z.natAbs ≤ 2^b) :
    -(2*(2:ℤ)^d) ≤ q1DyadicRNumerator z b k d ∧
      q1DyadicRNumerator z b k d ≤ 2*(2:ℤ)^d :=
  q1_dyadic_r_bounds z b k d hz

example (z : ℤ) (b k d : ℕ) (hz : z.natAbs ≤ 2^b) :
    |(q1DyadicRNumerator z b k d:ℝ)/(2:ℝ)^d -
      3*((z:ℝ)/(2:ℝ)^b)/Real.sqrt (4-((z:ℝ)/(2:ℝ)^b)^2)| ≤
      2/(2:ℝ)^k+1/(2:ℝ)^d :=
  q1_dyadic_r_error z b k d hz

example (b k d : ℕ) : q1DyadicRNumerator 0 b k d = 0 :=
  q1_dyadic_r_zero b k d

example (z : ℤ) (b k d : ℕ) (hz : z.natAbs ≤ 2^b) :
    (q1DyadicRNumerator z b k d).natAbs.size ≤ d+2 :=
  q1_dyadic_r_word z b k d hz

example (z : ℤ) (b k d : ℕ) (hz : z.natAbs ≤ 2^b) :
    (q1DyadicRScan z b k d).charge ≤ 1048576*(b+k+d+8)^3 :=
  q1_dyadic_r_charge z b k d hz

example (N : ℕ) [NeZero N] (j : Fin N) (a p b k d : ℕ) :
    -2 ≤ (q1AngleRNumerator N j a p b k d:ℝ)/(2:ℝ)^d ∧
      (q1AngleRNumerator N j a p b k d:ℝ)/(2:ℝ)^d ≤ 2 :=
  q1_angle_r_bounds N j a p b k d

example (N : ℕ) [NeZero N] (j : Fin N) (a p b k d : ℕ) :
    |(q1AngleRNumerator N j a p b k d:ℝ)/(2:ℝ)^d -
      3*(q1AliasCos N j)/Real.sqrt (4-(q1AliasCos N j)^2)| ≤
      (8/3:ℝ)*(2/(2:ℝ)^b+1/(2:ℝ)^a+1/(2:ℝ)^(p+2))+
        2/(2:ℝ)^k+1/(2:ℝ)^d :=
  q1_angle_r_error N j a p b k d

-- Signed Euclidean floor is intentionally asymmetric at zero precision.
example : q1DyadicRNumerator (-1) 0 0 0 = -2 := by
  rw [q1_dyadic_r_value]
  norm_num [q1RootScan]
example : q1DyadicRNumerator 1 0 0 0 = 1 := by
  rw [q1_dyadic_r_value]
  norm_num [q1RootScan]
example : q1DyadicRNumerator 0 0 0 0 = 0 := q1_dyadic_r_zero 0 0 0
example (a p b k d : ℕ) :
    -2 ≤ (q1AngleRNumerator 1 (0 : Fin 1) a p b k d:ℝ)/(2:ℝ)^d ∧
      (q1AngleRNumerator 1 (0 : Fin 1) a p b k d:ℝ)/(2:ℝ)^d ≤ 2 :=
  q1_angle_r_bounds 1 0 a p b k d

#print axioms q1_dyadic_r_value
#print axioms q1_dyadic_r_bounds
#print axioms q1_dyadic_r_error
#print axioms q1_dyadic_r_zero
#print axioms q1_dyadic_r_word
#print axioms q1_dyadic_r_charge
#print axioms q1_angle_r_bounds
#print axioms q1_angle_r_error
