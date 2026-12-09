import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ParameterStability
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerParameter
set_option backward.isDefEq.respectTransparency false
open QuantumAlgorithmResearch.RitzQuantumAccess

-- Full canonical G27/G28 types, including all promises and boundary widths.
example (c d : ℝ) :
    |3*(1-c^2)/(1+2*c^2)-3*(1-d^2)/(1+2*d^2)| ≤ (9/2 : ℝ)*|c-d| :=
  q1_t_lipschitz c d

example (c d : ℝ) (hc₀ : -1 ≤ c) (hc₁ : c ≤ 1)
    (hd₀ : -1 ≤ d) (hd₁ : d ≤ 1) :
    |12*(1+2*c^2)/(4-c^2)-12*(1+2*d^2)/(4-d^2)| ≤ 24*|c-d| :=
  q1_s_lipschitz c d hc₀ hc₁ hd₀ hd₁

example (c d : ℝ) (hc₀ : -1 ≤ c) (hc₁ : c ≤ 1)
    (hd₀ : -1 ≤ d) (hd₁ : d ≤ 1) :
    |3*c/Real.sqrt (4-c^2)-3*d/Real.sqrt (4-d^2)| ≤ (8/3 : ℝ)*|c-d| :=
  q1_r_lipschitz c d hc₀ hc₁ hd₀ hd₁

example (N : ℕ) [NeZero N] (k : Fin N) (a p b : ℕ) :
    let c := q1AliasCos N k
    let d := (q1AngleCosineNumerator N k a p b : ℝ)/(2:ℝ)^b
    let E := 2/(2:ℝ)^b+1/(2:ℝ)^a+1/(2:ℝ)^(p+2)
    let t : ℝ → ℝ := fun x => 3*(1-x^2)/(1+2*x^2)
    let s : ℝ → ℝ := fun x => 12*(1+2*x^2)/(4-x^2)
    let r : ℝ → ℝ := fun x => 3*x/Real.sqrt (4-x^2)
    0 ≤ t d ∧ t d ≤ 3 ∧ 3 ≤ s d ∧ s d ≤ 12 ∧ |r d| ≤ 2 ∧
      |t d-t c| ≤ (9/2:ℝ)*E ∧ |s d-s c| ≤ 24*E ∧
      |r d-r c| ≤ (8/3:ℝ)*E :=
  q1_angle_parameter_error N k a p b

example (z : ℤ) (b d : ℕ) :
    q1DyadicTNumerator z b d =
      ((2:ℤ)^d * (3*((2:ℤ)^(2*b)-z*z))) /
        (((((2:ℤ)^(2*b)+2*(z*z)).natAbs : ℕ)) : ℤ) :=
  q1_dyadic_t_value z b d

example (z : ℤ) (b d : ℕ) (hz : z.natAbs ≤ 2^b) :
    0 ≤ q1DyadicTNumerator z b d :=
  q1_dyadic_t_nonneg z b d hz

example (z : ℤ) (b d : ℕ) (hz : z.natAbs ≤ 2^b) :
    |(q1DyadicTNumerator z b d : ℝ)/(2:ℝ)^d -
      3*(1-((z:ℝ)/(2:ℝ)^b)^2)/(1+2*((z:ℝ)/(2:ℝ)^b)^2)| ≤ 1/(2:ℝ)^d :=
  q1_dyadic_t_error z b d hz

example (N : ℕ) [NeZero N] (k : Fin N) (a p b d : ℕ) :
    0 ≤ q1AngleTNumerator N k a p b d :=
  q1_angle_t_nonneg N k a p b d

example (N : ℕ) [NeZero N] (k : Fin N) (a p b d : ℕ) :
    |(q1AngleTNumerator N k a p b d : ℝ)/(2:ℝ)^d -
      3*(1-(q1AliasCos N k)^2)/(1+2*(q1AliasCos N k)^2)| ≤
      (9/2:ℝ)*(2/(2:ℝ)^b+1/(2:ℝ)^a+1/(2:ℝ)^(p+2))+1/(2:ℝ)^d :=
  q1_angle_t_error N k a p b d

example (N : ℕ) [NeZero N] (a p b d : ℕ) :
    q1AngleTNumerator N (0 : Fin N) a p b d = 0 :=
  q1_angle_t_zero N a p b d

example (N : ℕ) [NeZero N] (k l : Fin N)
    (hne : (k,l) ≠ (0,0)) (B : ℕ) :
    let q := 2*N.size+B+7
    let t₁ := 3*(1-(q1AliasCos N k)^2)/(1+2*(q1AliasCos N k)^2)
    let t₂ := 3*(1-(q1AliasCos N l)^2)/(1+2*(q1AliasCos N l)^2)
    let u := (q1AngleTNumerator N k q q q q : ℝ)/(2:ℝ)^q
    let v := (q1AngleTNumerator N l q q q q : ℝ)/(2:ℝ)^q
    2/(N:ℝ)^2 ≤ u+v ∧
      |t₁/(t₁+t₂)-u/(u+v)| ≤ 3/(32*(2:ℝ)^B) ∧
      |t₂/(t₁+t₂)-v/(u+v)| ≤ 3/(32*(2:ℝ)^B) :=
  q1_angle_coarse_ratio_precision N k l hne B

-- Both signed endpoints and zero data execute the same width-zero t program.
example : q1DyadicTNumerator (-1) 0 0 = 0 := by
  rw [q1_dyadic_t_value]
  norm_num

example : q1DyadicTNumerator 0 0 0 = 3 := by
  rw [q1_dyadic_t_value]
  norm_num

example : q1DyadicTNumerator 1 0 0 = 0 := by
  rw [q1_dyadic_t_value]
  norm_num

example (a p b d : ℕ) : q1AngleTNumerator 1 (0 : Fin 1) a p b d = 0 :=
  q1_angle_t_zero 1 a p b d

-- Different true signed frequencies, with the coarsest requested final budget.
example :
    let q := 2*(4:ℕ).size+0+7
    let u := (q1AngleTNumerator 4 (1 : Fin 4) q q q q : ℝ)/(2:ℝ)^q
    let v := (q1AngleTNumerator 4 (3 : Fin 4) q q q q : ℝ)/(2:ℝ)^q
    2/(4:ℝ)^2 ≤ u+v :=
  (q1_angle_coarse_ratio_precision 4 (1 : Fin 4) (3 : Fin 4) (by decide) 0).1

example :
    |3*(-1:ℝ)/Real.sqrt (4-(-1:ℝ)^2)-3*1/Real.sqrt (4-(1:ℝ)^2)| ≤
      (8/3:ℝ)*|(-1:ℝ)-1| :=
  q1_r_lipschitz (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

#print axioms q1_t_lipschitz
#print axioms q1_s_lipschitz
#print axioms q1_r_lipschitz
#print axioms q1_angle_parameter_error
#print axioms q1_dyadic_t_error
#print axioms q1_angle_t_zero
#print axioms q1_angle_coarse_ratio_precision
