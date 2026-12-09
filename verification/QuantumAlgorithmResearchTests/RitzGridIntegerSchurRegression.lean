import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerSchur
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.SchurTensorBlock
set_option backward.isDefEq.respectTransparency false
open QuantumAlgorithmResearch.RitzQuantumAccess
open scoped Matrix.Norms.L2Operator

-- Complete frozen types; no substituted promises.
example (z : ℤ) (b d : ℕ) (hz : z.natAbs ≤ 2^b) :
    q1DyadicTNumerator z b d ≤ 3*(2:ℤ)^d :=
  q1_dyadic_t_upper z b d hz

example (z : ℤ) (b d : ℕ) :
    q1DyadicSNumerator z b d =
      ((2:ℤ)^d*(12*((2:ℤ)^(2*b)+2*(z*z)))) /
        (((((4*(2:ℤ)^(2*b)-z*z).natAbs : ℕ))) : ℤ) :=
  q1_dyadic_s_value z b d

example (z : ℤ) (b d : ℕ) (hz : z.natAbs ≤ 2^b) :
    3*(2:ℤ)^d ≤ q1DyadicSNumerator z b d ∧
      q1DyadicSNumerator z b d ≤ 12*(2:ℤ)^d :=
  q1_dyadic_s_bounds z b d hz

example (z : ℤ) (b d : ℕ) (hz : z.natAbs ≤ 2^b) :
    |(q1DyadicSNumerator z b d : ℝ)/(2:ℝ)^d -
      12*(1+2*((z:ℝ)/(2:ℝ)^b)^2)/(4-((z:ℝ)/(2:ℝ)^b)^2)| ≤ 1/(2:ℝ)^d :=
  q1_dyadic_s_error z b d hz

example (N : ℕ) [NeZero N] (k : Fin N) (a p b d : ℕ) :
    0 ≤ (q1AngleTNumerator N k a p b d : ℝ)/(2:ℝ)^d ∧
      (q1AngleTNumerator N k a p b d : ℝ)/(2:ℝ)^d ≤ 3 :=
  q1_angle_t_bounds N k a p b d

example (N : ℕ) [NeZero N] (k : Fin N) (a p b d : ℕ) :
    3 ≤ (q1AngleSNumerator N k a p b d : ℝ)/(2:ℝ)^d ∧
      (q1AngleSNumerator N k a p b d : ℝ)/(2:ℝ)^d ≤ 12 :=
  q1_angle_s_bounds N k a p b d

example (N : ℕ) [NeZero N] (k : Fin N) (a p b d : ℕ) :
    |(q1AngleSNumerator N k a p b d : ℝ)/(2:ℝ)^d -
      12*(1+2*(q1AliasCos N k)^2)/(4-(q1AliasCos N k)^2)| ≤
      24*(2/(2:ℝ)^b+1/(2:ℝ)^a+1/(2:ℝ)^(p+2))+1/(2:ℝ)^d :=
  q1_angle_s_error N k a p b d

example (N : ℕ) [NeZero N] (a p b d : ℕ) :
    q1AngleSNumerator N (0 : Fin N) a p b d = 12*(2:ℤ)^d :=
  q1_angle_s_zero N a p b d

example (N : ℕ) [NeZero N] (k l : Fin N)
    (hne : (k,l) ≠ (0,0)) (B : ℕ) (r₁ r₂ : ℝ) :
    let q := 2*N.size+B+7
    let t₁ := (q1AngleTNumerator N k q q q q : ℝ)/(2:ℝ)^q
    let t₂ := (q1AngleTNumerator N l q q q q : ℝ)/(2:ℝ)^q
    let s₁ := (q1AngleSNumerator N k q q q q : ℝ)/(2:ℝ)^q
    let s₂ := (q1AngleSNumerator N l q q q q : ℝ)/(2:ℝ)^q
    let S := Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock t₁ t₂ r₁ r₂ s₁ s₂
    S*S⁻¹ = 1 ∧ S⁻¹*S = 1 ∧ ‖S⁻¹‖ ≤ (1/3:ℝ) :=
  q1_angle_schur_inverse N k l hne B r₁ r₂

#print axioms q1_dyadic_t_upper
#print axioms q1_dyadic_s_value
#print axioms q1_dyadic_s_bounds
#print axioms q1_dyadic_s_error
#print axioms q1_angle_t_bounds
#print axioms q1_angle_s_bounds
#print axioms q1_angle_s_error
#print axioms q1_angle_s_zero
#print axioms q1_angle_schur_inverse

-- Both signed endpoint cos numerators give exactly s=12, even at zero precision.
example : q1DyadicSNumerator (-1) 0 0 = 12 := by
  rw [q1_dyadic_s_value]
  norm_num
example : q1DyadicSNumerator 1 0 0 = 12 := by
  rw [q1_dyadic_s_value]
  norm_num
example : q1DyadicSNumerator 0 0 0 = 3 := by
  rw [q1_dyadic_s_value]
  norm_num
example (z : ℤ) (hz : z.natAbs ≤ 1) :
    3 ≤ q1DyadicSNumerator z 0 0 ∧ q1DyadicSNumerator z 0 0 ≤ 12 := by
  simpa using q1_dyadic_s_bounds z 0 0 (by simpa using hz)
example (a p b d : ℕ) : q1AngleSNumerator 1 (0 : Fin 1) a p b d = 12*(2:ℤ)^d :=
  q1_angle_s_zero 1 a p b d
