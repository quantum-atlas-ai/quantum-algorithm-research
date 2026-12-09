import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerSchurData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerParameter
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.SchurTensorBlock
import Qatlib.Concepts.ReferenceError.RefTraceError.TensorOperatorNorm
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.ReferenceError.RefTraceError

/-!
# Actual rounded t/s ranges and mathematical Schur conditioning

The integer parameters come from the executed binary square and quotient.
The matrix inverse below is the genuine mathematical nonsingular inverse,
not an executed finite-precision inverse or a complete numerical fee ledger.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Matrix.Norms.L2Operator

private theorem rounded_square_le (z : ℤ) (b : ℕ) (hz : z.natAbs ≤ 2^b) :
    z*z ≤ (2 : ℤ)^(2*b) := by
  have h := Int.mul_le_mul_of_natAbs_le hz hz
  simpa only [Nat.cast_pow,Nat.cast_ofNat,←pow_add,show b+b=2*b by omega] using h

private theorem rounded_s_den_positive (z : ℤ) (b : ℕ) (hz : z.natAbs ≤ 2^b) :
    0 < 4*(2 : ℤ)^(2*b)-z*z := by
  have hs := rounded_square_le z b hz
  have hQ : (0 : ℤ) < (2 : ℤ)^(2*b) := by positivity
  omega

private theorem rounded_cosine_abs (N : ℕ) [NeZero N] (k : Fin N) (a p b : ℕ) :
    (q1AngleCosineNumerator N k a p b).natAbs ≤ 2^b := by
  by_cases hk : k=0
  · subst k
    rw [q1_angle_cosine_zero]
    simp [Int.natAbs_pow]
  · rw [q1AngleCosineNumerator,if_neg hk]
    exact (gaussian_reduced_phase_error a b
      (q1AngleScan (gaussianIntegerPi p) N k.val a).quotient).2.1

/-- Downward rounding also preserves the actual upper endpoint of t. -/
theorem q1_dyadic_t_upper (z : ℤ) (b d : ℕ) (_hz : z.natAbs ≤ 2^b) :
    q1DyadicTNumerator z b d ≤ 3*(2:ℤ)^d := by
  have hz₂ : 0 ≤ z*z := mul_self_nonneg z
  have hden : 0 < (2:ℤ)^(2*b)+2*(z*z) := by positivity
  rw [q1_dyadic_t_value,Int.natCast_natAbs,abs_of_pos hden]
  apply Int.ediv_le_of_le_mul hden
  have hp : 0 ≤ (2:ℤ)^d := by positivity
  have hb : 3*((2:ℤ)^(2*b)-z*z) ≤ 3*((2:ℤ)^(2*b)+2*(z*z)) := by omega
  have hm := mul_le_mul_of_nonneg_left hb hp
  nlinarith only [hm]

/-- Literal value of the executed square and signed quotient, including total divisors. -/
theorem q1_dyadic_s_value (z : ℤ) (b d : ℕ) :
    q1DyadicSNumerator z b d =
      ((2:ℤ)^d*(12*((2:ℤ)^(2*b)+2*(z*z)))) /
        (((((4*(2:ℤ)^(2*b)-z*z).natAbs : ℕ))) : ℤ) := by
  simp only [q1DyadicSNumerator,(gaussian_signed_mul_certificate _ _).1,
    (gaussian_charged_signed_certificate _ _).1,
    (gaussian_signed_division_correct _ _).1]

/-- Integer-aligned s endpoints survive the actual downward quotient. -/
theorem q1_dyadic_s_bounds (z : ℤ) (b d : ℕ) (hz : z.natAbs ≤ 2^b) :
    3*(2:ℤ)^d ≤ q1DyadicSNumerator z b d ∧
      q1DyadicSNumerator z b d ≤ 12*(2:ℤ)^d := by
  have hsq := rounded_square_le z b hz
  have hz₂ := mul_self_nonneg z
  have hden := rounded_s_den_positive z b hz
  have hp : 0 ≤ (2:ℤ)^d := by positivity
  have hlow : 3*(4*(2:ℤ)^(2*b)-z*z) ≤ 12*((2:ℤ)^(2*b)+2*(z*z)) := by omega
  have hupp : 12*((2:ℤ)^(2*b)+2*(z*z)) ≤ 12*(4*(2:ℤ)^(2*b)-z*z) := by omega
  rw [q1_dyadic_s_value,Int.natCast_natAbs,abs_of_pos hden]
  constructor
  · apply Int.le_ediv_of_mul_le hden
    have hm := mul_le_mul_of_nonneg_left hlow hp
    nlinarith only [hm]
  · apply Int.ediv_le_of_le_mul hden
    have hm := mul_le_mul_of_nonneg_left hupp hp
    nlinarith only [hm]

/-- One output ulp bounds the same executed rational s quotient. -/
theorem q1_dyadic_s_error (z : ℤ) (b d : ℕ) (hz : z.natAbs ≤ 2^b) :
    |(q1DyadicSNumerator z b d : ℝ)/(2:ℝ)^d -
      12*(1+2*((z:ℝ)/(2:ℝ)^b)^2)/(4-((z:ℝ)/(2:ℝ)^b)^2)| ≤ 1/(2:ℝ)^d := by
  let n : ℤ := 12*((2:ℤ)^(2*b)+2*(z*z))
  let D : ℕ := (4*(2:ℤ)^(2*b)-z*z).natAbs
  have hdenZ := rounded_s_den_positive z b hz
  have hv : q1DyadicSNumerator z b d = gaussianRationalRound d ((n:ℚ)/D) := by
    rw [q1_dyadic_s_value]
    exact gaussian_unreduced_round_eq n D d
  have hD : (D:ℝ)=4*(2:ℝ)^(2*b)-(z:ℝ)*(z:ℝ) := by
    have hi : (D:ℤ)=4*(2:ℤ)^(2*b)-z*z := by
      dsimp [D]
      rw [Int.natCast_natAbs,abs_of_pos hdenZ]
    exact_mod_cast hi
  have hpow : (0:ℝ)<(2:ℝ)^b := by positivity
  have hp : (2:ℝ)^(2*b)=((2:ℝ)^b)^2 := by
    rw [show 2*b=b*2 by omega,pow_mul]
  have hsq : (z:ℝ)*(z:ℝ) ≤ (2:ℝ)^(2*b) := by
    exact_mod_cast rounded_square_le z b hz
  have hnorm : ((z:ℝ)/(2:ℝ)^b)^2 ≤ 1 := by
    rw [div_pow]
    apply (div_le_one (pow_pos hpow 2)).mpr
    rw [←hp]
    simpa only [pow_two] using hsq
  have hunit : (0:ℝ)<4-((z:ℝ)/(2:ℝ)^b)^2 := by linarith
  have hden : (0:ℝ)<4*(2:ℝ)^(2*b)-(z:ℝ)*(z:ℝ) := by
    have hQ : (0:ℝ)<(2:ℝ)^(2*b) := by positivity
    linarith
  have hf : (((n:ℚ)/D):ℝ)=
      12*(1+2*((z:ℝ)/(2:ℝ)^b)^2)/(4-((z:ℝ)/(2:ℝ)^b)^2) := by
    push_cast
    rw [hD]
    dsimp only [n]
    push_cast
    rw [hp]
    field_simp [hpow.ne',hunit.ne',hden.ne']
  rw [hv,←hf]
  simpa only [Rat.cast_div, Rat.cast_natCast] using gaussian_rational_round_error d ((n:ℚ)/D)

/-- Actual bounded cosine data discharge the t domain and return range. -/
theorem q1_angle_t_bounds (N : ℕ) [NeZero N] (k : Fin N) (a p b d : ℕ) :
    0 ≤ (q1AngleTNumerator N k a p b d : ℝ)/(2:ℝ)^d ∧
      (q1AngleTNumerator N k a p b d : ℝ)/(2:ℝ)^d ≤ 3 := by
  have hp : (0:ℝ)<(2:ℝ)^d := by positivity
  constructor
  · exact div_nonneg (by exact_mod_cast q1_angle_t_nonneg N k a p b d) hp.le
  · apply (div_le_iff₀ hp).mpr
    exact_mod_cast q1_dyadic_t_upper _ b d (rounded_cosine_abs N k a p b)

/-- The actual s output has both protected endpoints without an input-domain promise. -/
theorem q1_angle_s_bounds (N : ℕ) [NeZero N] (k : Fin N) (a p b d : ℕ) :
    3 ≤ (q1AngleSNumerator N k a p b d : ℝ)/(2:ℝ)^d ∧
      (q1AngleSNumerator N k a p b d : ℝ)/(2:ℝ)^d ≤ 12 := by
  have hs := q1_dyadic_s_bounds _ b d (rounded_cosine_abs N k a p b)
  have hp : (0:ℝ)<(2:ℝ)^d := by positivity
  constructor
  · apply (le_div_iff₀ hp).mpr
    exact_mod_cast hs.1
  · apply (div_le_iff₀ hp).mpr
    exact_mod_cast hs.2

/-- Actual s rounding and the signed cosine perturbation share the frozen budget. -/
theorem q1_angle_s_error (N : ℕ) [NeZero N] (k : Fin N) (a p b d : ℕ) :
    |(q1AngleSNumerator N k a p b d : ℝ)/(2:ℝ)^d -
      12*(1+2*(q1AliasCos N k)^2)/(4-(q1AliasCos N k)^2)| ≤
      24*(2/(2:ℝ)^b+1/(2:ℝ)^a+1/(2:ℝ)^(p+2))+1/(2:ℝ)^d := by
  let c : ℝ := (q1AngleCosineNumerator N k a p b:ℝ)/(2:ℝ)^b
  have hc := q1_angle_cosine_bounds N k a p b
  have hd := q1_alias_cos_bounds N k
  have hr := q1_dyadic_s_error _ b d (rounded_cosine_abs N k a p b)
  have ht := (q1_s_lipschitz c (q1AliasCos N k) hc.1 hc.2 hd.1 hd.2).trans
    (mul_le_mul_of_nonneg_left (q1_angle_cosine_error N k a p b)
      (by norm_num : (0:ℝ)≤24))
  calc
    _ ≤ |(q1AngleSNumerator N k a p b d:ℝ)/(2:ℝ)^d-
        12*(1+2*c^2)/(4-c^2)| +
        |12*(1+2*c^2)/(4-c^2)-12*(1+2*(q1AliasCos N k)^2)/(4-(q1AliasCos N k)^2)| :=
      abs_sub_le _ _ _
    _ ≤ 1/(2:ℝ)^d+24*(2/(2:ℝ)^b+1/(2:ℝ)^a+1/(2:ℝ)^(p+2)) := add_le_add hr ht
    _ = _ := add_comm _ _

/-- Exact constant labels give the exact integer-aligned endpoint twelve. -/
theorem q1_angle_s_zero (N : ℕ) [NeZero N] (a p b d : ℕ) :
    q1AngleSNumerator N (0 : Fin N) a p b d = 12*(2:ℤ)^d := by
  unfold q1AngleSNumerator
  rw [q1_angle_cosine_zero,q1_dyadic_s_value]
  have hp : (2:ℤ)^(2*b)=(2:ℤ)^b*(2:ℤ)^b := by
    rw [show 2*b=b+b by omega,pow_add]
  rw [hp]
  have hden : 0 < 4*((2:ℤ)^b*(2:ℤ)^b)-(2:ℤ)^b*(2:ℤ)^b := by
    have hp₂ : (0:ℤ)<(2:ℤ)^b*(2:ℤ)^b := mul_pos (by positivity) (by positivity)
    nlinarith only [hp₂]
  rw [Int.natCast_natAbs,abs_of_pos hden]
  apply Int.ediv_eq_of_eq_mul_right hden.ne'
  ring

private theorem q1_coercive_matrix_inverse (S : Matrix (Fin 3) (Fin 3) ℂ)
    (hS : ∀z:Fin 3→ℂ,3*(∑i,Complex.normSq (z i))≤
      (dotProduct (star z) (S*ᵥz)).re) :
    S*S⁻¹=1 ∧ S⁻¹*S=1 ∧ ‖S⁻¹‖≤(1/3:ℝ) := by
  have hker (z : Fin 3→ℂ) (hz : S*ᵥz=0) : z=0 := by
    have hl := hS z
    rw [hz,dotProduct_zero,Complex.zero_re] at hl
    have hn : 0≤∑i,Complex.normSq (z i) := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (z i)
    have hs : ∑i,Complex.normSq (z i)=0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i∈(Finset.univ:Finset (Fin 3))) => Complex.normSq_nonneg (z i))).mp hs
    funext i
    exact Complex.normSq_eq_zero.mp (hall i (Finset.mem_univ i))
  have hinj : Function.Injective S.mulVec := by
    intro x y hxy
    have hz : S*ᵥ(x-y)=0 := by rw [Matrix.mulVec_sub,hxy,sub_self]
    exact sub_eq_zero.mp (hker (x-y) hz)
  have hu := Matrix.mulVec_injective_iff_isUnit.mp hinj
  have hd := (Matrix.isUnit_iff_isUnit_det S).mp hu
  have hright := Matrix.mul_nonsing_inv S hd
  have hleft := Matrix.nonsing_inv_mul S hd
  refine ⟨hright,hleft,?_⟩
  refine Qatlib.Concepts.ReferenceError.RefTraceError.l2_opNorm_le_of_mulVec_le (by norm_num) S⁻¹ fun v => ?_
  let z : Fin 3→ℂ := S⁻¹*ᵥv
  have hSz : S*ᵥz=v := by
    dsimp only [z]
    rw [Matrix.mulVec_mulVec,hright,Matrix.one_mulVec]
  have hsq : ‖WithLp.toLp 2 z‖^2=∑i,Complex.normSq (z i) := by
    simpa only [Complex.normSq_eq_norm_sq] using
      EuclideanSpace.norm_sq_eq (WithLp.toLp 2 z:EuclideanSpace ℂ (Fin 3))
  have hl := hS z
  rw [hSz,←hsq] at hl
  have hcs : (dotProduct (star z) v).re≤‖WithLp.toLp 2 z‖*‖WithLp.toLp 2 v‖ := by
    have h := re_inner_le_norm (𝕜:=ℂ)
      (WithLp.toLp 2 z:EuclideanSpace ℂ (Fin 3))
      (WithLp.toLp 2 v:EuclideanSpace ℂ (Fin 3))
    rw [EuclideanSpace.inner_toLp_toLp,dotProduct_comm] at h
    exact h
  have hm : ‖WithLp.toLp 2 z‖*(3*‖WithLp.toLp 2 z‖)≤
      ‖WithLp.toLp 2 z‖*‖WithLp.toLp 2 v‖ := by nlinarith [hl.trans hcs]
  change ‖WithLp.toLp 2 z‖≤(1/3:ℝ)*‖WithLp.toLp 2 v‖
  by_cases hz : ‖WithLp.toLp 2 z‖=0
  · rw [hz]
    positivity
  · have hp : 0<‖WithLp.toLp 2 z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have hb := (mul_le_mul_iff_right₀ hp).mp hm
    linarith

/-- Actual rounded parameters supply conditioning without any inverse or gap promise. -/
theorem q1_angle_schur_inverse (N : ℕ) [NeZero N] (k l : Fin N)
    (hne : (k,l) ≠ (0,0)) (B : ℕ) (r₁ r₂ : ℝ) :
    let q := 2*N.size+B+7
    let t₁ := (q1AngleTNumerator N k q q q q : ℝ)/(2:ℝ)^q
    let t₂ := (q1AngleTNumerator N l q q q q : ℝ)/(2:ℝ)^q
    let s₁ := (q1AngleSNumerator N k q q q q : ℝ)/(2:ℝ)^q
    let s₂ := (q1AngleSNumerator N l q q q q : ℝ)/(2:ℝ)^q
    let S := Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock t₁ t₂ r₁ r₂ s₁ s₂
    S*S⁻¹ = 1 ∧ S⁻¹*S = 1 ∧ ‖S⁻¹‖ ≤ (1/3:ℝ) := by
  dsimp only
  let q := 2*N.size+B+7
  have ht₁ := (q1_angle_t_bounds N k q q q q).1
  have ht₂ := (q1_angle_t_bounds N l q q q q).1
  have hs₁ := (q1_angle_s_bounds N k q q q q).1
  have hs₂ := (q1_angle_s_bounds N l q q q q).1
  have hgap := (q1_angle_coarse_ratio_precision N k l hne B).1
  have hpos : (0:ℝ)<2/(N:ℝ)^2 := by
    have hN : (0:ℝ)<N := by exact_mod_cast NeZero.pos N
    positivity
  have hT := hpos.trans_le hgap
  apply q1_coercive_matrix_inverse
  intro z
  exact Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1_schur_lower _ _ r₁ r₂ _ _ ht₁ ht₂ hT hs₁ hs₂ z

end QuantumAlgorithmResearch.RitzQuantumAccess
