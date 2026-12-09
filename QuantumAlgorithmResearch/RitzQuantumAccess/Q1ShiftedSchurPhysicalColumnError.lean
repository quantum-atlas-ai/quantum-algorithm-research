import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurRootAccuracy
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurColumnStability
set_option backward.isDefEq.respectTransparency false
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurPhysicalColumnError
open ShiftedSchurBracketStep ShiftedSchurRootScalar ShiftedSchurRootAccuracy
set_option autoImplicit false
attribute [local irreducible] q1ShiftedSchurProducedWeight q1CosWordValue
  ShiftedSchurWeightSearch.program ShiftedSchurWeightPair.program

noncomputable def physicalProbability (n : ℕ) (k l : Fin (2^n)) (e : Fin 2) : ℝ :=
  let u := q1PeriodicCos (2^n) k
  let v := q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) e l)
  let U := 3*(1-v)*(5+v)
  let V := (1+2*v)^2*(1-u)
  2*U/(2*U+V)

theorem physical_probability_bounds (n : ℕ) (k l : Fin (2^n)) (e : Fin 2) :
    0 ≤ physicalProbability n k l e ∧ physicalProbability n k l e ≤ 1 := by
  let u := q1PeriodicCos (2^n) k
  let v := q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) e l)
  let U := 3*(1-v)*(5+v)
  let V := (1+2*v)^2*(1-u)
  change 0 ≤ 2*U/(2*U+V) ∧ 2*U/(2*U+V) ≤ 1
  have hu : -1 ≤ u ∧ u ≤ 1 := ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have hv : -1 ≤ v ∧ v ≤ 1 := ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have hU : 0 ≤ U := by
    dsimp only [U]
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hv.2)) (by linarith [hv.1])
  have hV : 0 ≤ V := by
    dsimp only [V]
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu.2)
  have hden : 0 ≤ 2*U+V := by positivity
  exact ⟨div_nonneg (by positivity) hden,div_le_one_of_le₀ (by linarith) hden⟩

noncomputable def returnedAngle (n qw b qe s : ℕ)
    (k l : Fin (2^n)) (e : Fin 2) : ℝ :=
  let x := q1NodalGreenInput (2^n) k l (0,e)
  let d := decodedBracket (ShiftedSchurWeightPair.width qw) b
    (ShiftedSchurWeightSearch.result (2^n) (2^n).size qw b qe s x)
  Real.pi*(d.lo:ℝ)/(2:ℝ)^b

/-- Root error and actual physical weight error refer to the same original
labels and the actual lowerword of one paid source/search program. -/
theorem actual_physical_probability_error (n t b qe : ℕ) (hb : 1 ≤ b)
    (k l : Fin (2^n)) (e : Fin 2) (hne : q1AliasIndex (2^n) e l ≠ 0) :
    let qw := 2*t+2*n+12
    let theta := returnedAngle n qw b qe (b-1) k l e
    0 ≤ theta ∧ theta ≤ Real.pi/2 ∧
      |(Real.cos theta)^2-physicalProbability n k l e| ≤
        2*epsilon qe+Real.pi/(2:ℝ)^b+(11/2:ℝ)*((2^n:ℕ):ℝ)^2*epsilon qw := by
  let qw := 2*t+2*n+12
  let x := q1NodalGreenInput (2^n) k l (0,e)
  let w0 := q1ShiftedSchurProducedWeight (2^n) (2^n).size qw 0 x
  let w2 := q1ShiftedSchurProducedWeight (2^n) (2^n).size qw 1 x
  let p : ℝ := 2*(w0:ℝ)/(2*(w0:ℝ)+(w2:ℝ))
  let theta := returnedAngle n qw b qe (b-1) k l e
  have hr := actual_lower_square_error n (2*t+8) b qe hb k l e hne
  have hqw : (2*t+8)+2*n+4=2*t+2*n+12 := by omega
  dsimp only at hr
  rw [hqw] at hr
  have hroot : |(Real.cos theta)^2-p| ≤ 2*epsilon qe+Real.pi/(2:ℝ)^b := hr.2.2.2
  have hw := q1_shifted_schur_actual_dyadic_probability_error n t k l e hne
  have hweight : |p-physicalProbability n k l e| ≤
      (11/2:ℝ)*((2^n:ℕ):ℝ)^2*epsilon qw := hw.2
  have herr := (abs_sub_le ((Real.cos theta)^2) p (physicalProbability n k l e)).trans
    (add_le_add hroot hweight)
  exact ⟨hr.2.1,hr.2.2.1,herr⟩

theorem weight_dyadic_budget (n t : ℕ) :
    (11/2:ℝ)*((2^n:ℕ):ℝ)^2*epsilon (2*t+2*n+12) =
      (143/32768:ℝ)/(2:ℝ)^(2*t) := by
  rw [epsilon_fraction]
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  rw [show 2*t+2*n+12=2*t+n*2+12 by omega,pow_add,pow_add,pow_mul]
  norm_num
  field_simp
  ring

/-- Add the actual root and actual weight probability errors before taking
square roots. This avoids the larger sum of separate amplitude error bounds. -/
theorem actual_dyadic_probability_error (n t : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l ≠ 0) :
    let b := 2*t+8
    let theta := returnedAngle n (2*t+2*n+12) b b (b-1) k l e
    0 ≤ theta ∧ theta ≤ Real.pi/2 ∧
      |(Real.cos theta)^2-physicalProbability n k l e| <
        (1487/32768:ℝ)/(2:ℝ)^(2*t) := by
  have ha := actual_physical_probability_error n t (2*t+8) (2*t+8)
    (by omega) k l e hne
  have hs := add_lt_add_right (root_dyadic_budget t)
    ((11/2:ℝ)*((2^n:ℕ):ℝ)^2*epsilon (2*t+2*n+12))
  rw [weight_dyadic_budget n t] at hs
  have hc : (21/512:ℝ)/(2:ℝ)^(2*t)+(143/32768:ℝ)/(2:ℝ)^(2*t) =
      (1487/32768:ℝ)/(2:ℝ)^(2*t) := by ring
  refine ⟨ha.1,ha.2.1,?_⟩
  have he := ha.2.2
  rw [weight_dyadic_budget n t] at he
  linarith [hs,hc]

/-- Squared scalar amplitude error at the ACTUAL returned angle and ORIGINAL
physical probability. State norms and the exact native Run are separate
consumers; no arbitrary dirty-work operator claim is made here. -/
theorem actual_scalar_column_error (n t : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l ≠ 0) :
    let b := 2*t+8
    let theta := returnedAngle n (2*t+2*n+12) b b (b-1) k l e
    let p := physicalProbability n k l e
    (Real.cos theta-Real.sqrt p)^2+(Real.sin theta-Real.sqrt (1-p))^2 <
      (1487/16384:ℝ)/(2:ℝ)^(2*t) := by
  let b := 2*t+8
  let theta := returnedAngle n (2*t+2*n+12) b b (b-1) k l e
  let p := physicalProbability n k l e
  have ha := actual_dyadic_probability_error n t k l e hne
  have hp := physical_probability_bounds n k l e
  have hc := ShiftedSchurColumnStability.root_column_sq_error theta p ha.1 ha.2.1 hp.1 hp.2
  have hm := mul_lt_mul_of_pos_left ha.2.2 (by norm_num : (0:ℝ) < 2)
  have he : 2*((1487/32768:ℝ)/(2:ℝ)^(2*t)) =
      (1487/16384:ℝ)/(2:ℝ)^(2*t) := by ring
  rw [he] at hm
  exact hc.trans_lt hm

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurPhysicalColumnError
