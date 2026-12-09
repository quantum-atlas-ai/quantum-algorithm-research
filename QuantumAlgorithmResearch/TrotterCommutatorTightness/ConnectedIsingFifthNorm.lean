import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingFifthLie
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingGroupedNorms
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! A dimension-independent norm bound for the actual fifth coefficient. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch
open scoped Matrix.Norms.L2Operator

private theorem norm_lie_bound {R : Type} [NormedRing R] (X Y : R) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hX : ‖X‖ ≤ u) (hY : ‖Y‖ ≤ v) :
    ‖⁅X,Y⁆‖ ≤ 2*u*v := by
  calc
    _ ≤ ‖X*Y‖+‖Y*X‖ := norm_sub_le _ _
    _ ≤ ‖X‖*‖Y‖+‖Y‖*‖X‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ u*v+v*u := by gcongr
    _ = _ := by ring

private theorem norm_six_add_le {R : Type} [SeminormedAddCommGroup R]
    (x0 x1 x2 x3 x4 x5 : R) :
    ‖x0+x1+x2+x3+x4+x5‖ ≤ ‖x0‖+‖x1‖+‖x2‖+‖x3‖+‖x4‖+‖x5‖ := by
  have h1 := norm_add_le x0 x1
  have h2 := norm_add_le (x0+x1) x2
  have h3 := norm_add_le (x0+x1+x2) x3
  have h4 := norm_add_le (x0+x1+x2+x3) x4
  have h5 := norm_add_le (x0+x1+x2+x3+x4) x5
  linarith

theorem fifthLieCombination_norm {n : ℕ} (A B : SingleParticle n)
    (hA : ‖A‖ ≤ 2) (hB : ‖B‖ ≤ 2) (c0 c1 c2 c3 c4 c5 : ℝ) :
    ‖fifthLieCombination A B c0 c1 c2 c3 c4 c5‖ ≤
      (|c0|+|c1|+|c2|+|c3|+|c4|+|c5|)*512 := by
  have hAB : ‖⁅A,B⁆‖ ≤ 8 :=
    (norm_lie_bound A B 2 2 (by norm_num) (by norm_num) hA hB).trans (by norm_num)
  have hAAB : ‖⁅A,⁅A,B⁆⁆‖ ≤ 32 :=
    (norm_lie_bound A _ 2 8 (by norm_num) (by norm_num) hA hAB).trans (by norm_num)
  have hABB : ‖⁅⁅A,B⁆,B⁆‖ ≤ 32 :=
    (norm_lie_bound _ B 8 2 (by norm_num) (by norm_num) hAB hB).trans (by norm_num)
  have hAAAB : ‖⁅A,⁅A,⁅A,B⁆⁆⁆‖ ≤ 128 :=
    (norm_lie_bound A _ 2 32 (by norm_num) (by norm_num) hA hAAB).trans (by norm_num)
  have hAABB : ‖⁅A,⁅⁅A,B⁆,B⁆⁆‖ ≤ 128 :=
    (norm_lie_bound A _ 2 32 (by norm_num) (by norm_num) hA hABB).trans (by norm_num)
  have hABBB : ‖⁅⁅⁅A,B⁆,B⁆,B⁆‖ ≤ 128 :=
    (norm_lie_bound _ B 32 2 (by norm_num) (by norm_num) hABB hB).trans (by norm_num)
  have h0 : ‖⁅A,⁅A,⁅A,⁅A,B⁆⁆⁆⁆‖ ≤ 512 :=
    (norm_lie_bound A _ 2 128 (by norm_num) (by norm_num) hA hAAAB).trans (by norm_num)
  have h1 : ‖⁅A,⁅A,⁅⁅A,B⁆,B⁆⁆⁆‖ ≤ 512 :=
    (norm_lie_bound A _ 2 128 (by norm_num) (by norm_num) hA hAABB).trans (by norm_num)
  have h2 : ‖⁅⁅A,⁅A,B⁆⁆,⁅A,B⁆⁆‖ ≤ 512 :=
    (norm_lie_bound _ _ 32 8 (by norm_num) (by norm_num) hAAB hAB).trans (by norm_num)
  have h3 : ‖⁅A,⁅⁅⁅A,B⁆,B⁆,B⁆⁆‖ ≤ 512 :=
    (norm_lie_bound A _ 2 128 (by norm_num) (by norm_num) hA hABBB).trans (by norm_num)
  have h4 : ‖⁅⁅A,B⁆,⁅⁅A,B⁆,B⁆⁆‖ ≤ 512 :=
    (norm_lie_bound _ _ 8 32 (by norm_num) (by norm_num) hAB hABB).trans (by norm_num)
  have h5 : ‖⁅⁅⁅⁅A,B⁆,B⁆,B⁆,B⁆‖ ≤ 512 :=
    (norm_lie_bound _ B 128 2 (by norm_num) (by norm_num) hABBB hB).trans (by norm_num)
  calc
    _ ≤ _ := norm_six_add_le _ _ _ _ _ _
    _ ≤ |c0| * 512+|c1| * 512+|c2| * 512+|c3| * 512+|c4| * 512+|c5| * 512 := by
      simp only [norm_smul, Real.norm_eq_abs]
      gcongr
    _ = _ := by ring

theorem fourthFifthLie_norm {n : ℕ} (A B : SingleParticle n)
    (hA : ‖A‖ ≤ 2) (hB : ‖B‖ ≤ 2) (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 5/12) :
    ‖fourthFifthLie A B a‖ ≤ (170107/40500 : ℝ) := by
  have hs : a^2 ≤ (25/144 : ℝ) := by nlinarith
  have h0 : |1/24000 - (13/36000)*a - (127/144000)*a^2| ≤ (7159/20736000 : ℝ) := by
    apply abs_le.mpr; constructor <;> nlinarith only [ha,hb,hs,sq_nonneg a]
  have h1 : |-1/6000 + (13/9000)*a + (127/36000)*a^2| ≤ (7159/5184000 : ℝ) := by
    apply abs_le.mpr; constructor <;> nlinarith only [ha,hb,hs,sq_nonneg a]
  have h2 : |-1/12000 + (13/18000)*a - (31/9000)*a^2| ≤ (1273/1296000 : ℝ) := by
    apply abs_le.mpr; constructor <;> nlinarith only [ha,hb,hs,sq_nonneg a]
  have h3 : |1/4000 - (13/6000)*a - (4/1125)*a^2| ≤ (1147/648000 : ℝ) := by
    apply abs_le.mpr; constructor <;> nlinarith only [ha,hb,hs,sq_nonneg a]
  have h4 : |-1/4000 + (13/6000)*a - (31/3000)*a^2| ≤ (1273/432000 : ℝ) := by
    apply abs_le.mpr; constructor <;> nlinarith only [ha,hb,hs,sq_nonneg a]
  have h5 : |-1/6000 + (13/9000)*a + (1/18000)*a^2| ≤ (2017/2592000 : ℝ) := by
    apply abs_le.mpr; constructor <;> nlinarith only [ha,hb,hs,sq_nonneg a]
  have h := fifthLieCombination_norm A B hA hB
    (1/24000 - (13/36000)*a - (127/144000)*a^2)
    (-1/6000 + (13/9000)*a + (127/36000)*a^2)
    (-1/12000 + (13/18000)*a - (31/9000)*a^2)
    (1/4000 - (13/6000)*a - (4/1125)*a^2)
    (-1/4000 + (13/6000)*a - (31/3000)*a^2)
    (-1/6000 + (13/9000)*a + (1/18000)*a^2)
  change ‖fourthFifthLie A B a‖ ≤ _ at h
  linarith

theorem actual_fourth_fifth_norm (n : ℕ) :
    ‖PowerSeries.coeff 5 (coefficientWord
      (realSuzukiGenerators [fieldMatrix n,bondMatrix n] 1)) -
      (1/120 : ℝ) • (fieldMatrix n+bondMatrix n)^5‖ < 5 := by
  rw [actual_fourth_fifth_lie]
  have ha : 0 ≤ Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0 := by
    linarith [(Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale_bounds 0).1]
  have h := fourthFifthLie_norm _ _ (fieldMatrix_norm_le_two n) (bondMatrix_norm_le_two n)
    _ ha first_recursive_scale_lt_five_twelfths.le
  linarith

#print axioms fifthLieCombination_norm
#print axioms fourthFifthLie_norm
#print axioms actual_fourth_fifth_norm
end TrotterConnectedIsingResearch
