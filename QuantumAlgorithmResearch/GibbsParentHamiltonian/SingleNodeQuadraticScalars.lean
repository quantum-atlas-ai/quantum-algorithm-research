import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingTenthScalars

/-!
# Single-node comparison budgets that vanish quadratically in the local scale

Keep the numerator in the actual local rate, bounding only the denominator
uniformly on the one-tenth window. The resulting bounds remain valid at zero
without dividing by the locality parameter. The Gaussian moment estimate uses
a nonnegative decomposition of its signed difference of exponentials.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

private theorem singleNode_sqrt_two_upper : Real.sqrt 2 ≤ (99/70 : ℝ) := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg (2:ℝ)]

/-- The dimensionless sharp rate is at most three times the actual local scale. -/
theorem singleNode_scaled_rate_le_three_x (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k:ℝ)*K ≤ 1/10) :
    |β| * noncommutingPauliSharpRate β K k ≤ 3*(|β| * (k:ℝ)*K) := by
  have hrad : |β| * (k:ℝ)*K < 2 := by linarith
  have hx0 : 0 ≤ |β| * (k:ℝ)*K := by positivity
  have hd : 0 < 1-|β| * (k:ℝ)*K/2 := by linarith
  have hs : 2*Real.sqrt 2 ≤ 3*(1-|β| * (k:ℝ)*K/2) := by
    linarith [singleNode_sqrt_two_upper]
  have hnum := mul_le_mul_of_nonneg_right hs hx0
  unfold noncommutingPauliSharpRate
  rw [noncommutingSharpGradientRate_eq β K hK0 k hrad]
  unfold noncommutingPauliLocalModularConstant
  calc
    _ = (2*Real.sqrt 2*(|β| * (k:ℝ)*K))/(1-|β| * (k:ℝ)*K/2) := by
      rw [div_eq_mul_inv]; ring
    _ ≤ _ := (div_le_iff₀ hd).mpr (by linarith)

private theorem singleNode_sech_coefficient {a B : ℝ} (ha : a ≤ 3/10)
    (hb0 : 0 ≤ B) (hb : B ≤ 21/10) :
    4/Real.pi^2 * (B^2/(Real.pi-a) + Real.sqrt 2*B/(2*Real.pi-a)) ≤ 5/6 := by
  have hp : (157/50 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d2]
  have hp2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 157/50) hp 2
  have hd1 : (71/25 : ℝ) ≤ Real.pi-a := by linarith
  have hd2 : (299/50 : ℝ) ≤ 2*Real.pi-a := by linarith
  have hpi : 0 < Real.pi^2 := pow_pos Real.pi_pos _
  have hd1p : 0 < Real.pi-a := by linarith
  have hd2p : 0 < 2*Real.pi-a := by linarith
  have h1 : B^2/(Real.pi-a) ≤ (21/10:ℝ)^2/(71/25) :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hb0 hb 2) hd1p.le).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hd1)
  have h2 : Real.sqrt 2*B/(2*Real.pi-a) ≤ ((99/70:ℝ)*(21/10))/(299/50) :=
    (div_le_div_of_nonneg_right
      (mul_le_mul singleNode_sqrt_two_upper hb hb0 (by norm_num)) hd2p.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd2)
  have hp' : 4/Real.pi^2 ≤ (4:ℝ)/(157/50)^2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
  have hsum : 0 ≤ B^2/(Real.pi-a) + Real.sqrt 2*B/(2*Real.pi-a) := by positivity
  exact (mul_le_mul hp' (add_le_add h1 h2) hsum (by norm_num)).trans (by norm_num)

/-- The integrated even-time sech error is proportional to the square of the
actual local scale, not to the squared endpoint of the one-tenth window. -/
theorem singleNode_sechError_le_xsq (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k:ℝ)*K ≤ 1/10) :
    noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k) ≤
      (15/2:ℝ)*(|β| * (k:ℝ)*K)^2 := by
  let κ := noncommutingPauliSharpRate β K k
  let a := |β| * κ
  let B := noncommutingEvenGaussianRatio β κ
  have hk0 : 0 ≤ κ := noncommutingPauliSharpRate_nonneg β K k
  have ha0 : 0 ≤ a := mul_nonneg (abs_nonneg _) hk0
  have ha : a ≤ (3/10:ℝ) := noncommutingPauliSharpRate_scaled_le_three_tenths β K hK0 k hsmall
  have hη : etaCentered β κ < 1 := by
    linarith [etaCentered_le_oneTenth_budget β κ hk0 ha]
  have hb0 : 0 ≤ B := (noncommutingEvenGaussianRatio_pos β κ hη).le
  have hb : B ≤ (21/10:ℝ) := noncommutingEvenGaussianRatio_le_oneTenth_budget β κ hk0 ha
  have hcoef := singleNode_sech_coefficient ha hb0 hb
  have hrate : a ≤ 3*(|β| * (k:ℝ)*K) := singleNode_scaled_rate_le_three_x β K hK0 k hsmall
  have hsq := pow_le_pow_left₀ ha0 hrate 2
  change 4*a^2/Real.pi^2*(B^2/(Real.pi-a) + Real.sqrt 2*B/(2*Real.pi-a)) ≤ _
  calc
    _ = a^2*(4/Real.pi^2*(B^2/(Real.pi-a) + Real.sqrt 2*B/(2*Real.pi-a))) := by ring
    _ ≤ a^2*(5/6) := mul_le_mul_of_nonneg_left hcoef (sq_nonneg a)
    _ ≤ _ := by linarith

private theorem singleNode_exp_increment (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/21) :
    Real.exp t - 1 ≤ (21/20:ℝ)*t := by
  have he := Real.exp_bound_div_one_sub_of_interval ht (by linarith : t < 1)
  have hg : 1/(1-t) ≤ 1+(21/20:ℝ)*t := by
    apply (div_le_iff₀ (by linarith : 0 < 1-t)).mpr
    nlinarith [mul_nonneg ht (show 0 ≤ 1/21-t by linarith)]
  linarith

/-- Bound the whole Gaussian MGF difference by the square of the local
scale. The identity behind this bound never subtracts two positive budgets. -/
theorem singleNode_gaussianMoment_le_xsq (x z : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1/10)
    (hz0 : 0 ≤ z) (hz : z ≤ 9*x^2/16) :
    (369/40:ℝ)*(Real.exp (9*z) + Real.exp z - 2*Real.exp (4*z)) ≤
      (25/2:ℝ)*x^2 := by
  have hx2 := pow_le_pow_left₀ hx0 hx 2
  have hz' : z ≤ (9/1600:ℝ) := by linarith
  have hv := singleNode_exp_increment z hz0 (by linarith)
  have h8 := singleNode_exp_increment (8*z) (by linarith) (by linarith)
  have h4 := singleNode_exp_increment (4*z) (by linarith) (by linarith)
  have hplus : Real.exp (8*z)+1 ≤ (41/20:ℝ) := by linarith
  have hv0 : 0 ≤ Real.exp z-1 := sub_nonneg.mpr (Real.one_le_exp hz0)
  have h40 : 0 ≤ Real.exp (4*z)-1 := sub_nonneg.mpr (Real.one_le_exp (by linarith))
  have h4' : Real.exp (4*z)-1 ≤ (21/5:ℝ)*z := by linarith
  have hs := pow_le_pow_left₀ h40 h4' 2
  have hprod := mul_le_mul hplus hv hv0 (by norm_num : (0:ℝ) ≤ 41/20)
  have hzz := mul_le_mul_of_nonneg_right hz' hz0
  have hi9 : Real.exp (9*z) = Real.exp (8*z)*Real.exp z := by
    rw [← Real.exp_add]; congr 1; ring
  have hi8 : Real.exp (8*z) = Real.exp (4*z)^2 := by
    rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hm : Real.exp (9*z) + Real.exp z - 2*Real.exp (4*z) ≤ (23/10:ℝ)*z := by
    calc
      _ = (Real.exp (8*z)+1)*(Real.exp z-1) + (Real.exp (4*z)-1)^2 := by
        rw [hi9]; linarith
      _ ≤ _ := by nlinarith
  nlinarith [sq_nonneg x]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
