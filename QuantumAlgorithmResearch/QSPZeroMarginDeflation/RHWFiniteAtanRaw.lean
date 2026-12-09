import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFiniteAtanSeries
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFiniteAtanReduction
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicPiScans
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem assembled_value (r : RHWAtanReduction) (p t : GaussianLogFraction)
    (hp : 0<p.denominator) (ht : 0<t.denominator) :
    (((r.quarters:ℤ)*p.numerator*(t.denominator:ℤ)+4*(p.denominator:ℤ)*r.direction*t.numerator:ℤ):ℝ)/
      ((4*p.denominator*t.denominator:ℕ):ℝ)=
      (r.quarters:ℝ)*((p.numerator:ℝ)/p.denominator)/4+
        (r.direction:ℝ)*((t.numerator:ℝ)/t.denominator) := by
  have hp' : (p.denominator:ℝ)≠0 := by positivity
  have ht' : (t.denominator:ℝ)≠0 := by positivity
  push_cast
  field_simp

private theorem linear_error (q v P T α δ : ℝ) (hq : 0≤q) (hq1 : q≤4)
    (hv : |v|=1) (_hδ : 0≤δ) (hP : |P-Real.pi|≤δ) (hT : |T-α|≤δ) :
    |q*P/4+v*T-(q*Real.pi/4+v*α)|≤δ+δ := by
  have hq' : |q/4|≤1 := by rw [abs_of_nonneg (by positivity)]; linarith
  calc
    _ = |q/4*(P-Real.pi)+v*(T-α)| := by congr 1; ring
    _ ≤ |q/4*(P-Real.pi)|+|v*(T-α)| := abs_add_le _ _
    _ = |q/4| *|P-Real.pi|+|v| *|T-α| := by rw [abs_mul,abs_mul]
    _ ≤ 1*δ+1*δ := add_le_add (mul_le_mul hq' hP (abs_nonneg _) (by norm_num))
      (by rw [hv]; exact mul_le_mul_of_nonneg_left hT (by norm_num))
    _ = _ := by ring

private theorem double_error_budget (s : ℕ) :
    1/(2:ℝ)^(s+3)+1/(2:ℝ)^(s+3)≤1/(2:ℝ)^(s+1) := by
  rw [show s+3=(s+1)+2 by omega,pow_add]
  norm_num
  have h : 0<(2:ℝ)^(s+1) := by positivity
  field_simp
  norm_num

/-- G625: the actual finite pi and Taylor values produce the rational angle. -/
theorem rhw_finite_atan_raw_certificate (a : ℤ) (D s : ℕ) (hD : 0<D) :
    let out := rhwAtanRaw a D s
    0<out.denominator ∧
      |(out.numerator:ℝ)/out.denominator-Real.arctan ((a:ℝ)/D)|≤1/(2:ℝ)^(s+1) := by
  let r := rhwAtanReduce a.natAbs D
  let t := rhwAtanSeries r.numerator r.denominator (s+3)
  let p := (gaussianScanPi (s+3)).value.value
  have hr := rhw_finite_atan_reduction_certificate a.natAbs D hD
  have ht : 0<t.denominator := (rhw_finite_atan_series_certificate _ _ _ hr.1).1
  have hpEq : p=gaussianIntegerPi (s+3) := by
    dsimp only [p]
    rw [gaussian_scan_pi_value,(gaussian_counted_pi_correct _).1]
  have hpi : 0<p.denominator ∧
      |(p.numerator:ℝ)/p.denominator-Real.pi|≤1/(2:ℝ)^((s+3)+2) := by
    rw [hpEq]
    exact ⟨(gaussian_integer_pi_correct _).1,(gaussian_integer_pi_correct _).2.2.2.2⟩
  have hpErr : |(p.numerator:ℝ)/p.denominator-Real.pi|≤1/(2:ℝ)^(s+3) :=
    hpi.2.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))
  have htErr : |(t.numerator:ℝ)/t.denominator-Real.arctan ((r.numerator:ℝ)/r.denominator)|≤1/(2:ℝ)^(s+3) :=
    (rhw_finite_atan_series_error _ _ _ hr.1 hr.2.1).trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))
  have hq : r.quarters≤4 := by dsimp [r,rhwAtanReduce]; split_ifs <;> norm_num
  have hd : |(r.direction:ℝ)|=1 := by dsimp [r,rhwAtanReduce]; split_ifs <;> norm_num
  let F : ℝ := (r.quarters:ℝ)*((p.numerator:ℝ)/p.denominator)/4+
    (r.direction:ℝ)*((t.numerator:ℝ)/t.denominator)
  have hbase : |F-Real.arctan ((a.natAbs:ℝ)/D)|≤1/(2:ℝ)^(s+1) := by
    rw [hr.2.2]
    exact (linear_error _ _ _ _ _ _ (by positivity) (by exact_mod_cast hq) hd
      (by positivity) hpErr htErr).trans (double_error_budget s)
  have hval := assembled_value r p t hpi.1 ht
  have habs : (a.natAbs:ℝ)=|(a:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
  refine ⟨?_,?_⟩
  · change 0<4*p.denominator*t.denominator
    exact Nat.mul_pos (Nat.mul_pos (by decide) hpi.1) ht
  · change |((if a<0 then -((r.quarters:ℤ)*p.numerator*(t.denominator:ℤ)+
          4*(p.denominator:ℤ)*r.direction*t.numerator) else
          (r.quarters:ℤ)*p.numerator*(t.denominator:ℤ)+
          4*(p.denominator:ℤ)*r.direction*t.numerator:ℤ):ℝ)/
          ((4*p.denominator*t.denominator:ℕ):ℝ)-Real.arctan ((a:ℝ)/D)|≤_
    by_cases ha : a<0
    · rw [if_pos ha,Int.cast_neg,neg_div,hval]
      have haR : (a:ℝ)<0 := by exact_mod_cast ha
      have he : (a:ℝ)=-(a.natAbs:ℝ) := by rw [habs,abs_of_neg haR]; ring
      rw [he,neg_div,Real.arctan_neg]
      change |-F- -Real.arctan ((a.natAbs:ℝ)/D)|≤_
      rw [show -F- -Real.arctan ((a.natAbs:ℝ)/D)=-(F-Real.arctan ((a.natAbs:ℝ)/D)) by ring,abs_neg]
      exact hbase
    · rw [if_neg ha,hval]
      have haR : (0:ℝ)≤a := by exact_mod_cast (le_of_not_gt ha)
      rw [habs,abs_of_nonneg haR] at hbase
      exact hbase

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
