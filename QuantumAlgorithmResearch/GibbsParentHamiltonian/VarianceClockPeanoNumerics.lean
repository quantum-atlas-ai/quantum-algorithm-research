import QuantumAlgorithmResearch.GibbsParentHamiltonian.VarianceClockCubicExact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Rational enclosures for the two analytic values used by the signed
Hermite remainder. Bounds on transcendental functions use elementary
inequalities inside Lean, independently of the executable certificate. -/
open Finset
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

private theorem clockCosDouble {y a b : ℝ} (ha : 0≤a) (h : a≤Real.cos y)
    (hb : b≤2*a^2-1) : b≤Real.cos (2*y) := by
  rw [Real.cos_two_mul]
  linarith only [hb,pow_le_pow_left₀ ha h 2]

private theorem clockCoshLower (x : ℝ) :
    1+x^2/2+x^4/24+x^6/720 ≤ Real.cosh x := by
  have h := x.hasSum_cosh.summable.sum_le_tsum (Finset.range 4) (fun j _ => by
    exact div_nonneg (by rw [pow_mul]; positivity) (by positivity))
  rw [← Real.cosh_eq_tsum] at h
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

/-- The fourth primitive of the tilt and the variance pair differ by this quantity. -/
noncomputable def varianceClockAnalyticJ (c : ℝ) : ℝ :=
  (Real.exp (c^2/16)/Real.cos (c/4)-Real.cosh (c*varianceClockRadius))/c^4

theorem varianceClockJ_ThreeFifths : varianceClockAnalyticJ (3/5:ℝ) ≤ (663/200000:ℝ) := by
  have h0 : (49999991416931/50000000000000:ℝ) ≤ Real.cos (3/5120:ℝ) := (show _ ≤ 1-((3/5120:ℝ))^2/2 by norm_num).trans Real.one_sub_sq_div_two_le_cos
  have h1 : (99999931335453/100000000000000:ℝ) ≤ Real.cos (3/2560:ℝ) := by
    rw [show (3/2560:ℝ) = 2*(3/5120:ℝ) by norm_num]
    exact clockCosDouble (by norm_num) h0 (by norm_num)
  have h2 : (49999862670953/50000000000000:ℝ) ≤ Real.cos (3/1280:ℝ) := by
    rw [show (3/1280:ℝ) = 2*(3/2560:ℝ) by norm_num]
    exact clockCosDouble (by norm_num) h1 (by norm_num)
  have h3 : (24999725342283/25000000000000:ℝ) ≤ Real.cos (3/640:ℝ) := by
    rw [show (3/640:ℝ) = 2*(3/1280:ℝ) by norm_num]
    exact clockCosDouble (by norm_num) h2 (by norm_num)
  have h4 : (99995605500667/100000000000000:ℝ) ≤ Real.cos (3/320:ℝ) := by
    rw [show (3/320:ℝ) = 2*(3/640:ℝ) by norm_num]
    exact clockCosDouble (by norm_num) h3 (by norm_num)
  have h5 : (999824223889/1000000000000:ℝ) ≤ Real.cos (3/160:ℝ) := by
    rw [show (3/160:ℝ) = 2*(3/320:ℝ) by norm_num]
    exact clockCosDouble (by norm_num) h4 (by norm_num)
  have h6 : (12491211966881/12500000000000:ℝ) ≤ Real.cos (3/80:ℝ) := by
    rw [show (3/80:ℝ) = 2*(3/160:ℝ) by norm_num]
    exact clockCosDouble (by norm_num) h5 (by norm_num)
  have h7 : (19943776358797/20000000000000:ℝ) ≤ Real.cos (3/40:ℝ) := by
    rw [show (3/40:ℝ) = 2*(3/80:ℝ) by norm_num]
    exact clockCosDouble (by norm_num) h6 (by norm_num)
  have h8 : (19775421544971/20000000000000:ℝ) ≤ Real.cos (3/20:ℝ) := by
    rw [show (3/20:ℝ) = 2*(3/40:ℝ) by norm_num]
    exact clockCosDouble (by norm_num) h7 (by norm_num)
  have he : Real.exp (9/400:ℝ) ≤ (204551006833/200000000000:ℝ) := by
    apply (Real.exp_bound' (x:=(9/400:ℝ)) (n:=7) (by norm_num) (by norm_num) (by decide)).trans
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hd : Real.exp (9/400:ℝ) / Real.cos (3/20:ℝ) ≤ (204551006833/200000000000:ℝ)/(19775421544971/20000000000000:ℝ) := div_le_div₀ (by norm_num) he (by norm_num) h8
  have hc := clockCoshLower ((3/5:ℝ)*varianceClockRadius)
  have hr := varianceClockRadius_sq
  rw [mul_pow,mul_pow,mul_pow,show varianceClockRadius^4=(varianceClockRadius^2)^2 by ring,show varianceClockRadius^6=(varianceClockRadius^2)^3 by ring,hr] at hc
  unfold varianceClockAnalyticJ
  norm_num at hd hc ⊢
  linarith only [hd,hc]

theorem varianceClockJ_SixFifths : varianceClockAnalyticJ (6/5:ℝ) ≤ (35031/10000000:ℝ) := by
  have h0 : (99999931335449/100000000000000:ℝ) ≤ Real.cos (3/2560:ℝ) := (show _ ≤ 1-((3/2560:ℝ))^2/2 by norm_num).trans Real.one_sub_sq_div_two_le_cos
  have h1 : (9999972534189/10000000000000:ℝ) ≤ Real.cos (3/1280:ℝ) := by
    rw [show (3/1280:ℝ) = 2*(3/2560:ℝ) by norm_num]
    exact clockCosDouble (by norm_num) h0 (by norm_num)
  have h2 : (24999725342267/25000000000000:ℝ) ≤ Real.cos (3/640:ℝ) := by
    rw [show (3/640:ℝ) = 2*(3/1280:ℝ) by norm_num]
    exact clockCosDouble (by norm_num) h1 (by norm_num)
  have h3 : (99995605500411/100000000000000:ℝ) ≤ Real.cos (3/320:ℝ) := by
    rw [show (3/320:ℝ) = 2*(3/640:ℝ) by norm_num]
    exact clockCosDouble (by norm_num) h2 (by norm_num)
  have h4 : (24995605596969/25000000000000:ℝ) ≤ Real.cos (3/160:ℝ) := by
    rw [show (3/160:ℝ) = 2*(3/320:ℝ) by norm_num]
    exact clockCosDouble (by norm_num) h3 (by norm_num)
  have h5 : (12491211966369/12500000000000:ℝ) ≤ Real.cos (3/80:ℝ) := by
    rw [show (3/80:ℝ) = 2*(3/160:ℝ) by norm_num]
    exact clockCosDouble (by norm_num) h4 (by norm_num)
  have h6 : (24929720444403/25000000000000:ℝ) ≤ Real.cos (3/40:ℝ) := by
    rw [show (3/40:ℝ) = 2*(3/80:ℝ) by norm_num]
    exact clockCosDouble (by norm_num) h5 (by norm_num)
  have h7 : (98877107659547/100000000000000:ℝ) ≤ Real.cos (3/20:ℝ) := by
    rw [show (3/20:ℝ) = 2*(3/40:ℝ) by norm_num]
    exact clockCosDouble (by norm_num) h6 (by norm_num)
  have h8 : (5970853023897/6250000000000:ℝ) ≤ Real.cos (3/10:ℝ) := by
    rw [show (3/10:ℝ) = 2*(3/20:ℝ) by norm_num]
    exact clockCosDouble (by norm_num) h7 (by norm_num)
  have he : Real.exp (9/100:ℝ) ≤ (1094174283707/1000000000000:ℝ) := by
    apply (Real.exp_bound' (x:=(9/100:ℝ)) (n:=7) (by norm_num) (by norm_num) (by decide)).trans
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hd : Real.exp (9/100:ℝ) / Real.cos (3/10:ℝ) ≤ (1094174283707/1000000000000:ℝ)/(5970853023897/6250000000000:ℝ) := div_le_div₀ (by norm_num) he (by norm_num) h8
  have hc := clockCoshLower ((6/5:ℝ)*varianceClockRadius)
  have hr := varianceClockRadius_sq
  rw [mul_pow,mul_pow,mul_pow,show varianceClockRadius^4=(varianceClockRadius^2)^2 by ring,show varianceClockRadius^6=(varianceClockRadius^2)^3 by ring,hr] at hc
  unfold varianceClockAnalyticJ
  norm_num at hd hc ⊢
  linarith only [hd,hc]

theorem varianceClockPeano_rational_budget :
    62500*(409/382:ℝ)^2*(320/259)*
      (varianceClockAnalyticJ (3/5) + (1/10)*(5/1536) +
        (varianceClockAnalyticJ (6/5) - 5/1536)/(8*(1/10))) ≤ 350 := by
  have h1 := varianceClockJ_ThreeFifths
  have h2 := varianceClockJ_SixFifths
  calc
    _ ≤ 62500*(409/382:ℝ)^2*(320/259)*
      ((663/200000:ℝ) + (1/10)*(5/1536) + ((35031/10000000:ℝ) - 5/1536)/(8*(1/10))) := by gcongr
    _ ≤ _ := by norm_num

end QuantumAlgorithmResearch.GibbsParentHamiltonian
