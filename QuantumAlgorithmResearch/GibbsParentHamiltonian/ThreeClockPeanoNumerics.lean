import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeNodeGaussClock
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Rational trigonometric and exponential enclosures for the signed order-six
comparison. Rounded rationals serve only as candidate lower or upper bounds;
each one is checked in Lean. -/
open Finset
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable def threeClockAnalyticJ (c : ℝ) : ℝ :=
  (Real.exp (c^2/16)/Real.cos (c/4) - (20/29 + (9/29)*Real.cosh (c*threeGaussRadius)))/c^6

private theorem cosDouble {x a b : ℝ} (ha : 0 ≤ a) (hc : a ≤ Real.cos x) (hb : b ≤ 2*a^2-1) :
    b ≤ Real.cos (2*x) := by
  rw [Real.cos_two_mul]
  linarith only [pow_le_pow_left₀ ha hc 2,hb]

private theorem cosLower :
    (988771077935729080756003/1000000000000000000000000:ℝ) ≤ Real.cos (3/20) ∧
    (955336489124367263588510/1000000000000000000000000:ℝ) ≤ Real.cos (3/10) := by
  have h0 : (999999999832361936569213/1000000000000000000000000:ℝ) ≤ Real.cos (3/163840:ℝ) :=
    (show _ ≤ 1-(3/163840:ℝ)^2/2 by norm_num).trans Real.one_sub_sq_div_two_le_cos
  have h1 : (999999999329447746333057/1000000000000000000000000:ℝ) ≤ Real.cos (3/81920:ℝ) := by
    rw [show (3/81920:ℝ)=2*(3/163840:ℝ) by norm_num]
    exact cosDouble (by norm_num) h0 (by norm_num)
  have h2 : (999999997317790986231508/1000000000000000000000000:ℝ) ≤ Real.cos (3/40960:ℝ) := by
    rw [show (3/40960:ℝ)=2*(3/81920:ℝ) by norm_num]
    exact cosDouble (by norm_num) h1 (by norm_num)
  have h3 : (999999989271163959314522/1000000000000000000000000:ℝ) ≤ Real.cos (3/20480:ℝ) := by
    rw [show (3/20480:ℝ)=2*(3/40960:ℝ) by norm_num]
    exact cosDouble (by norm_num) h2 (by norm_num)
  have h4 : (999999957084656067473933/1000000000000000000000000:ℝ) ≤ Real.cos (3/10240:ℝ) := by
    rw [show (3/10240:ℝ)=2*(3/20480:ℝ) by norm_num]
    exact cosDouble (by norm_num) h3 (by norm_num)
  have h5 : (999999828338627953349221/1000000000000000000000000:ℝ) ≤ Real.cos (3/5120:ℝ) := by
    rw [show (3/5120:ℝ)=2*(3/10240:ℝ) by norm_num]
    exact cosDouble (by norm_num) h4 (by norm_num)
  have h6 : (999999313354570748650189/1000000000000000000000000:ℝ) ≤ Real.cos (3/2560:ℝ) := by
    rw [show (3/2560:ℝ)=2*(3/5120:ℝ) by norm_num]
    exact cosDouble (by norm_num) h5 (by norm_num)
  have h7 : (999997253419225958491779/1000000000000000000000000:ℝ) ≤ Real.cos (3/1280:ℝ) := by
    rw [show (3/1280:ℝ)=2*(3/2560:ℝ) by norm_num]
    exact cosDouble (by norm_num) h6 (by norm_num)
  have h8 : (999989013691991245863784/1000000000000000000000000:ℝ) ≤ Real.cos (3/640:ℝ) := by
    rw [show (3/640:ℝ)=2*(3/1280:ℝ) by norm_num]
    exact cosDouble (by norm_num) h7 (by norm_num)
  have h9 : (999956055009362910781566/1000000000000000000000000:ℝ) ≤ Real.cos (3/320:ℝ) := by
    rw [show (3/320:ℝ)=2*(3/640:ℝ) by norm_num]
    exact cosDouble (by norm_num) h8 (by norm_num)
  have h10 : (999824223899776047313982/1000000000000000000000000:ℝ) ≤ Real.cos (3/160:ℝ) := by
    rw [show (3/160:ℝ)=2*(3/320:ℝ) by norm_num]
    exact cosDouble (by norm_num) h9 (by norm_num)
  have h11 : (999296957393579009138047/1000000000000000000000000:ℝ) ≤ Real.cos (3/80:ℝ) := by
    rw [show (3/80:ℝ)=2*(3/160:ℝ) by norm_num]
    exact cosDouble (by norm_num) h10 (by norm_num)
  have h12 : (997188818112128922992711/1000000000000000000000000:ℝ) ≤ Real.cos (3/40:ℝ) := by
    rw [show (3/40:ℝ)=2*(3/80:ℝ) by norm_num]
    exact cosDouble (by norm_num) h11 (by norm_num)
  have h13 : (988771077935729080756003/1000000000000000000000000:ℝ) ≤ Real.cos (3/20:ℝ) := by
    rw [show (3/20:ℝ)=2*(3/40:ℝ) by norm_num]
    exact cosDouble (by norm_num) h12 (by norm_num)
  have h14 : (955336489124367263588510/1000000000000000000000000:ℝ) ≤ Real.cos (3/10:ℝ) := by
    rw [show (3/10:ℝ)=2*(3/20:ℝ) by norm_num]
    exact cosDouble (by norm_num) h13 (by norm_num)
  exact ⟨h13,h14⟩

private theorem coshLower (x : ℝ) :
    (∑ j ∈ Finset.range 7, x^(2*j) / ((2*j).factorial:ℝ)) ≤ Real.cosh x := by
  have h := x.hasSum_cosh.summable.sum_le_tsum (Finset.range 7) (fun j _ => by
    exact div_nonneg (by rw [pow_mul]; positivity) (by positivity))
  rwa [← Real.cosh_eq_tsum] at h

private theorem J_threeFifths : threeClockAnalyticJ (3/5) ≤ (797777/10000000000:ℝ) := by
  have he : Real.exp (9/400:ℝ) ≤ (10227550341647/10000000000000:ℝ) := by
    apply (Real.exp_bound' (x:=(9/400:ℝ)) (n:=10) (by norm_num) (by norm_num) (by decide)).trans
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hd := div_le_div₀ (by norm_num : (0:ℝ)≤10227550341647/10000000000000) he (by norm_num) cosLower.1
  have hh := coshLower ((3/5:ℝ)*threeGaussRadius)
  have hsq (k : ℕ) : ((3/5:ℝ)*threeGaussRadius)^(2*k) = (((3/5:ℝ)^2)*(29/48))^k := by
    rw [pow_mul,mul_pow,threeGaussRadius_sq]
  simp only [hsq] at hh
  unfold threeClockAnalyticJ
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh hd ⊢
  linarith only [hd,hh]

private theorem J_sixFifths : threeClockAnalyticJ (6/5) ≤ (846938/10000000000:ℝ) := by
  have he : Real.exp (9/100:ℝ) ≤ (10941742837055/10000000000000:ℝ) := by
    apply (Real.exp_bound' (x:=(9/100:ℝ)) (n:=10) (by norm_num) (by norm_num) (by decide)).trans
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hd := div_le_div₀ (by norm_num : (0:ℝ)≤10941742837055/10000000000000) he (by norm_num) cosLower.2
  have hh := coshLower ((6/5:ℝ)*threeGaussRadius)
  have hsq (k : ℕ) : ((6/5:ℝ)*threeGaussRadius)^(2*k) = (((6/5:ℝ)^2)*(29/48))^k := by
    rw [pow_mul,mul_pow,threeGaussRadius_sq]
  simp only [hsq] at hh
  unfold threeClockAnalyticJ
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh hd ⊢
  linarith only [hd,hh]

/-- In original-parent units the three-node coefficient is below 4273.
The derivative coefficient is kept separate for reuse with other models. -/
theorem threeClockPeano_rational_budget :
    31524900*(409/382:ℝ)^2*(320/259)*
      (threeClockAnalyticJ (3/5)+(1/10)*(173/2211840)+
      (threeClockAnalyticJ (6/5)-173/2211840)/(8*(1/10))) ≤ 4273 := by
  have h1 := J_threeFifths
  have h2 := J_sixFifths
  calc
    _ ≤ 31524900*(409/382:ℝ)^2*(320/259)*((797777/10000000000:ℝ) + (1/10)*(173/2211840) +
      ((846938/10000000000:ℝ)-173/2211840)/(8*(1/10))) := by gcongr
    _ ≤ _ := by norm_num

#print axioms threeClockPeano_rational_budget
end QuantumAlgorithmResearch.GibbsParentHamiltonian
