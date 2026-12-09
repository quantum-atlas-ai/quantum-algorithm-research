import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalClockCoshMoment
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeNodeGaussClock

/-! The sixth moment of the actual Gaussian--sech clock. Differentiate the
MGF times cos(t/4), avoiding derivatives of its reciprocal at the poles. -/
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

private noncomputable def G6 (t : ℝ) := Real.exp (t^2/16)
private noncomputable def C6 (t : ℝ) := Real.cos ((1/4)*t)
private noncomputable def M6 (t : ℝ) := G6 t/C6 t

private theorem gaussianJet6 : iteratedDeriv 6 G6 0 = 15/512 := by
  have hc : ContDiff ℝ ∞ G6 := by unfold G6; fun_prop
  have hd : deriv G6 = fun x => (1/8)*(x*G6 x) := by
    funext x; unfold G6
    simp (disch := fun_prop) [deriv_fun_pow,deriv_div_const]; ring
  have step (j : ℕ) :
      iteratedDeriv (j+1) G6 0 = (1/8)*∑ i ∈ Finset.range (j+1), j.choose i *
        (if i=1 then (1:ℝ) else 0) * iteratedDeriv (j-i) G6 0 := by
    have cj : ContDiff ℝ (j:ℕ) G6 := hc.of_le (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))
    rw [iteratedDeriv_succ',hd,iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_mul (by fun_prop) cj.contDiffAt]
    apply congrArg (fun v : ℝ => (1/8)*v)
    apply Finset.sum_congr rfl
    intro i _
    rw [iteratedDeriv_fun_id]
    split_ifs <;> simp_all
  have h0 : G6 0=1 := by simp [G6]
  have h2 := step 1
  have h4 := step 3
  have h6 := step 5
  norm_num [Finset.sum_range_succ,Nat.choose,h0] at h2 h4 h6
  linarith

theorem varianceClock_unit_sixth : (∫ u : ℝ, u^6 ∂physicalConvolvedTimeLaw 1) = 511/4096 := by
  have hcm : ContDiffAt ℝ 6 M6 0 := by
    unfold M6 G6 C6
    apply ContDiffAt.div (by fun_prop) (by fun_prop)
    simp
  have hcc : ContDiff ℝ 6 C6 := by unfold C6; fun_prop
  have hG : (fun t => M6 t*C6 t) =ᶠ[𝓝 0] G6 := by
    have hz : C6 0 ≠ 0 := by simp [C6]
    filter_upwards [(hcc.continuous.continuousAt.eventually_ne hz)] with t ht
    exact div_mul_cancel₀ _ ht
  have h := hG.iteratedDeriv_eq 6
  rw [iteratedDeriv_fun_mul hcm hcc.contDiffAt,gaussianJet6] at h
  have hM (j : ℕ) : iteratedDeriv j M6 0 = ∫ u : ℝ, u^j ∂physicalConvolvedTimeLaw 1 := by
    have he : M6 = fun r => Real.exp (r^2/16)/Real.cos (r/4) := by
      funext r; simp only [M6,G6,C6]; congr 2; ring
    rw [he]
    simpa using (physicalClock_tilted_moment (t:=0) (by simp; positivity) j).symm
  have hC (j : ℕ) : iteratedDeriv j C6 0 = (1/4:ℝ)^j * iteratedDeriv j Real.cos 0 := by
    change iteratedDeriv j (fun t : ℝ => Real.cos ((1/4)*t)) 0 = _
    rw [iteratedDeriv_comp_const_mul Real.contDiff_cos]; simp
  have c0 : C6 0=1 := by simp [C6]
  have m0 : M6 0=1 := by simp [M6,C6,G6]
  have c1 : iteratedDeriv 1 C6 0 = 0 := by
    rw [hC,show iteratedDeriv 1 Real.cos = _ from Real.iteratedDeriv_odd_cos 0]; norm_num
  have c2 : iteratedDeriv 2 C6 0 = -1/16 := by
    rw [hC,show iteratedDeriv 2 Real.cos = _ from Real.iteratedDeriv_even_cos 1]; norm_num
  have c3 : iteratedDeriv 3 C6 0 = 0 := by
    rw [hC,show iteratedDeriv 3 Real.cos = _ from Real.iteratedDeriv_odd_cos 1]; norm_num
  have c4 : iteratedDeriv 4 C6 0 = 1/256 := by
    rw [hC,show iteratedDeriv 4 Real.cos = _ from Real.iteratedDeriv_even_cos 2]; norm_num
  have c5 : iteratedDeriv 5 C6 0 = 0 := by
    rw [hC,show iteratedDeriv 5 Real.cos = _ from Real.iteratedDeriv_odd_cos 2]; norm_num
  have c6 : iteratedDeriv 6 C6 0 = -1/4096 := by
    rw [hC,show iteratedDeriv 6 Real.cos = _ from Real.iteratedDeriv_even_cos 3]; norm_num
  norm_num [Finset.sum_range_succ,Nat.choose,c0,c1,c2,c3,c4,c5,c6,m0,hM 2,hM 4,
    hM 6,varianceClock_unit_second,varianceClock_unit_fourth] at h
  linarith

end QuantumAlgorithmResearch.GibbsParentHamiltonian
