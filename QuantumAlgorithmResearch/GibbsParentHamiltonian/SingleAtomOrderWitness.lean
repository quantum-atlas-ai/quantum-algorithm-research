module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

@[expose] public section

/-!
# Quadratic coefficient of a scalar single-atom witness

The observable energies are abstract scalar functions here. The supplied
limits and the given mixing formula, rather than any assumed identification
with a physical Hamiltonian, imply the nonzero second-order relative error.
-/
open Filter Set
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable def singleAtomWitnessChi (β : ℝ) : ℝ := Real.exp (-(β^2)) / Real.cosh β

noncomputable def singleAtomWitnessDamped (p q : ℝ → ℝ) (β : ℝ) : ℝ :=
  p β + (1-singleAtomWitnessChi β)/2*(q β - p β)

private theorem witness_cosh_quot :
    Tendsto (fun b : ℝ => (Real.cosh b - 1)/b^2) (𝓝[>] 0) (𝓝 (1/2 : ℝ)) := by
  have hs : Tendsto (fun b : ℝ => Real.sinh b / b) (𝓝[>] 0) (𝓝 1) := by
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using
      (Real.hasDerivAt_sinh (0:ℝ)).tendsto_slope_zero_right
  have hc : Tendsto Real.cosh (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa using (Real.continuous_cosh.tendsto 0).mono_left (nhdsWithin_le_nhds)
  have h := (hs.pow 2).div (hc.add (tendsto_const_nhds (x := (1:ℝ)))) (by norm_num)
  have he : (fun b : ℝ => (Real.sinh b / b)^2 / (Real.cosh b + 1)) =ᶠ[𝓝[>] 0]
      (fun b => (Real.cosh b - 1)/b^2) := by
    filter_upwards [self_mem_nhdsWithin] with b hb
    have hb0 : b ≠ 0 := ne_of_gt hb
    have hc0 : Real.cosh b + 1 ≠ 0 := by positivity
    have heq : Real.sinh b ^ 2 = (Real.cosh b-1)*(Real.cosh b+1) := by
      nlinarith only [Real.cosh_sq_sub_sinh_sq b]
    simp only [div_pow, heq]
    field_simp [hb0, hc0]
  convert h.congr' he using 1
  norm_num

/-- The factor `1 - exp(-β²)/cosh β` has coefficient three halves. -/
theorem singleAtomWitnessChi_quadratic :
    Tendsto (fun b : ℝ => (1-singleAtomWitnessChi b)/b^2) (𝓝[>] 0) (𝓝 (3/2 : ℝ)) := by
  have hid : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun b : ℝ => b^2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hid.pow 2, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with b hb
    change 0 < b^2
    exact pow_pos (show 0 < b from hb) 2
  have hd : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp)
  have he : Tendsto (fun u : ℝ => (Real.exp (-u)-1)/u) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero_right
  have hc : Tendsto Real.cosh (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa using (Real.continuous_cosh.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := (witness_cosh_quot.sub (he.comp hs)).div hc (by norm_num)
  have hfun : (fun b : ℝ => ((Real.cosh b-1)/b^2 - (Real.exp (-(b^2))-1)/b^2) /
        Real.cosh b) =ᶠ[𝓝[>] 0] (fun b => (1-singleAtomWitnessChi b)/b^2) := by
    filter_upwards [self_mem_nhdsWithin] with b hb
    have hb0 : b ≠ 0 := ne_of_gt hb
    dsimp [singleAtomWitnessChi]
    field_simp [hb0, (Real.cosh_pos b).ne']
    ring
  convert h.congr' hfun using 1
  norm_num

/-- Right-hand scalar asymptotic. No rate of convergence of either energy
is required: their shared factor cancels in the exact mixing formula. -/
theorem singleAtomWitness_relative_quadratic
    (p q : ℝ → ℝ) {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hp : Tendsto p (𝓝[>] 0) (𝓝 p₀)) (hq : Tendsto q (𝓝[>] 0) (𝓝 (2*p₀))) :
    Tendsto (fun b : ℝ => (p b / singleAtomWitnessDamped p q b - 1) / b^2)
      (𝓝[>] 0) (𝓝 (-3/4 : ℝ)) := by
  let g := singleAtomWitnessDamped p q
  have hid : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hc : Tendsto singleAtomWitnessChi (𝓝[>] 0) (𝓝 1) := by
    have he := (Real.continuous_exp.tendsto (-(0^2))).comp ((hid.pow 2).neg)
    have hd : Tendsto Real.cosh (𝓝[>] (0:ℝ)) (𝓝 (Real.cosh 0)) :=
      (Real.continuous_cosh.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa [singleAtomWitnessChi, Function.comp_def, Pi.div_def] using! he.div hd (by norm_num)
  have hg : Tendsto g (𝓝[>] 0) (𝓝 p₀) := by
    have ha := (((tendsto_const_nhds (x := (1:ℝ))).sub hc).div
      (tendsto_const_nhds (x := (2:ℝ))) (by norm_num)).mul (hq.sub hp)
    simpa [g, singleAtomWitnessDamped, Pi.div_def, Pi.add_def, Pi.mul_def, Pi.sub_def] using! hp.add ha
  have h := ((singleAtomWitnessChi_quadratic.neg.div (tendsto_const_nhds (x := (2:ℝ)))
    (by norm_num)).mul ((hq.sub hp).div hg hp₀.ne'))
  have hn : ∀ᶠ b in 𝓝[>] 0, g b ≠ 0 := hg.eventually_ne hp₀.ne'
  have heq : (fun b : ℝ => (-((1-singleAtomWitnessChi b)/b^2)/2) * ((q b-p b)/g b))
      =ᶠ[𝓝[>] 0] (fun b => (p b/g b-1)/b^2) := by
    filter_upwards [self_mem_nhdsWithin, hn] with b hb hgb
    have hb0 : b ≠ 0 := ne_of_gt hb
    field_simp [hb0, hgb]
    dsimp only [g, singleAtomWitnessDamped]
    ring
  convert h.congr' heq using 1
  congr 1
  field_simp [hp₀.ne']
  ring

/-- In the locality coordinate `x = 2β` the coefficient is minus three sixteenths. -/
theorem singleAtomWitness_relative_quadratic_rescaled
    (p q : ℝ → ℝ) {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hp : Tendsto p (𝓝[>] 0) (𝓝 p₀)) (hq : Tendsto q (𝓝[>] 0) (𝓝 (2*p₀))) :
    Tendsto (fun x : ℝ => (p (x/2) / singleAtomWitnessDamped p q (x/2) - 1) / x^2)
      (𝓝[>] 0) (𝓝 (-3/16 : ℝ)) := by
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hx : Tendsto (fun x : ℝ => x/2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [Pi.div_def, zero_div] using
        hid.div (tendsto_const_nhds (x := (2:ℝ))) (by norm_num)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change 0 < x/2
      exact div_pos (show 0 < x from hx) (by norm_num)
  have h := ((singleAtomWitness_relative_quadratic p q hp₀ hp hq).comp hx).div
    (tendsto_const_nhds (x := (4:ℝ))) (by norm_num)
  convert h using 1
  · funext x
    dsimp
    ring
  · norm_num

end QuantumAlgorithmResearch.GibbsParentHamiltonian
