module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# A necessary second-order error for both test directions

The scalar hypotheses encode the two extreme Rayleigh directions. There is
no assertion here that a particular physical block or rotation has been
identified. The weight may depend on the temperature and drops out of the
bound. Normalizing by `B/A` avoids assuming a limit for the energy scale.
-/
open Filter Set
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable def singleAtomWitnessLow (A B χ : ℝ) : ℝ := (A+B)/2 - χ*(B-A)/2
noncomputable def singleAtomWitnessHigh (A B χ : ℝ) : ℝ := (A+B)/2 + χ*(B-A)/2
noncomputable def singleAtomMinimaxBound (r χ : ℝ) : ℝ :=
  ((r^2-1)*(1-χ)) / ((r+1)^2 - χ*(r-1)^2)

/-- The two necessary Rayleigh inequalities already constrain the relative
error, irrespective of how the common atom weight was selected. -/
theorem singleAtomMinimax_necessary {A B χ c ε : ℝ}
    (hA : 0 < A) (hAB : A < B) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1)
    (hl : (1-ε)*singleAtomWitnessLow A B χ ≤ c*A)
    (hu : c*B ≤ (1+ε)*singleAtomWitnessHigh A B χ) :
    (B*singleAtomWitnessLow A B χ - A*singleAtomWitnessHigh A B χ) /
        (B*singleAtomWitnessLow A B χ + A*singleAtomWitnessHigh A B χ) ≤ ε := by
  have hB := hA.trans hAB
  have hgA : 0 < singleAtomWitnessLow A B χ := by
    unfold singleAtomWitnessLow
    nlinarith only [hA, mul_nonneg (sub_nonneg.mpr hχ1) (sub_nonneg.mpr hAB.le)]
  have hgB : 0 < singleAtomWitnessHigh A B χ := by
    unfold singleAtomWitnessHigh
    nlinarith only [hA,hB,mul_nonneg hχ0 (sub_nonneg.mpr hAB.le)]
  apply (div_le_iff₀ (add_pos (mul_pos hB hgA) (mul_pos hA hgB))).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hl hB.le, mul_le_mul_of_nonneg_left hu hA.le]

/-- The exact normalized bound only involves the ratio of extremal energies. -/
theorem singleAtomMinimax_normalize {A B χ : ℝ} (hA : 0 < A) :
    (B*singleAtomWitnessLow A B χ - A*singleAtomWitnessHigh A B χ) /
        (B*singleAtomWitnessLow A B χ + A*singleAtomWitnessHigh A B χ) =
      singleAtomMinimaxBound (B/A) χ := by
  let r := B/A
  have hh : B = A*r := by dsimp [r]; field_simp
  change _ = singleAtomMinimaxBound r χ
  have hn : B*singleAtomWitnessLow A B χ - A*singleAtomWitnessHigh A B χ =
      (A^2/2)*((r^2-1)*(1-χ)) := by
    unfold singleAtomWitnessLow singleAtomWitnessHigh
    rw [hh]; ring
  have hd : B*singleAtomWitnessLow A B χ + A*singleAtomWitnessHigh A B χ =
      (A^2/2)*((r+1)^2 - χ*(r-1)^2) := by
    unfold singleAtomWitnessLow singleAtomWitnessHigh
    rw [hh]; ring
  rw [hn, hd, singleAtomMinimaxBound]
  exact mul_div_mul_left _ _ (by positivity : A^2/2 ≠ 0)

/-- In β units the necessary relative error has a positive quadratic
coefficient. Only the ratio limit and the overlap expansion are required. -/
theorem singleAtomMinimax_quadratic (r χ : ℝ → ℝ)
    (hr : Tendsto r (𝓝[>] 0) (𝓝 2))
    (hχ : Tendsto (fun b : ℝ => (1-χ b)/b^2) (𝓝[>] 0) (𝓝 (3/2 : ℝ))) :
    Tendsto (fun b : ℝ => singleAtomMinimaxBound (r b) (χ b)/b^2)
      (𝓝[>] 0) (𝓝 (9/16 : ℝ)) := by
  have hid : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun b : ℝ => b^2) (𝓝[>] 0) (𝓝 0) := by simpa using hid.pow 2
  have hc0 : Tendsto (fun b : ℝ => 1-χ b) (𝓝[>] 0) (𝓝 0) := by
    have he : (fun b : ℝ => ((1-χ b)/b^2)*b^2) =ᶠ[𝓝[>] 0] (fun b => 1-χ b) := by
      filter_upwards [self_mem_nhdsWithin] with b hb
      exact div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hb))
    simpa using (hχ.mul hs).congr' he
  have hc : Tendsto χ (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hc0
  have hden := ((hr.add (tendsto_const_nhds (x := (1:ℝ)))).pow 2).sub
    (hc.mul ((hr.sub (tendsto_const_nhds (x := (1:ℝ)))).pow 2))
  have hn := ((hr.pow 2).sub (tendsto_const_nhds (x := (1:ℝ)))).mul hχ
  have h := hn.div hden (by norm_num)
  convert h using 1
  · funext b
    dsimp [singleAtomMinimaxBound]
    ring
  · norm_num

/-- The change of locality coordinate `x=2β` divides the coefficient by four. -/
theorem singleAtomMinimax_quadratic_rescaled (r χ : ℝ → ℝ)
    (hr : Tendsto r (𝓝[>] 0) (𝓝 2))
    (hχ : Tendsto (fun b : ℝ => (1-χ b)/b^2) (𝓝[>] 0) (𝓝 (3/2 : ℝ))) :
    Tendsto (fun x : ℝ => singleAtomMinimaxBound (r (x/2)) (χ (x/2))/x^2)
      (𝓝[>] 0) (𝓝 (9/64 : ℝ)) := by
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hx : Tendsto (fun x : ℝ => x/2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [Pi.div_def, zero_div] using
        hid.div (tendsto_const_nhds (x := (2:ℝ))) (by norm_num)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change 0 < x/2
      exact div_pos (show 0 < x from hx) (by norm_num)
  have h := ((singleAtomMinimax_quadratic r χ hr hχ).comp hx).div
    (tendsto_const_nhds (x := (4:ℝ))) (by norm_num)
  convert h using 1
  · funext x
    dsimp
    ring
  · norm_num

/-- Any tolerance satisfying both test directions, even with a variable
weight, eventually exceeds every strict sub-coefficient of `9/16` times β². -/
theorem singleAtomMinimax_eventual_obstruction (A B χ c ε : ℝ → ℝ)
    (hr : Tendsto (fun b : ℝ => B b/A b) (𝓝[>] 0) (𝓝 2))
    (hχ : Tendsto (fun b : ℝ => (1-χ b)/b^2) (𝓝[>] 0) (𝓝 (3/2 : ℝ)))
    (htests : ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < A b ∧ A b < B b ∧ 0 ≤ χ b ∧ χ b ≤ 1 ∧
      (1-ε b)*singleAtomWitnessLow (A b) (B b) (χ b) ≤ c b*A b ∧
      c b*B b ≤ (1+ε b)*singleAtomWitnessHigh (A b) (B b) (χ b))
    {t : ℝ} (ht : t < 9/16) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), t < ε b/b^2 := by
  have h := (singleAtomMinimax_quadratic _ χ hr hχ).eventually_const_lt ht
  filter_upwards [htests,h] with b htest hb
  obtain ⟨hA,hAB,h0,h1,hl,hu⟩ := htest
  have hbd := singleAtomMinimax_necessary hA hAB h0 h1 hl hu
  rw [singleAtomMinimax_normalize hA] at hbd
  exact hb.trans_le (div_le_div_of_nonneg_right hbd (sq_nonneg b))

end QuantumAlgorithmResearch.GibbsParentHamiltonian
