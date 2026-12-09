module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic

@[expose] public section

/-! # A symmetric positive Radau clock for the first two harmonics
The atom at zero fixes the total mass. The other two times are reflected;
they reproduce exactly both supplied cosine moments. -/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.HarmonicThreeNode

noncomputable def node (m s : ℝ) : ℝ := (m-s)/(1-m)
noncomputable def side (m s : ℝ) : ℝ := (1-m)/(1-node m s)

theorem node_bounds {m s : ℝ} (hv : m^2 < s) (hs : s < 1) (hm : m < 1) :
    -1 < node m s ∧ node m s < m := by
  unfold node
  constructor
  · apply (lt_div_iff₀ (by linarith)).2; linarith
  · apply (div_lt_iff₀ (by linarith)).2; nlinarith

theorem side_bounds {m s : ℝ} (hv : m^2 < s) (hs : s < 1) (hm : m < 1) :
    0 < side m s ∧ side m s < 1 := by
  obtain ⟨_, hz⟩ := node_bounds hv hs hm
  unfold side
  constructor
  · exact div_pos (by linarith) (by linarith)
  · apply (div_lt_iff₀ (by linarith)).2; linarith

theorem moments {m s : ℝ} (hv : m^2 < s) (hs : s < 1) (hm : m < 1) :
    let w := side m s; let z := node m s
    0 < 1-w ∧ 0 < w/2 ∧ (1-w)+w/2+w/2=1 ∧ (1-w)+w*z=m ∧ (1-w)+w*z^2=s := by
  dsimp only
  obtain ⟨hw, hw'⟩ := side_bounds hv hs hm
  have hz := (node_bounds hv hs hm).2
  have hwz : side m s * (1-node m s) = 1-m := div_mul_cancel₀ _ (by linarith)
  have hzm : node m s * (1-m) = m-s := div_mul_cancel₀ _ (by linarith)
  refine ⟨by linarith, by linarith, by ring, by linarith, ?_⟩
  nlinarith [congrArg (fun t : ℝ => t * node m s) hwz]

noncomputable def time (m s ω : ℝ) : ℝ := Real.arccos (node m s) / ω
noncomputable def rule (m s ω : ℝ) (f : ℝ → ℝ) : ℝ :=
  (1-side m s)*f 0 + (side m s/2)*f (time m s ω) + (side m s/2)*f (-(time m s ω))

theorem harmonics {m s ω : ℝ} (hv : m^2 < s) (hs : s < 1) (hm : m < 1) (hω : ω ≠ 0) :
    rule m s ω (fun t => Real.cos (ω*t)) = m ∧
    rule m s ω (fun t => Real.cos (2*(ω*t))) = 2*s-1 := by
  obtain ⟨hl, hu⟩ := node_bounds hv hs hm
  have hc : Real.cos (ω*time m s ω) = node m s := by
    unfold time
    rw [show ω * (Real.arccos (node m s) / ω) = Real.arccos (node m s) by field_simp]
    exact Real.cos_arccos hl.le (by linarith)
  obtain ⟨_,_,_, h1,h2⟩ := moments hv hs hm
  constructor <;> simp only [rule, mul_zero, Real.cos_zero, mul_one, mul_neg, Real.cos_neg, Real.cos_two_mul, hc] <;> linarith

theorem sine (m s ω d : ℝ) : rule m s ω (fun t => Real.sin (d*t)) = 0 := by
  simp only [rule, mul_zero, Real.sin_zero, mul_neg, Real.sin_neg]
  ring

theorem cosine_neg (m s ω d : ℝ) : rule m s ω (fun t => Real.cos ((-d)*t)) =
    rule m s ω (fun t => Real.cos (d*t)) := by simp only [neg_mul, Real.cos_neg]

theorem mass (m s ω : ℝ) : rule m s ω (fun _ => 1) = 1 := by unfold rule; ring

end QuantumAlgorithmResearch.GibbsParentHamiltonian.HarmonicThreeNode
