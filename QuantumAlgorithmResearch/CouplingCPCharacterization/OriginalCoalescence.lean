import QuantumAlgorithmResearch.CouplingCPCharacterization.GraphHammingDrift
import Mathlib.Analysis.Complex.Exponential
set_option backward.isDefEq.respectTransparency false
/-! # Classical coalescence of the SAME original augmented coupling

Finite powers below iterate the prescribed C array on pair observables. No
quantum convergence, physical repeated program or new coupling is assumed.
The graph Hamming pseudometric ignores old labels; the positive-time survival
bound explicitly uses the original source's shared output label.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped BigOperators Classical

noncomputable def originalPairIterate {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (F : AugmentedConfig G → AugmentedConfig G → ℝ) : ℕ → AugmentedConfig G → AugmentedConfig G → ℝ
  | 0, x, y => F x y
  | m + 1, x, y => ∑ a, ∑ b, augmentedGraphCoupling G a b x y * originalPairIterate G F m a b

noncomputable def originalDistanceMoment {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (m : ℕ) (x y : AugmentedConfig G) : ℝ :=
  originalPairIterate G (fun a b => spinDistance a.1.val b.1.val) m x y

noncomputable def originalPairSurvival {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (m : ℕ) (x y : AugmentedConfig G) : ℝ :=
  originalPairIterate G (fun a b => if a = b then 0 else 1) m x y

theorem originalPairIterate_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (F : AugmentedConfig G → AugmentedConfig G → ℝ) (hF : ∀ a b, 0 ≤ F a b)
    (m : ℕ) (x y : AugmentedConfig G) : 0 ≤ originalPairIterate G F m x y := by
  induction m generalizing x y with
  | zero => exact hF x y
  | succ m ih =>
    apply Finset.sum_nonneg
    intro a _
    apply Finset.sum_nonneg
    intro b _
    exact mul_nonneg ((augmentedGraphSource G hn).nonneg a b x y) (ih a b)

/-- The iterated survival observable is an actual probability in [0,1], using
nonnegativity and stochasticity of the original classical source. -/
theorem originalPairSurvival_bounds {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (m : ℕ) (x y : AugmentedConfig G) :
    0 ≤ originalPairSurvival G m x y ∧ originalPairSurvival G m x y ≤ 1 := by
  constructor
  · exact originalPairIterate_nonneg G hn _ (fun a b => by split_ifs <;> norm_num) m x y
  · induction m generalizing x y with
    | zero => unfold originalPairSurvival originalPairIterate; split_ifs <;> norm_num
    | succ m ih =>
      have ht : (∑ a : AugmentedConfig G, ∑ b : AugmentedConfig G, augmentedGraphCoupling G a b x y) = 1 := by
        change (∑ a : AugmentedConfig G, ∑ b : AugmentedConfig G,
          (augmentedGraphSource G hn).coupling a b x y) = 1
        simp_rw [(augmentedGraphSource G hn).marginal_left]
        exact (augmentedGraphSource G hn).stochastic x
      calc
        _ ≤ ∑ a : AugmentedConfig G, ∑ b : AugmentedConfig G, augmentedGraphCoupling G a b x y * 1 := by
          apply Finset.sum_le_sum
          intro a _
          apply Finset.sum_le_sum
          intro b _
          exact mul_le_mul_of_nonneg_left (ih a b) ((augmentedGraphSource G hn).nonneg a b x y)
        _ = 1 := by simpa only [mul_one] using ht

/-- Source-specific geometric Hamming moment bound; it follows from the
proved graph drift, not an input mixing or spectral-gap certificate. -/
theorem originalDistanceMoment_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Δ : ℕ) (hdeg : ∀ u, G.degree u ≤ Δ) (hn : 0 < n) (hΔ : Δ ≤ 6)
    (m : ℕ) (x y : AugmentedConfig G) :
    originalDistanceMoment G m x y ≤
      (1 - fixedAngleMargin Δ / n) ^ m * spinDistance x.1.val y.1.val := by
  let α : ℝ := 1 - fixedAngleMargin Δ / n
  have hα : 0 ≤ α := (fixedAngleRate_bounds hn hΔ).1
  change originalDistanceMoment G m x y ≤ α ^ m * spinDistance x.1.val y.1.val
  induction m generalizing x y with
  | zero => simp [originalDistanceMoment, originalPairIterate]
  | succ m ih =>
    calc
      _ ≤ ∑ a : AugmentedConfig G, ∑ b : AugmentedConfig G,
          augmentedGraphCoupling G a b x y * (α ^ m * spinDistance a.1.val b.1.val) := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro b _
        exact mul_le_mul_of_nonneg_left (ih a b) ((augmentedGraphSource G hn).nonneg a b x y)
      _ = α ^ m * (∑ a : AugmentedConfig G, ∑ b : AugmentedConfig G,
          augmentedGraphCoupling G a b x y * spinDistance a.1.val b.1.val) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ ≤ α ^ m * (α * spinDistance x.1.val y.1.val) :=
        mul_le_mul_of_nonneg_left (original_augmented_hamming_contraction G Δ hdeg hn x y) (pow_nonneg hα m)
      _ = _ := by rw [pow_succ]; ring

/-- On supported original outputs, different full augmented states entail
at least one graph disagreement, because their NEW labels agree. -/
theorem augmentedGraphCoupling_disagreement_le_distance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (a b x y : AugmentedConfig G) :
    augmentedGraphCoupling G a b x y * (if a = b then 0 else 1) ≤
      augmentedGraphCoupling G a b x y * spinDistance a.1.val b.1.val := by
  by_cases hl : a.2 = b.2
  · apply mul_le_mul_of_nonneg_left _ ((augmentedGraphSource G hn).nonneg a b x y)
    by_cases hab : a = b
    · rw [if_pos hab]
      exact spinDistance_nonneg _ _
    · rw [if_neg hab]
      apply one_le_spinDistance_of_ne
      intro hv
      exact hab (Prod.ext (Subtype.ext hv) hl)
  · simp [augmentedGraphCoupling, hl]

/-- Positive time is essential: at time zero equal graphs with different OLD
labels have survival one but graph Hamming zero. After one update the actual
source has shared labels, and the graph moment controls full pair survival. -/
theorem originalPairSurvival_le_moment {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (m : ℕ) (x y : AugmentedConfig G) :
    originalPairSurvival G (m + 1) x y ≤ originalDistanceMoment G (m + 1) x y := by
  induction m generalizing x y with
  | zero =>
    apply Finset.sum_le_sum
    intro a _
    apply Finset.sum_le_sum
    intro b _
    exact augmentedGraphCoupling_disagreement_le_distance G hn a b x y
  | succ m ih =>
    apply Finset.sum_le_sum
    intro a _
    apply Finset.sum_le_sum
    intro b _
    exact mul_le_mul_of_nonneg_left (ih a b) ((augmentedGraphSource G hn).nonneg a b x y)

theorem originalPairSurvival_geometric {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Δ : ℕ) (hdeg : ∀ u, G.degree u ≤ Δ) (hn : 0 < n) (hΔ : Δ ≤ 6)
    (m : ℕ) (x y : AugmentedConfig G) :
    originalPairSurvival G (m + 1) x y ≤
      (n : ℝ) * (1 - fixedAngleMargin Δ / n) ^ (m + 1) := by
  have hc := originalPairSurvival_le_moment G hn m x y
  have hm := originalDistanceMoment_le G Δ hdeg hn hΔ (m + 1) x y
  have hd := mul_le_mul_of_nonneg_left (spinDistance_le_card x.1.val y.1.val)
    (pow_nonneg (fixedAngleRate_bounds hn hΔ).1 (m + 1))
  exact hc.trans (hm.trans (by simpa only [mul_comm] using hd))

/-- Uniform classical coalescence ceiling for the SAME original degree-six
augmented source. It is not yet a quantum leakage or circuit iteration bound. -/
theorem originalPairSurvival_exp {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ u, G.degree u ≤ 6) (hn : 0 < n) (m : ℕ) (x y : AugmentedConfig G) :
    originalPairSurvival G (m + 1) x y ≤
      (n : ℝ) * Real.exp (-((m + 1 : ℕ) : ℝ) / (128 * (n : ℝ))) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hα : 0 ≤ 1 - fixedAngleMargin 6 / (n : ℝ) := (fixedAngleRate_bounds hn (by decide : 6 ≤ 6)).1
  have hc := div_le_div_of_nonneg_right (fixedAngleMargin_gt (by decide : 6 ≤ 6)).le hnR.le
  have he : 1 - fixedAngleMargin 6 / (n : ℝ) ≤ Real.exp (-(1 / (128 * (n : ℝ)))) := by
    calc
      _ ≤ 1 - (1 / 128 : ℝ) / n := sub_le_sub_left hc 1
      _ = 1 - 1 / (128 * (n : ℝ)) := by ring
      _ ≤ _ := Real.one_sub_le_exp_neg _
  have hp := pow_le_pow_left₀ hα he (m + 1)
  have hexp : Real.exp (-(1 / (128 * (n : ℝ)))) ^ (m + 1) =
      Real.exp (-((m + 1 : ℕ) : ℝ) / (128 * (n : ℝ))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp] at hp
  exact (originalPairSurvival_geometric G 6 hdeg hn (by decide) m x y).trans
    (mul_le_mul_of_nonneg_left hp hnR.le)

/-- The same classical survival bound consumes the actual compiler's complete
adjacency rows and degree budget, without a separate degree certificate. -/
theorem originalPairSurvival_exp_from_rows {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (hmax : degree ≤ 6)
    (m : ℕ) (x y : AugmentedConfig G) :
    originalPairSurvival G (m + 1) x y ≤
      (n : ℝ) * Real.exp (-((m + 1 : ℕ) : ℝ) / (128 * (n : ℝ))) := by
  apply originalPairSurvival_exp G _ hn m x y
  intro site
  exact (graph_degree_bound_of_rows G degree rows hrows hmem hdegree site).trans hmax

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
