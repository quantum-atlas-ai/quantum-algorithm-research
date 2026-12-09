module

public import QuantumAlgorithmResearch.HamTExtension.Reflection
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith

/-!
-/

open Set Filter
open scoped Topology ENat ContDiff

namespace HamTExtension

@[expose] public noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Seeley operator on a compactly supported smooth function. -/
def reflect (f : ℝ → E) (x : ℝ) : E :=
  ∑' j : ℕ, reflectionWeight j • f (-(2 : ℝ)^j * x)

/-- Compact support is preserved by each iterated real derivative. -/
private theorem compact_iterated {f : ℝ → E} (hf : HasCompactSupport f) (m : ℕ) :
    HasCompactSupport (iteratedDeriv m f) := by
  induction m with
  | zero => simpa using hf
  | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- Each term in a reflected jet has the dyadic chain-rule factor. -/
private theorem reflect_term_deriv {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (m j : ℕ) (x : ℝ) :
    iteratedDeriv m (fun y => reflectionWeight j • f (-(2 : ℝ)^j * y)) x =
      (reflectionWeight j * (-(2 : ℝ)^j)^m) • iteratedDeriv m f (-(2 : ℝ)^j*x) := by
  rw [iteratedDeriv_fun_const_smul_field, iteratedDeriv_comp_const_smul (hf.of_le (by simp))]
  rw [smul_smul]

/-- The reflected sum is smooth and its full jet at zero equals the original jet. -/
theorem reflect_smooth_jet [CompleteSpace E] {f : ℝ → E}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    ContDiff ℝ ∞ (reflect f) ∧ ∀ m : ℕ, iteratedDeriv m (reflect f) 0 = iteratedDeriv m f 0 := by
  have hb (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedDeriv m f x‖ ≤ C := by
    obtain ⟨C, hC⟩ := (compact_iterated hs m).exists_bound_of_continuous
      (hf.continuous_iteratedDeriv m (by simp))
    exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩
  choose C hC hCf using hb
  let v (m j : ℕ) := (512 * dyadic (triangular j) * ((2 : ℝ)^j)^m) * C m
  have hv (m : ℕ) : Summable (v m) := (summable_reflection_envelope m).mul_right _
  have ht (j : ℕ) : ContDiff ℝ ∞ (fun x => reflectionWeight j • f (-(2 : ℝ)^j*x)) :=
    (hf.comp (contDiff_const.mul contDiff_id)).const_smul _
  have hd (m j : ℕ) (x : ℝ) :
      ‖iteratedFDeriv ℝ m (fun y => reflectionWeight j • f (-(2 : ℝ)^j*y)) x‖ ≤ v m j := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, reflect_term_deriv hf, norm_smul, Real.norm_eq_abs,
      abs_mul, abs_pow, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2^j)]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (reflection_decay j) (by positivity)) (hCf m _)
      (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (by unfold dyadic; positivity))
        (by positivity))
  refine ⟨contDiff_tsum ht (fun m _ => hv m) (fun m j x _ => hd m j x), ?_⟩
  intro m
  have he := iteratedFDeriv_tsum_apply (N := (⊤ : ℕ∞)) ht (fun k _ => hv k)
    (fun k j x _ => hd k j x) (k := m) (by simp) (0 : ℝ)
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ) E →L[ℝ] E :=
    (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) E).symm
  have hL := congrArg L he
  change iteratedDeriv m (reflect f) 0 =
    L (∑' j, iteratedFDeriv ℝ m (fun y => reflectionWeight j • f (-(2 : ℝ)^j*y)) 0) at hL
  rw [hL, L.map_tsum]
  · change (∑' j, iteratedDeriv m (fun y => reflectionWeight j • f (-(2 : ℝ)^j*y)) 0) = _
    simp_rw [reflect_term_deriv hf, mul_zero]
    exact ((reflection_moment m).smul_const _).tsum_eq.trans (one_smul ℝ _)
  · exact (hv m).of_norm_bounded fun j => hd m j 0

/-- A symmetric smooth cutoff, equal to one at radius (1/8) and zero from radius (1/4). -/
def reflectionBump : ContDiffBump (0 : ℝ) :=
  ⟨1/8, 1/4, by norm_num, by norm_num⟩

/-- The compactly supported chart around either endpoint. -/
def endpointChart (H : ℝ → E) (a : ℝ) (x : ℝ) : E := reflectionBump x • H (a+x)

/-- The endpoint chart is smooth when the data have a smooth representative. -/
private theorem chart_smooth {H : ℝ → E} (hH : ContDiff ℝ ∞ H) (a : ℝ) :
    ContDiff ℝ ∞ (endpointChart H a) :=
  reflectionBump.contDiff.smul (hH.comp (contDiff_const.add contDiff_id))

/-- The endpoint chart inherits the compact support of the cutoff. -/
private theorem chart_compact (H : ℝ → E) (a : ℝ) : HasCompactSupport (endpointChart H a) :=
  reflectionBump.hasCompactSupport.smul_right

/-- A reflected endpoint chart vanishes whenever the distance to its seam is at least (1/4). -/
private theorem reflect_chart_zero (H : ℝ → E) (a x : ℝ) (hx : 1/4 ≤ |x|) :
    reflect (endpointChart H a) x = 0 := by
  unfold reflect
  have hterm (j : ℕ) : reflectionWeight j • endpointChart H a (-(2 : ℝ)^j*x) = 0 := by
    have hp : (1 : ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    have hdist : reflectionBump.rOut ≤ dist (-(2 : ℝ)^j*x) 0 := by
      change (1/4 : ℝ) ≤ _
      rw [Real.dist_0_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      exact hx.trans (le_mul_of_one_le_left (abs_nonneg _) hp)
    simp only [endpointChart, reflectionBump.zero_of_le_dist hdist, zero_smul, smul_zero]
  simp only [hterm, tsum_zero]

/-- The chart has the original endpoint jet because the cutoff is locally one. -/
private theorem chart_jet (H : ℝ → E) (a : ℝ) (m : ℕ) :
    iteratedDeriv m (endpointChart H a) 0 = iteratedDeriv m H a := by
  have h : endpointChart H a =ᶠ[𝓝 0] fun x => H (a+x) := by
    filter_upwards [reflectionBump.eventuallyEq_one] with x hx
    change reflectionBump x = 1 at hx
    simp [endpointChart, hx]
  rw [h.iteratedDeriv_eq m, iteratedDeriv_comp_const_add]
  simp

/-- The added interval carries two endpoint reflections with disjoint support. -/
def bridge (H : ℝ → E) (x : ℝ) : E :=
  reflect (endpointChart H 1) (x-1) + reflect (endpointChart H 0) (x-2)

/-- The bridge is smooth on the whole line. -/
theorem bridge_smooth [CompleteSpace E] {H : ℝ → E}
    (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (bridge H) :=
  ((reflect_smooth_jet (chart_smooth hH 1) (chart_compact H 1)).1.comp
    (contDiff_id.sub contDiff_const)).add
  ((reflect_smooth_jet (chart_smooth hH 0) (chart_compact H 0)).1.comp
    (contDiff_id.sub contDiff_const))

/-- At one the bridge matches all original right-endpoint derivatives. -/
theorem bridge_right_jet [CompleteSpace E] {H : ℝ → E} (hH : ContDiff ℝ ∞ H) (m : ℕ) :
    iteratedDeriv m (bridge H) 1 = iteratedDeriv m H 1 := by
  have he : bridge H =ᶠ[𝓝 1] fun x => reflect (endpointChart H 1) (x-1) := by
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 3/2 by norm_num)] with x hx
    have hz : 1/4 ≤ |x-2| := (show 1/4 ≤ -(x-2) by linarith [hx.2]).trans (neg_le_abs _)
    simp [bridge, reflect_chart_zero H 0 (x-2) hz]
  rw [he.iteratedDeriv_eq m, iteratedDeriv_comp_sub_const]
  simp only [sub_self]
  rw [(reflect_smooth_jet (chart_smooth hH 1) (chart_compact H 1)).2 m, chart_jet]

/-- At two the bridge matches all original left-endpoint derivatives. -/
theorem bridge_left_jet [CompleteSpace E] {H : ℝ → E} (hH : ContDiff ℝ ∞ H) (m : ℕ) :
    iteratedDeriv m (bridge H) 2 = iteratedDeriv m H 0 := by
  have he : bridge H =ᶠ[𝓝 2] fun x => reflect (endpointChart H 0) (x-2) := by
    filter_upwards [Ioo_mem_nhds (show (3/2 : ℝ) < 2 by norm_num) (show (2 : ℝ) < 3 by norm_num)] with x hx
    have hz : 1/4 ≤ |x-1| := (show 1/4 ≤ x-1 by linarith [hx.1]).trans (le_abs_self _)
    simp [bridge, reflect_chart_zero H 1 (x-1) hz]
  rw [he.iteratedDeriv_eq m, iteratedDeriv_comp_sub_const]
  simp only [sub_self]
  rw [(reflect_smooth_jet (chart_smooth hH 0) (chart_compact H 0)).2 m, chart_jet]

/-- A splice that uses the first function to the left of its seam. -/
def splice (c : ℝ) (f g : ℝ → E) (x : ℝ) : E := if x ≤ c then f x else g x

/-- A one-dimensional splice is differentiable when values and derivatives agree at the seam. -/
private theorem splice_hasDerivAt (c : ℝ) (f g f' g' : ℝ → E)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hval : f c = g c) (hder : f' c = g' c) (x : ℝ) :
    HasDerivAt (splice c f g) (splice c f' g' x) x := by
  rcases lt_trichotomy x c with hxc | rfl | hcx
  · rw [splice, ite_eq_left hxc.le]
    apply (hf x).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hxc] with y hy
    exact ite_eq_left (le_of_lt hy)
  · rw [splice, ite_eq_left le_rfl]
    have hleft : HasDerivWithinAt (splice x f g) (f' x) (Iic x) x :=
      (hf x).hasDerivWithinAt.congr_of_mem (fun y hy => ite_eq_left hy) le_rfl
    have hright : HasDerivWithinAt (splice x f g) (f' x) (Ici x) x := by
      rw [hder]
      apply (hg x).hasDerivWithinAt.congr_of_mem _ le_rfl
      intro y hy
      rcases eq_or_lt_of_le hy with rfl | hy'
      · simpa only [splice, ite_eq_left le_rfl] using hval
      · exact ite_eq_right hy'.not_ge
    have h := hleft.union hright
    rw [Iic_union_Ici] at h
    simpa using h
  · rw [splice, ite_eq_right hcx.not_ge]
    apply (hg x).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hcx] with y hy
    exact ite_eq_right (not_le.mpr hy)

/-- Matching jets at the seam suffice for a smooth splice. -/
private theorem splice_smooth {c : ℝ} {f g : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hj : ∀ m : ℕ, iteratedDeriv m f c = iteratedDeriv m g c) :
    ContDiff ℝ ∞ (splice c f g) := by
  have hd (m : ℕ) (x : ℝ) :
      HasDerivAt (splice c (iteratedDeriv m f) (iteratedDeriv m g))
        (splice c (iteratedDeriv (m+1) f) (iteratedDeriv (m+1) g) x) x := by
    apply splice_hasDerivAt _ _ _ _ _ _ _ (hj m) (hj (m+1))
    · intro y
      rw [iteratedDeriv_succ]
      exact (hf.differentiable_iteratedDeriv m
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))).differentiableAt.hasDerivAt
    · intro y
      rw [iteratedDeriv_succ]
      exact (hg.differentiable_iteratedDeriv m
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))).differentiableAt.hasDerivAt
  have hi (m : ℕ) : iteratedDeriv m (splice c f g) =
      splice c (iteratedDeriv m f) (iteratedDeriv m g) := by
    induction m with
    | zero => simp
    | succ m hm =>
      rw [iteratedDeriv_succ, hm]
      exact funext fun x => (hd m x).deriv
  apply contDiff_of_differentiable_iteratedDeriv
  intro m _
  rw [hi]
  exact fun x => (hd m x).differentiableAt

/-- Reduce to the half-open period cell. -/
def periodCoordinate (x : ℝ) : ℝ := toIcoMod (by norm_num : (0 : ℝ) < 2) 0 x

/-- The period-two extension obtained by keeping the data and filling the other half by reflection. -/
def periodicExtension (H : ℝ → E) (x : ℝ) : E :=
  splice 1 H (bridge H) (periodCoordinate x)

/-- Two units of translation leave the extension unchanged. -/
theorem periodic_extension_periodic (H : ℝ → E) : Function.Periodic (periodicExtension H) 2 := by
  intro x
  unfold periodicExtension periodCoordinate
  rw [toIcoMod_add_right]

/-- In the half-open period cell the periodic extension is the initial splice. -/
private theorem period_of_mem {H : ℝ → E} {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 2) :
    periodicExtension H x = splice 1 H (bridge H) x := by
  unfold periodicExtension periodCoordinate
  rw [(toIcoMod_eq_self (by norm_num : (0 : ℝ) < 2)).mpr (by simpa using hx)]

/-- The extension preserves all values on the original closed interval. -/
theorem periodic_extension_values (H : ℝ → E) : EqOn (periodicExtension H) H (Icc 0 1) := by
  intro x hx
  rw [period_of_mem ⟨hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩]
  exact ite_eq_left hx.2

/-- The two matched endpoint jets make the explicit period-two extension globally smooth. -/
theorem periodic_extension_smooth [CompleteSpace E] {H : ℝ → E} (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (periodicExtension H) := by
  have hB := bridge_smooth hH
  have hsplice := splice_smooth hH hB fun m => (bridge_right_jet hH m).symm
  have hzero : ContDiffAt ℝ ∞ (periodicExtension H) 0 := by
    let f : ℝ → E := fun x => bridge H (x+2)
    have hf : ContDiff ℝ ∞ f := hB.comp (contDiff_id.add contDiff_const)
    have hj (m : ℕ) : iteratedDeriv m f 0 = iteratedDeriv m H 0 := by
      unfold f
      rw [iteratedDeriv_comp_add_const]
      change iteratedDeriv m (bridge H) (0+2) = _
      rw [zero_add, bridge_left_jet hH m]
    apply (splice_smooth hf hH hj).contDiffAt.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)] with x hx
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · have he := (periodic_extension_periodic H x).symm
      rw [he, period_of_mem ⟨by linarith [hx.1], by linarith⟩]
      simp only [splice, ite_eq_left hneg.le, ite_eq_right (show ¬ x+2 ≤ 1 by linarith [hx.1]), f]
    · have hval := hj 0
      simp only [iteratedDeriv_zero] at hval
      rw [periodic_extension_values H (show (0 : ℝ) ∈ Icc 0 1 by norm_num)]
      simpa only [splice, ite_eq_left le_rfl] using hval.symm
    · rw [periodic_extension_values H ⟨hpos.le, hx.2.le⟩]
      exact (ite_eq_right hpos.not_ge).symm
  have hc (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 2) : ContDiffAt ℝ ∞ (periodicExtension H) x := by
    by_cases h : x = 0
    · rwa [h]
    · have hx' : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm h)
      apply hsplice.contDiffAt.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hx' hx.2] with y hy
      exact period_of_mem ⟨hy.1.le, hy.2⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  let hp : (0 : ℝ) < 2 := by norm_num
  let k := toIcoDiv hp 0 x
  have hmem : periodCoordinate x ∈ Ico (0 : ℝ) 2 := toIcoMod_mem_Ico' hp x
  have hshift : x - (k : ℝ)*2 = periodCoordinate x := by
    unfold periodCoordinate
    change x - (toIcoDiv hp 0 x : ℝ)*2 = toIcoMod hp 0 x
    linarith [toIcoMod_add_toIcoDiv_mul hp 0 x]
  have ht : ContDiffAt ℝ ∞ (fun y : ℝ => y - (k : ℝ)*2) x :=
    (contDiff_id.sub contDiff_const).contDiffAt
  have he := (hc _ hmem)
  rw [← hshift] at he
  apply (he.comp (x := x) ht).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro y
  change periodicExtension H y = periodicExtension H (y - (k : ℝ)*2)
  unfold periodicExtension periodCoordinate
  rw [toIcoMod_sub_intCast_mul]

/-- The derivatives on the closed data interval agree, including both endpoints. -/
theorem periodic_extension_jet [CompleteSpace E] {H : ℝ → E} (hH : ContDiff ℝ ∞ H)
    (m : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    iteratedDeriv m (periodicExtension H) x = iteratedDeriv m H x := by
  have hK := periodic_extension_smooth hH
  have hdiff := uniqueDiffOn_Icc_zero_one
  have hm : (m : ℕ∞ω) ≤ ∞ := by simp
  rw [← iteratedDerivWithin_eq_iteratedDeriv hdiff (hK.of_le hm).contDiffAt hx,
    ← iteratedDerivWithin_eq_iteratedDeriv hdiff (hH.of_le hm).contDiffAt hx]
  exact iteratedDerivWithin_congr (periodic_extension_values H) hx

/-- Every active argument in the added half uses only the input interval. -/
theorem periodic_extension_congr {H G : ℝ → E} (h : EqOn H G (Icc 0 1)) :
    periodicExtension H = periodicExtension G := by
  funext x
  let y := periodCoordinate x
  have hy : y ∈ Ico (0 : ℝ) 2 := toIcoMod_mem_Ico' (by norm_num) x
  change splice 1 H (bridge H) y = splice 1 G (bridge G) y
  by_cases h₁ : y ≤ 1
  · simpa only [splice, ite_eq_left h₁] using h (show y ∈ Icc 0 1 from ⟨hy.1, h₁⟩)
  · simp only [splice, ite_eq_right h₁, bridge, reflect]
    have hchart (a : ℝ) (ha : a = 1 ∨ a = 0) (j : ℕ) :
        endpointChart H a (-(2 : ℝ)^j * (y-(2-a))) =
          endpointChart G a (-(2 : ℝ)^j * (y-(2-a))) := by
      let z := -(2 : ℝ)^j * (y-(2-a))
      change endpointChart H a z = endpointChart G a z
      by_cases hz : 1/4 ≤ |z|
      · have hz' : reflectionBump.rOut ≤ dist z 0 := by
          change (1/4 : ℝ) ≤ dist z 0
          rwa [Real.dist_0_eq_abs]
        simp [endpointChart, reflectionBump.zero_of_le_dist hz']
      · have hz' := abs_lt.mp (lt_of_not_ge hz)
        have hy' := hy.2
        have hpow : 0 ≤ (2 : ℝ)^j := by positivity
        have han : a+z ∈ Icc (0 : ℝ) 1 := by
          rcases ha with rfl | rfl
          · have hz0 : z ≤ 0 := by
              dsimp [z]
              exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpow) (by linarith)
            exact ⟨by linarith [hz'.1], by linarith⟩
          · have hz0 : 0 ≤ z := by
              dsimp [z]
              exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hpow) (by linarith)
            exact ⟨by linarith, by linarith [hz'.2]⟩
        simp only [endpointChart, h han]
    congr 1
    · apply tsum_congr
      intro j
      have hj := hchart 1 (Or.inl rfl) j
      norm_num at hj ⊢
      exact congrArg (fun z : E => reflectionWeight j • z) hj
    · apply tsum_congr
      intro j
      have hj := hchart 0 (Or.inr rfl) j
      simpa only [sub_zero] using congrArg (fun z : E => reflectionWeight j • z) hj

/-- A smooth representative can supply regularity even when the input is arbitrary off the data interval. -/
theorem periodic_extension_of_representative [CompleteSpace E] {H G : ℝ → E}
    (hG : ContDiff ℝ ∞ G) (h : EqOn H G (Icc 0 1)) :
    ContDiff ℝ ∞ (periodicExtension H) ∧
      ∀ (m : ℕ) (x : ℝ), x ∈ Icc 0 1 →
        iteratedDeriv m (periodicExtension H) x = iteratedDerivWithin m H (Icc 0 1) x := by
  rw [periodic_extension_congr h]
  refine ⟨periodic_extension_smooth hG, ?_⟩
  intro m x hx
  rw [periodic_extension_jet hG m hx, iteratedDerivWithin_congr h hx]
  exact (iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
    (hG.of_le (show (m : ℕ∞ω) ≤ ∞ by simp)).contDiffAt hx).symm

end

end HamTExtension
