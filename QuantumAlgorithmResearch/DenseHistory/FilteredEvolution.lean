import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
/-! Finite-window filtered evolution in a real Banach space.

The dynamics assumptions describe a continuous isometric evolution. The
stationarity of the full filtered observable is a separate spectral obligation;
the finite-window endpoint identity is proved from the actual integrals.
-/

set_option autoImplicit false

noncomputable section
open MeasureTheory Set
open scoped Interval BigOperators

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Basic evolution data, without any filtered-integral conclusion. -/
structure Dynamics where
  flow : ℝ → E →L[ℝ] E
  zero : flow 0 = ContinuousLinearMap.id ℝ E
  add : ∀ t s, flow (t+s) = (flow t).comp (flow s)
  norm_le : ∀ t x, ‖flow t x‖ ≤ ‖x‖
  continuous_orbit : ∀ x, Continuous (fun t => flow t x)

variable {E}

namespace Dynamics

variable (a : Dynamics E)

omit [CompleteSpace E] in
@[simp] theorem flow_zero (x : E) : a.flow 0 x = x := by rw [a.zero]; rfl

omit [CompleteSpace E] in
theorem flow_add (t s : ℝ) (x : E) : a.flow (t+s) x = a.flow t (a.flow s x) := by
  rw [a.add]; rfl

/-- The unnormalized, oriented original time integral. -/
def timeIntegral (T : ℝ) (x : E) : E := ∫ t in 0..T, a.flow t x

omit [CompleteSpace E] in
@[simp] theorem timeIntegral_zero (x : E) : a.timeIntegral 0 x = 0 := by
  simp [timeIntegral]

omit [CompleteSpace E] in
theorem timeIntegral_norm (T : ℝ) (x : E) :
    ‖a.timeIntegral T x‖ ≤ |T| * ‖x‖ := by
  simpa [timeIntegral, mul_comm] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := T) (fun t _ => a.norm_le t x))

omit [CompleteSpace E] in
theorem timeIntegral_add (T : ℝ) (x y : E) :
    a.timeIntegral T (x+y) = a.timeIntegral T x + a.timeIntegral T y := by
  simp only [timeIntegral, map_add]
  exact intervalIntegral.integral_add
    ((a.continuous_orbit x).intervalIntegrable 0 T)
    ((a.continuous_orbit y).intervalIntegrable 0 T)

omit [CompleteSpace E] in
theorem timeIntegral_smul (T c : ℝ) (x : E) :
    a.timeIntegral T (c • x) = c • a.timeIntegral T x := by
  simp [timeIntegral, intervalIntegral.integral_smul]

/-- The same time integral is a bounded linear map, with its bound proved above. -/
def timeIntegralCLM (T : ℝ) : E →L[ℝ] E :=
  ({ toFun := a.timeIntegral T
     map_add' := a.timeIntegral_add T
     map_smul' := a.timeIntegral_smul T } : E →ₗ[ℝ] E).mkContinuous |T|
    (a.timeIntegral_norm T)

omit [CompleteSpace E] in
@[simp] theorem timeIntegralCLM_apply (T : ℝ) (x : E) :
    a.timeIntegralCLM T x = a.timeIntegral T x := rfl

omit [CompleteSpace E] in
theorem continuous_timeIntegral (x : E) : Continuous (fun s => a.timeIntegral s x) :=
  intervalIntegral.continuous_primitive (fun s t => (a.continuous_orbit x).intervalIntegrable s t) 0

theorem flow_timeIntegral (T s : ℝ) (x : E) :
    a.flow T (a.timeIntegral s x) = a.timeIntegral (s+T) x - a.timeIntegral T x := by
  rw [timeIntegral, ← (a.flow T).intervalIntegral_comp_comm
    ((a.continuous_orbit x).intervalIntegrable 0 s)]
  simp only [← a.flow_add]
  rw [intervalIntegral.integral_comp_add_left (fun t => a.flow t x) T]
  simp only [add_zero]
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((a.continuous_orbit x).intervalIntegrable 0 T)
    ((a.continuous_orbit x).intervalIntegrable T (T+s))
  dsimp [timeIntegral]
  rw [add_comm s T]
  exact eq_sub_iff_add_eq.mpr (by simpa [add_comm] using h)

omit [CompleteSpace E] in
theorem timeIntegral_flow (T s : ℝ) (x : E) :
    a.timeIntegral T (a.flow s x) = a.timeIntegral (T+s) x - a.timeIntegral s x := by
  simp only [timeIntegral, ← a.flow_add]
  rw [intervalIntegral.integral_comp_add_right (fun t => a.flow t x) s]
  simp only [zero_add]
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((a.continuous_orbit x).intervalIntegrable 0 s)
    ((a.continuous_orbit x).intervalIntegrable s (T+s))
  exact eq_sub_iff_add_eq.mpr (by simpa [add_comm] using h)

/-- The group-rectangle identity holds also for negative inner times. -/
theorem timeIntegral_rectangle (T s : ℝ) (x : E) :
    a.flow T (a.timeIntegral s x) - a.timeIntegral s x =
      a.timeIntegral T (a.flow s x) - a.timeIntegral T x := by
  rw [a.flow_timeIntegral, a.timeIntegral_flow, add_comm s T]
  abel

/-- Probability mass retained by the oriented finite window. -/
def windowMass (k : ℝ → ℝ) (S : ℝ) : ℝ := ∫ s in -S..S, k s

/-- The finite-window filtered observable, without renormalizing its mass. -/
def windowFilter (k : ℝ → ℝ) (S : ℝ) (x : E) : E :=
  ∫ s in -S..S, k s • a.flow s x

/-- The negative oriented primitive used by the actual filtered estimator. -/
def windowPrimitive (k : ℝ → ℝ) (S : ℝ) (x : E) : E :=
  -(∫ s in -S..S, k s • a.timeIntegral s x)

/-- The full filter; its stationarity is not built into this definition. -/
def fullFilter (k : ℝ → ℝ) (x : E) : E := ∫ s, k s • a.flow s x

theorem window_timeIntegral (k : ℝ → ℝ) (hk : Continuous k) (T S : ℝ) (x : E) :
    (∫ s in -S..S, k s • a.timeIntegral T (a.flow s x)) =
      a.timeIntegral T (a.windowFilter k S x) := by
  have hcomp := (a.timeIntegralCLM T).intervalIntegral_comp_comm (μ := volume)
    (f := fun s => k s • a.flow s x)
    ((hk.smul (a.continuous_orbit x)).intervalIntegrable (μ := volume) (-S) S)
  simpa only [map_smul, timeIntegralCLM_apply, windowFilter] using hcomp

/-- Exact endpoint identity derived from the finite-window double integral.
No derivative or endpoint equation is supplied as a hypothesis. -/
theorem window_endpoint (k : ℝ → ℝ) (hk : Continuous k) (T S : ℝ) (x : E) :
    a.flow T (a.windowPrimitive k S x) - a.windowPrimitive k S x =
      windowMass k S • a.timeIntegral T x -
        a.timeIntegral T (a.windowFilter k S x) := by
  let w : ℝ → E := fun s => k s • a.timeIntegral s x
  have hw : Continuous w := hk.smul (a.continuous_timeIntegral x)
  have hTw : IntervalIntegrable (fun s => a.flow T (w s)) volume (-S) S :=
    ((a.flow T).continuous.comp hw).intervalIntegrable (μ := volume) (-S) S
  have hc : Continuous (fun s => k s • a.timeIntegral T (a.flow s x)) :=
    hk.smul ((a.timeIntegralCLM T).continuous.comp (a.continuous_orbit x))
  have hd : Continuous (fun s => k s • a.timeIntegral T x) := hk.smul continuous_const
  calc
    a.flow T (a.windowPrimitive k S x) - a.windowPrimitive k S x =
        -(a.flow T (∫ s in -S..S, w s) - ∫ s in -S..S, w s) := by
          simp only [windowPrimitive, w, map_neg]
          abel
    _ = -(∫ s in -S..S, a.flow T (w s) - w s) := by
          rw [intervalIntegral.integral_sub hTw
            (hw.intervalIntegrable (μ := volume) (-S) S),
            (a.flow T).intervalIntegral_comp_comm (hw.intervalIntegrable (μ := volume) (-S) S)]
    _ = -(∫ s in -S..S,
        k s • a.timeIntegral T (a.flow s x) - k s • a.timeIntegral T x) := by
          congr 1
          apply intervalIntegral.integral_congr
          intro s _
          simp only [w, map_smul, ← smul_sub, a.timeIntegral_rectangle]
    _ = -((∫ s in -S..S, k s • a.timeIntegral T (a.flow s x)) -
        ∫ s in -S..S, k s • a.timeIntegral T x) := by
          rw [intervalIntegral.integral_sub (hc.intervalIntegrable (μ := volume) (-S) S)
            (hd.intervalIntegrable (μ := volume) (-S) S)]
    _ = _ := by
          rw [a.window_timeIntegral k hk, intervalIntegral.integral_smul_const]
          simp only [windowMass, neg_sub]

omit [CompleteSpace E] in
/-- The bounded orbit makes the full filter integrable from the scalar kernel. -/
theorem integrable_filter (k : ℝ → ℝ) (hk : Continuous k)
    (hki : Integrable k) (hk0 : ∀ s, 0 ≤ k s) (x : E) :
    Integrable (fun s => k s • a.flow s x) := by
  apply (hki.mul_const ‖x‖).mono'
    (hk.smul (a.continuous_orbit x)).aestronglyMeasurable
  filter_upwards [] with s
  change ‖k s • (a.flow s) x‖ ≤ k s * ‖x‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hk0 s)]
  exact mul_le_mul_of_nonneg_left (a.norm_le s x) (hk0 s)

/-- The complement has exactly the lost mass; no small-tail premise is smuggled in. -/
theorem mass_complement (k : ℝ → ℝ) (hki : Integrable k)
    (hk1 : ∫ s, k s = 1) (S : ℝ) (hS : 0 ≤ S) :
    (∫ s in (Ioc (-S) S)ᶜ, k s) = 1 - windowMass k S := by
  rw [MeasureTheory.setIntegral_compl measurableSet_Ioc hki, hk1,
    windowMass, intervalIntegral.integral_of_le (by linarith : -S ≤ S)]

theorem mass_nonneg (k : ℝ → ℝ) (hk0 : ∀ s, 0 ≤ k s) (S : ℝ) (hS : 0 ≤ S) :
    0 ≤ windowMass k S := by
  rw [windowMass, intervalIntegral.integral_of_le (by linarith : -S ≤ S)]
  exact integral_nonneg hk0

theorem lost_mass_nonneg (k : ℝ → ℝ) (hki : Integrable k)
    (hk0 : ∀ s, 0 ≤ k s) (hk1 : ∫ s, k s = 1) (S : ℝ) (hS : 0 ≤ S) :
    0 ≤ 1 - windowMass k S := by
  rw [← mass_complement k hki hk1 S hS]
  exact integral_nonneg hk0

omit [CompleteSpace E] in
/-- Operator/Banach norm tail estimate, with the same scalar lost mass. -/
theorem filter_tail_norm (k : ℝ → ℝ) (hk : Continuous k)
    (hki : Integrable k) (hk0 : ∀ s, 0 ≤ k s) (hk1 : ∫ s, k s = 1)
    (S : ℝ) (hS : 0 ≤ S) (x : E) :
    ‖a.fullFilter k x - a.windowFilter k S x‖ ≤
      (1 - windowMass k S) * ‖x‖ := by
  rw [fullFilter, windowFilter, intervalIntegral.integral_of_le (by linarith : -S ≤ S),
    ← MeasureTheory.setIntegral_compl measurableSet_Ioc (a.integrable_filter k hk hki hk0 x)]
  calc
    _ ≤ ∫ s in (Ioc (-S) S)ᶜ, k s * ‖x‖ := by
      apply MeasureTheory.norm_integral_le_of_norm_le (hki.mul_const ‖x‖).integrableOn
      filter_upwards [] with s
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hk0 s)]
      exact mul_le_mul_of_nonneg_left (a.norm_le s x) (hk0 s)
    _ = _ := by rw [integral_mul_const, mass_complement k hki hk1 S hS]

/-- The actual finite-window estimator, before any quadrature or measurement. -/
def windowEstimate (k : ℝ → ℝ) (T S : ℝ) (x : E) : E :=
  T • a.windowFilter k S x +
    (a.flow T (a.windowPrimitive k S x) - a.windowPrimitive k S x)

omit [CompleteSpace E] in
@[simp] theorem windowEstimate_zero (k : ℝ → ℝ) (S : ℝ) (x : E) :
    a.windowEstimate k 0 S x = 0 := by simp [windowEstimate]

theorem stationary_timeIntegral (D : E) (hD : ∀ t, a.flow t D = D) (T : ℝ) :
    a.timeIntegral T D = T • D := by simp [timeIntegral, hD]

/-- A stationary observable keeps its full linear-time contribution, up to lost mass. -/
theorem windowEstimate_stationary (k : ℝ → ℝ) (hk : Continuous k)
    (T S : ℝ) (x : E) (hx : ∀ t, a.flow t x = x) :
    a.windowEstimate k T S x = (T * windowMass k S) • x := by
  have hwin : a.windowFilter k S x = windowMass k S • x := by
    simp [windowFilter, windowMass, hx, intervalIntegral.integral_smul_const]
  rw [windowEstimate, a.window_endpoint k hk, hwin, a.timeIntegral_smul]
  simp only [a.stationary_timeIntegral x hx T]
  module

/-- Residual decomposition for the constructed estimator, including the stationary term. -/
theorem window_error_identity (k : ℝ → ℝ) (hk : Continuous k) (T S : ℝ) (x D : E)
    (hD : ∀ t, a.flow t D = D) :
    a.timeIntegral T x - a.windowEstimate k T S x =
      (1 - windowMass k S) • a.timeIntegral T x +
        a.timeIntegralCLM T (a.windowFilter k S x - D) -
          T • (a.windowFilter k S x - D) := by
  rw [windowEstimate, a.window_endpoint k hk]
  rw [map_sub, timeIntegralCLM_apply, timeIntegralCLM_apply, a.stationary_timeIntegral D hD T]
  module

/-- The stationary-filter estimate in the same Banach/operator norm.
Stationarity is an explicit remaining spectral obligation, not an endpoint assumption. -/
theorem window_error_norm (k : ℝ → ℝ) (hk : Continuous k)
    (hki : Integrable k) (hk0 : ∀ s, 0 ≤ k s) (hk1 : ∫ s, k s = 1)
    (T S : ℝ) (hS : 0 ≤ S) (x : E)
    (hstationary : ∀ t, a.flow t (a.fullFilter k x) = a.fullFilter k x) :
    ‖a.timeIntegral T x - a.windowEstimate k T S x‖ ≤
      3 * |T| * (1 - windowMass k S) * ‖x‖ := by
  have hm := lost_mass_nonneg k hki hk0 hk1 S hS
  have he : ‖a.windowFilter k S x - a.fullFilter k x‖ ≤
      (1 - windowMass k S) * ‖x‖ := by
    simpa only [norm_sub_rev] using a.filter_tail_norm k hk hki hk0 hk1 S hS x
  rw [a.window_error_identity k hk T S x (a.fullFilter k x) hstationary]
  calc
    _ ≤ ‖(1 - windowMass k S) • a.timeIntegral T x‖ +
        ‖a.timeIntegralCLM T (a.windowFilter k S x - a.fullFilter k x)‖ +
        ‖T • (a.windowFilter k S x - a.fullFilter k x)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
    _ = (1 - windowMass k S) * ‖a.timeIntegral T x‖ +
        ‖a.timeIntegral T (a.windowFilter k S x - a.fullFilter k x)‖ +
        |T| * ‖a.windowFilter k S x - a.fullFilter k x‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hm, timeIntegralCLM_apply]
    _ ≤ (1 - windowMass k S) * (|T| * ‖x‖) +
        |T| * ((1 - windowMass k S) * ‖x‖) +
        |T| * ((1 - windowMass k S) * ‖x‖) := by
      apply add_le_add
      · apply add_le_add
        · exact mul_le_mul_of_nonneg_left (a.timeIntegral_norm T x) hm
        · exact (a.timeIntegral_norm T _).trans
            (mul_le_mul_of_nonneg_left he (abs_nonneg T))
      · exact mul_le_mul_of_nonneg_left he (abs_nonneg T)
    _ = _ := by ring

/-- Unit-observable form with an explicit tail budget; valid also when zero modes remain. -/
theorem window_error_budget (k : ℝ → ℝ) (hk : Continuous k)
    (hki : Integrable k) (hk0 : ∀ s, 0 ≤ k s) (hk1 : ∫ s, k s = 1)
    (T S η : ℝ) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (htail : 1 - windowMass k S ≤ η) (x : E) (hx : ‖x‖ ≤ 1)
    (hstationary : ∀ t, a.flow t (a.fullFilter k x) = a.fullFilter k x) :
    ‖a.timeIntegral T x - a.windowEstimate k T S x‖ ≤ 3 * T * η := by
  have hm := lost_mass_nonneg k hki hk0 hk1 S hS
  have hη : 0 ≤ η := hm.trans htail
  apply (a.window_error_norm k hk hki hk0 hk1 T S hS x hstationary).trans
  rw [abs_of_nonneg hT]
  calc
    3 * T * (1 - windowMass k S) * ‖x‖ ≤ 3 * T * η * 1 := by gcongr
    _ = _ := by ring

private theorem abs_le_of_mem_zero_uIoc (s t : ℝ) (ht : t ∈ Ι (0 : ℝ) s) : |t| ≤ |s| := by
  rcases le_total 0 s with hs | hs
  · rw [uIoc_of_le hs] at ht
    rw [abs_of_nonneg (le_of_lt ht.1), abs_of_nonneg hs]
    exact ht.2
  · rw [uIoc_of_ge hs] at ht
    rw [abs_of_nonpos ht.2, abs_of_nonpos hs]
    linarith [ht.1]

theorem flow_timeIntegral_eq_integral (T s : ℝ) (x : E) :
    a.flow T (a.timeIntegral s x) = ∫ t in 0..s, a.flow (T+t) x := by
  rw [timeIntegral, ← (a.flow T).intervalIntegral_comp_comm
    ((a.continuous_orbit x).intervalIntegrable 0 s)]
  simp only [← a.flow_add]

omit [CompleteSpace E] in
private theorem weighted_window_norm (k : ℝ → ℝ) (hk : Continuous k)
    (hk0 : ∀ s, 0 ≤ k s) (S C : ℝ) (hS : 0 ≤ S) (F : ℝ → E)
    (hF : ∀ s ∈ Ioc (-S) S, ‖F s‖ ≤ C) :
    ‖∫ s in -S..S, k s • F s‖ ≤ windowMass k S * C := by
  calc
    _ ≤ ∫ s in -S..S, k s * C := by
      apply intervalIntegral.norm_integral_le_of_norm_le (by linarith : -S ≤ S) _
        ((hk.mul continuous_const).intervalIntegrable (μ := volume) (-S) S)
      filter_upwards [] with s hs
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hk0 s)]
      exact mul_le_mul_of_nonneg_left (hF s hs) (hk0 s)
    _ = _ := by rw [intervalIntegral.integral_mul_const]; rfl

omit [CompleteSpace E] in
theorem windowFilter_difference_norm (b : Dynamics E) (k : ℝ → ℝ)
    (hk : Continuous k) (hk0 : ∀ s, 0 ≤ k s) (S ζ : ℝ) (hS : 0 ≤ S)
    (x y : E) (hloc : ∀ s ∈ Ioc (-S) S, ‖a.flow s x - b.flow s y‖ ≤ ζ) :
    ‖a.windowFilter k S x - b.windowFilter k S y‖ ≤ windowMass k S * ζ := by
  rw [windowFilter, windowFilter]
  have hsub := intervalIntegral.integral_sub (μ := volume)
    (f := fun s => k s • a.flow s x) (g := fun s => k s • b.flow s y)
    ((hk.smul (a.continuous_orbit x)).intervalIntegrable (μ := volume) (-S) S)
    ((hk.smul (b.continuous_orbit y)).intervalIntegrable (μ := volume) (-S) S)
  rw [← hsub]
  simp only [← smul_sub]
  exact weighted_window_norm k hk hk0 S ζ hS _ hloc

theorem windowPrimitive_flow_difference_norm (b : Dynamics E) (k : ℝ → ℝ)
    (hk : Continuous k) (hk0 : ∀ s, 0 ≤ k s) (T S ζ : ℝ)
    (hS : 0 ≤ S) (hζ : 0 ≤ ζ) (x y : E)
    (hloc : ∀ t, |t| ≤ |T|+S → ‖a.flow t x - b.flow t y‖ ≤ ζ) :
    ‖a.flow T (a.windowPrimitive k S x) - b.flow T (b.windowPrimitive k S y)‖ ≤
      windowMass k S * (S*ζ) := by
  have shift (c : Dynamics E) (z : E) :
      c.flow T (c.windowPrimitive k S z) =
        -(∫ s in -S..S, k s • c.flow T (c.timeIntegral s z)) := by
    rw [windowPrimitive, map_neg]
    have hcomp := (c.flow T).intervalIntegral_comp_comm (μ := volume)
      (f := fun s => k s • c.timeIntegral s z)
      ((hk.smul (c.continuous_timeIntegral z)).intervalIntegrable (μ := volume) (-S) S)
    rw [← hcomp]
    simp only [map_smul]
  have ha : Continuous (fun s => k s • a.flow T (a.timeIntegral s x)) :=
    hk.smul ((a.flow T).continuous.comp (a.continuous_timeIntegral x))
  have hb : Continuous (fun s => k s • b.flow T (b.timeIntegral s y)) :=
    hk.smul ((b.flow T).continuous.comp (b.continuous_timeIntegral y))
  rw [shift a x, shift b y, neg_sub_neg, norm_sub_rev,
    ← intervalIntegral.integral_sub (ha.intervalIntegrable (μ := volume) (-S) S) (hb.intervalIntegrable (μ := volume) (-S) S)]
  simp only [← smul_sub]
  apply weighted_window_norm k hk hk0 S (S*ζ) hS
  intro s hs
  have hsabs : |s| ≤ S := abs_le.mpr ⟨le_of_lt hs.1, hs.2⟩
  have hai : IntervalIntegrable (fun t => a.flow (T+t) x) volume 0 s :=
    ((a.continuous_orbit x).comp (continuous_const.add continuous_id)).intervalIntegrable 0 s
  have hbi : IntervalIntegrable (fun t => b.flow (T+t) y) volume 0 s :=
    ((b.continuous_orbit y).comp (continuous_const.add continuous_id)).intervalIntegrable 0 s
  rw [a.flow_timeIntegral_eq_integral, b.flow_timeIntegral_eq_integral,
    ← intervalIntegral.integral_sub hai hbi]
  calc
    _ ≤ ζ * |s-0| := intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => by
      apply hloc
      exact (abs_add_le T t).trans
        (add_le_add (le_refl _) ((abs_le_of_mem_zero_uIoc s t ht).trans hsabs)))
    _ ≤ S*ζ := by rw [sub_zero]; nlinarith

/-- Continuous locality is applied before quadrature, so no cut spectral gap is needed. -/
theorem windowEstimate_locality (b : Dynamics E) (k : ℝ → ℝ)
    (hk : Continuous k) (hki : Integrable k) (hk0 : ∀ s, 0 ≤ k s)
    (hk1 : ∫ s, k s = 1) (T S ζ : ℝ) (hT : 0 ≤ T) (hS : 0 ≤ S) (hζ : 0 ≤ ζ)
    (x y : E) (hloc : ∀ t, |t| ≤ T+S → ‖a.flow t x - b.flow t y‖ ≤ ζ) :
    ‖a.windowEstimate k T S x - b.windowEstimate k T S y‖ ≤ (T+2*S)*ζ := by
  have hD := a.windowFilter_difference_norm b k hk hk0 S ζ hS x y (fun s hs => by
    apply hloc
    have habs : |s| ≤ S := abs_le.mpr ⟨le_of_lt hs.1, hs.2⟩
    linarith)
  have hP := a.windowPrimitive_flow_difference_norm b k hk hk0 0 S ζ hS hζ x y
    (fun t ht => hloc t (by simp only [abs_zero, zero_add] at ht; linarith))
  simp only [a.flow_zero, b.flow_zero] at hP
  have hQ := a.windowPrimitive_flow_difference_norm b k hk hk0 T S ζ hS hζ x y
    (fun t ht => hloc t (by simpa only [abs_of_nonneg hT] using ht))
  have hid : a.windowEstimate k T S x - b.windowEstimate k T S y =
      T • (a.windowFilter k S x - b.windowFilter k S y) +
      (a.flow T (a.windowPrimitive k S x) - b.flow T (b.windowPrimitive k S y)) -
      (a.windowPrimitive k S x - b.windowPrimitive k S y) := by
    dsimp [windowEstimate]; module
  rw [hid]
  have hm : windowMass k S ≤ 1 := by linarith [lost_mass_nonneg k hki hk0 hk1 S hS]
  calc
    _ ≤ ‖T • (a.windowFilter k S x - b.windowFilter k S y)‖ +
        ‖a.flow T (a.windowPrimitive k S x) - b.flow T (b.windowPrimitive k S y)‖ +
        ‖a.windowPrimitive k S x - b.windowPrimitive k S y‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
    _ ≤ T*(windowMass k S * ζ) + windowMass k S*(S*ζ) + windowMass k S*(S*ζ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hT]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hD hT) hQ) hP
    _ = (T+2*S)*windowMass k S*ζ := by ring
    _ ≤ (T+2*S)*ζ := by
      calc (T+2*S)*windowMass k S*ζ ≤ (T+2*S)*1*ζ := by gcongr
           _ = _ := by ring

end Dynamics
end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution
