import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleRayleighQuotientAndSpectralGap
set_option backward.isDefEq.respectTransparency false
/-!
# Reversible even-power positivity $\langle f, P^{2t}f\rangle_\pi \ge 0$, $t$-step iterated Dirichlet energy $\mathcal{E}^{(t)}_S(f)$, monotone energy relaxation, and Cesàro Dirichlet energy

This module establishes the even-power spectral positivity and multi-step Dirichlet energy
relaxation calculus for reversible Markov kernels `S : CouplingSource Ω`:
1. **Reversible Even-Power Positivity & $2t$-Step Inner-Product Variance Identity**:
   - Under `S.DetailedBalanced π_prob`, proves `0 ≤ stationaryInner π_prob f (iterKernelAct S (2 * t) f)`
     (`stationaryInner_iterKernelAct_two_mul_nonneg`).
   - Proves `stationaryVariance_iterKernelAct_eq_stationaryInner_two_mul`:
     `stationaryVariance π.prob (iterKernelAct S t f) = stationaryInner π.prob f (iterKernelAct S (2 * t) f) - (stationaryExpectation π.prob f) ^ 2`.
   - Deduces the two-sided sandwich `(stationaryExpectation π.prob f) ^ 2 ≤ stationaryInner π.prob f (iterKernelAct S (2 * t) f) ≤ stationaryInner π.prob f f`
     and antitonicity in `t` (`stationaryInner_iterKernelAct_two_mul_anti`).
2. **$t$-Step Iterated Dirichlet Energy (`iterDirichletEnergy`) & Monotone Energy Relaxation**:
   - Defines `iterDirichletEnergy S π_prob t f = stationaryInner π_prob f f - stationaryInner π_prob f (iterKernelAct S t f)`.
   - Proves base evaluations at $t = 0$ (`= 0`) and $t = 1$ (`= dirichletForm S π.prob f`),
     shift invariance (`iterDirichletEnergy_shift_const`), and the exact reversible
     even-step variance-drop identity `iterDirichletEnergy_two_mul_eq_variance_diff`:
     `iterDirichletEnergy S π.prob (2 * t) f = stationaryVariance π.prob f - stationaryVariance π.prob (iterKernelAct S t f)`.
   - Deduces non-negativity, upper bound by `stationaryVariance π.prob f`, monotonicity in `t`,
     and explicit geometric lower bounds `(1 - (1 - α) ^ (2 * t)) * stationaryVariance π.prob f`
     for `refreshSource` and `lazyRefreshSource`.
3. **Cesàro Dirichlet Energy (`cesaroDirichletEnergy`) & Master Synthesis**:
   - Defines `cesaroDirichletEnergy S π_prob t f` and proves its exact Cesàro decomposition
     `cesaroDirichletEnergy_eq_cesaro_iterDirichletEnergy` as the time-average of
     `iterDirichletEnergy S π_prob s f`.
   - Packages all results into `general_reversible_even_power_positivity_and_dirichlet_synthesis`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder


variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ## 1. Reversible Even-Power Positivity $\langle f, P^{2t}f\rangle_\pi \ge 0$ & $2t$-Step Inner-Product Variance Identity -/

/-- Under `S.DetailedBalanced π_prob` and `0 ≤ π_prob`, every even iterate `iterKernelAct S (2 * t)`
has non-negative $L^2(\pi)$ quadratic form `0 ≤ ⟨f, P^{2t} f⟩_π`. -/
theorem stationaryInner_iterKernelAct_two_mul_nonneg
    (S : CouplingSource Ω) {π_prob : Ω → ℝ}
    (hpos : ∀ x : Ω, 0 ≤ π_prob x)
    (hDB : S.DetailedBalanced π_prob) (t : ℕ) (f : Ω → ℝ) :
    0 ≤ stationaryInner π_prob f (iterKernelAct S (2 * t) f) := by
  rw [← stationaryInner_iterKernelAct_self_eq_two_mul S π_prob hDB t f]
  exact stationaryInner_self_nonneg hpos (iterKernelAct S t f)

/-- Exact $2t$-step inner-product representation of `stationaryVariance π.prob (iterKernelAct S t f)`
under `S.DetailedBalanced π.prob`:
`Var_π(P^t f) = ⟨f, P^{2t} f⟩_π - (𝔼_π[f])^2`. -/
theorem stationaryVariance_iterKernelAct_eq_stationaryInner_two_mul
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (t : ℕ) (f : Ω → ℝ) :
    stationaryVariance π.prob (iterKernelAct S t f) =
      stationaryInner π.prob f (iterKernelAct S (2 * t) f) -
        (stationaryExpectation π.prob f) ^ 2 := by
  rw [stationaryVariance_eq_stationaryInner_sub_sq π.normalized (iterKernelAct S t f),
    stationaryInner_iterKernelAct_self_eq_two_mul S π.prob hDB t f,
    stationaryExpectation_iterKernelAct S π t f]

/-- Lower bound `(𝔼_π[f])^2 ≤ ⟨f, P^{2t} f⟩_π` under `S.DetailedBalanced π.prob`. -/
theorem sq_stationaryExpectation_le_stationaryInner_iterKernelAct_two_mul
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (t : ℕ) (f : Ω → ℝ) :
    (stationaryExpectation π.prob f) ^ 2 ≤
      stationaryInner π.prob f (iterKernelAct S (2 * t) f) := by
  have hvar : 0 ≤ stationaryVariance π.prob (iterKernelAct S t f) :=
    stationaryVariance_nonneg (fun x => le_of_lt (π.positive x)) (iterKernelAct S t f)
  rw [stationaryVariance_iterKernelAct_eq_stationaryInner_two_mul S π hDB t f] at hvar
  linarith

/-- Upper bound `⟨f, P^{2t} f⟩_π ≤ ⟨f, f⟩_π` under `S.DetailedBalanced π.prob`. -/
theorem stationaryInner_iterKernelAct_two_mul_le_self
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (t : ℕ) (f : Ω → ℝ) :
    stationaryInner π.prob f (iterKernelAct S (2 * t) f) ≤
      stationaryInner π.prob f f := by
  have hle := stationaryVariance_iterKernelAct_le S π t f
  rw [stationaryVariance_iterKernelAct_eq_stationaryInner_two_mul S π hDB t f,
    stationaryVariance_eq_stationaryInner_sub_sq π.normalized f] at hle
  linarith

/-- Antitonicity of `⟨f, P^{2t} f⟩_π` in `t` under `S.DetailedBalanced π.prob`:
if `s ≤ t`, then `⟨f, P^{2t} f⟩_π ≤ ⟨f, P^{2s} f⟩_π`. -/
theorem stationaryInner_iterKernelAct_two_mul_anti
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) {s t : ℕ} (hst : s ≤ t) (f : Ω → ℝ) :
    stationaryInner π.prob f (iterKernelAct S (2 * t) f) ≤
      stationaryInner π.prob f (iterKernelAct S (2 * s) f) := by
  have hmono := stationaryVariance_iterKernelAct_mono S π hst f
  rw [stationaryVariance_iterKernelAct_eq_stationaryInner_two_mul S π hDB t f,
    stationaryVariance_iterKernelAct_eq_stationaryInner_two_mul S π hDB s f] at hmono
  linarith

/-! ## 2. $t$-Step Iterated Dirichlet Energy $\mathcal{E}^{(t)}_S(f) := \langle f, (I - P^t)f\rangle_\pi$ & Monotone Energy Relaxation -/

/-- Linearity of `iterKernelAct` under observable subtraction. -/
theorem iterKernelAct_sub (S : CouplingSource Ω) (s : ℕ) (f g : Ω → ℝ) (x : Ω) :
    iterKernelAct S s (fun y => f y - g y) x =
      iterKernelAct S s f x - iterKernelAct S s g x := by
  dsimp [iterKernelAct]
  simp only [mul_sub, Finset.sum_sub_distrib]

/-- The $t$-step iterated Dirichlet energy
`iterDirichletEnergy S π_prob t f = stationaryInner π_prob f f - stationaryInner π_prob f (iterKernelAct S t f)`. -/
noncomputable def iterDirichletEnergy
    (S : CouplingSource Ω) (π_prob : Ω → ℝ) (t : ℕ) (f : Ω → ℝ) : ℝ :=
  stationaryInner π_prob f f - stationaryInner π_prob f (iterKernelAct S t f)

/-- At $t = 0$, `iterDirichletEnergy S π_prob 0 f = 0`. -/
@[simp] theorem iterDirichletEnergy_zero
    (S : CouplingSource Ω) (π_prob : Ω → ℝ) (f : Ω → ℝ) :
    iterDirichletEnergy S π_prob 0 f = 0 := by
  unfold iterDirichletEnergy
  have h0 : iterKernelAct S 0 f = f := by
    ext x
    exact iterKernelAct_zero S f x
  rw [h0, sub_self]

/-- At $t = 1$, `iterDirichletEnergy S π.prob 1 f` coincides with `dirichletForm S π.prob f`. -/
@[simp] theorem iterDirichletEnergy_one
    (S : CouplingSource Ω) (π : StationaryLaw S) (f : Ω → ℝ) :
    iterDirichletEnergy S π.prob 1 f = dirichletForm S π.prob f := by
  unfold iterDirichletEnergy
  have h1 : iterKernelAct S 1 f = kernelAct S f := by
    ext x
    exact iterKernelAct_one S f x
  rw [h1, dirichletForm_eq_stationaryInner_sub_kernelAct S π f]

/-- Inner-product representation of `iterDirichletEnergy`:
`iterDirichletEnergy S π_prob t f = stationaryInner π_prob f (fun x => f x - iterKernelAct S t f x)`. -/
theorem iterDirichletEnergy_eq_stationaryInner_sub_right
    (S : CouplingSource Ω) (π_prob : Ω → ℝ) (t : ℕ) (f : Ω → ℝ) :
    iterDirichletEnergy S π_prob t f =
      stationaryInner π_prob f (fun x => f x - iterKernelAct S t f x) := by
  unfold iterDirichletEnergy
  rw [stationaryInner_sub_right]

/-- Shift invariance of `iterDirichletEnergy` under subtracting a constant `c`
for any stationary law `π : StationaryLaw S`. -/
theorem iterDirichletEnergy_shift_const
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (f : Ω → ℝ) (c : ℝ) :
    iterDirichletEnergy S π.prob t (fun x => f x - c) =
      iterDirichletEnergy S π.prob t f := by
  rw [iterDirichletEnergy_eq_stationaryInner_sub_right,
    iterDirichletEnergy_eq_stationaryInner_sub_right]
  have hdiff :
      (fun x => (f x - c) - iterKernelAct S t (fun y => f y - c) x) =
        fun x => f x - iterKernelAct S t f x := by
    ext x
    rw [iterKernelAct_sub, iterKernelAct_const]
    ring
  rw [hdiff, stationaryInner_sub_left, stationaryInner_const_left,
    stationaryExpectation_sub, stationaryExpectation_iterKernelAct S π t f,
    sub_self, mul_zero, sub_zero]

/-- Covariance decomposition of `iterDirichletEnergy`:
`iterDirichletEnergy S π.prob t f = stationaryVariance π.prob f - (stationaryInner π.prob f (iterKernelAct S t f) - (stationaryExpectation π.prob f) ^ 2)`. -/
theorem iterDirichletEnergy_eq_stationaryVariance_sub_cov
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (f : Ω → ℝ) :
    iterDirichletEnergy S π.prob t f =
      stationaryVariance π.prob f -
        (stationaryInner π.prob f (iterKernelAct S t f) -
          (stationaryExpectation π.prob f) ^ 2) := by
  unfold iterDirichletEnergy
  rw [stationaryVariance_eq_stationaryInner_sub_sq π.normalized f]
  ring

/-- Under `S.DetailedBalanced π.prob`, the $2t$-step iterated Dirichlet energy equals
the $t$-step variance drop:
`iterDirichletEnergy S π.prob (2 * t) f = stationaryVariance π.prob f - stationaryVariance π.prob (iterKernelAct S t f)`. -/
theorem iterDirichletEnergy_two_mul_eq_variance_diff
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (t : ℕ) (f : Ω → ℝ) :
    iterDirichletEnergy S π.prob (2 * t) f =
      stationaryVariance π.prob f -
        stationaryVariance π.prob (iterKernelAct S t f) := by
  rw [iterDirichletEnergy_eq_stationaryVariance_sub_cov S π (2 * t) f,
    stationaryVariance_iterKernelAct_eq_stationaryInner_two_mul S π hDB t f]

/-- Non-negativity of `iterDirichletEnergy S π.prob (2 * t) f` under `S.DetailedBalanced π.prob`. -/
theorem iterDirichletEnergy_two_mul_nonneg
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (t : ℕ) (f : Ω → ℝ) :
    0 ≤ iterDirichletEnergy S π.prob (2 * t) f := by
  rw [iterDirichletEnergy_two_mul_eq_variance_diff S π hDB t f]
  linarith [stationaryVariance_iterKernelAct_le S π t f]

/-- Upper bound `iterDirichletEnergy S π.prob (2 * t) f ≤ stationaryVariance π.prob f`
under `S.DetailedBalanced π.prob`. -/
theorem iterDirichletEnergy_two_mul_le_stationaryVariance
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (t : ℕ) (f : Ω → ℝ) :
    iterDirichletEnergy S π.prob (2 * t) f ≤ stationaryVariance π.prob f := by
  rw [iterDirichletEnergy_two_mul_eq_variance_diff S π hDB t f]
  have hnonneg : 0 ≤ stationaryVariance π.prob (iterKernelAct S t f) :=
    stationaryVariance_nonneg (fun x => le_of_lt (π.positive x)) (iterKernelAct S t f)
  linarith

/-- Monotonicity of `iterDirichletEnergy S π.prob (2 * t) f` in `t` under `S.DetailedBalanced π.prob`:
if `s ≤ t`, then `iterDirichletEnergy S π.prob (2 * s) f ≤ iterDirichletEnergy S π.prob (2 * t) f`. -/
theorem iterDirichletEnergy_two_mul_mono
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) {s t : ℕ} (hst : s ≤ t) (f : Ω → ℝ) :
    iterDirichletEnergy S π.prob (2 * s) f ≤
      iterDirichletEnergy S π.prob (2 * t) f := by
  rw [iterDirichletEnergy_two_mul_eq_variance_diff S π hDB s f,
    iterDirichletEnergy_two_mul_eq_variance_diff S π hDB t f]
  linarith [stationaryVariance_iterKernelAct_mono S π hst f]

/-- Quantitative lower bound on the $2t$-step iterated Dirichlet energy of `refreshSource`
under `S.DetailedBalanced π.prob`:
`(1 - (1 - α) ^ (2 * t)) * stationaryVariance π.prob f ≤ iterDirichletEnergy (refreshSource ...) π.prob (2 * t) f`. -/
theorem iterDirichletEnergy_two_mul_refreshSource_ge
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hDB : S.DetailedBalanced π.prob) (t : ℕ) (f : Ω → ℝ) :
    (1 - (1 - α) ^ (2 * t)) * stationaryVariance π.prob f ≤
      iterDirichletEnergy (refreshSource S π α hα0 hα1) π.prob (2 * t) f := by
  have hDB_ref :
      (refreshSource S π α hα0 hα1).DetailedBalanced (refreshLaw S π α hα0 hα1).prob :=
    detailedBalanced_refreshSource S π α hα0 hα1 hDB
  have hid :=
    iterDirichletEnergy_two_mul_eq_variance_diff
      (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1) hDB_ref t f
  change iterDirichletEnergy (refreshSource S π α hα0 hα1) π.prob (2 * t) f =
    stationaryVariance π.prob f -
      stationaryVariance π.prob (iterKernelAct (refreshSource S π α hα0 hα1) t f) at hid
  have hle := stationaryVariance_iterKernelAct_refreshSource_le S π α hα0 hα1 t f
  linarith

/-- Quantitative lower bound on the $2t$-step iterated Dirichlet energy of `lazyRefreshSource`
under `S.DetailedBalanced π.prob`:
`(1 - (1 - α_ref) ^ (2 * t)) * stationaryVariance π.prob f ≤ iterDirichletEnergy (lazyRefreshSource ...) π.prob (2 * t) f`. -/
theorem iterDirichletEnergy_two_mul_lazyRefreshSource_ge
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    (hDB : S.DetailedBalanced π.prob) (t : ℕ) (f : Ω → ℝ) :
    (1 - (1 - α_ref) ^ (2 * t)) * stationaryVariance π.prob f ≤
      iterDirichletEnergy
        (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1) π.prob (2 * t) f :=
  iterDirichletEnergy_two_mul_refreshSource_ge
    (lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0))
    (lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π)
    α_ref hr0 hr1
    (detailedBalanced_lazySource (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) hDB)
    t f

/-! ## 3. Cesàro Dirichlet Energy $\bar{\mathcal{E}}_t(f) := \langle f, (I - \bar{P}_t)f\rangle_\pi$ -/

/-- The $t$-step Cesàro Dirichlet energy
`cesaroDirichletEnergy S π_prob t f = stationaryInner π_prob f f - stationaryInner π_prob f (cesaroKernelAct S t f)`. -/
noncomputable def cesaroDirichletEnergy
    (S : CouplingSource Ω) (π_prob : Ω → ℝ) (t : ℕ) (f : Ω → ℝ) : ℝ :=
  stationaryInner π_prob f f - stationaryInner π_prob f (cesaroKernelAct S t f)

/-- At $t = 0$, `cesaroDirichletEnergy S π_prob 0 f = 0`. -/
@[simp] theorem cesaroDirichletEnergy_zero
    (S : CouplingSource Ω) (π_prob : Ω → ℝ) (f : Ω → ℝ) :
    cesaroDirichletEnergy S π_prob 0 f = 0 := by
  unfold cesaroDirichletEnergy
  have h0 : cesaroKernelAct S 0 f = f := by
    ext x
    exact cesaroKernelAct_zero S f x
  rw [h0, sub_self]

/-- Inner-product representation of `cesaroDirichletEnergy`:
`cesaroDirichletEnergy S π_prob t f = stationaryInner π_prob f (fun x => f x - cesaroKernelAct S t f x)`. -/
theorem cesaroDirichletEnergy_eq_stationaryInner_sub_right
    (S : CouplingSource Ω) (π_prob : Ω → ℝ) (t : ℕ) (f : Ω → ℝ) :
    cesaroDirichletEnergy S π_prob t f =
      stationaryInner π_prob f (fun x => f x - cesaroKernelAct S t f x) := by
  unfold cesaroDirichletEnergy
  rw [stationaryInner_sub_right]

/-- `cesaroDirichletEnergy` equals the $(t + 1)$-point Cesàro time-average of `iterDirichletEnergy`:
`cesaroDirichletEnergy S π_prob t f = (t + 1)⁻¹ * ∑ s ∈ Finset.range (t + 1), iterDirichletEnergy S π_prob s f`. -/
theorem cesaroDirichletEnergy_eq_cesaro_iterDirichletEnergy
    (S : CouplingSource Ω) (π_prob : Ω → ℝ) (t : ℕ) (f : Ω → ℝ) :
    cesaroDirichletEnergy S π_prob t f =
      (t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), iterDirichletEnergy S π_prob s f := by
  unfold cesaroDirichletEnergy iterDirichletEnergy
  have hright :
      stationaryInner π_prob f (cesaroKernelAct S t f) =
        (t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), stationaryInner π_prob f (iterKernelAct S s f) := by
    unfold stationaryInner cesaroKernelAct
    simp_rw [← mul_assoc, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hne : (t : ℝ) + 1 ≠ 0 := by positivity
  have hmul : (t + 1 : ℝ)⁻¹ * ((t + 1 : ℕ) : ℝ) = 1 := by
    push_cast
    exact inv_mul_cancel₀ hne
  rw [hright, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_sub, ← mul_assoc, hmul, one_mul]

/-- Shift invariance of `cesaroDirichletEnergy` under subtracting a constant `c`
for any stationary law `π : StationaryLaw S`. -/
theorem cesaroDirichletEnergy_shift_const
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (t : ℕ) (f : Ω → ℝ) (c : ℝ) :
    cesaroDirichletEnergy S π.prob t (fun x => f x - c) =
      cesaroDirichletEnergy S π.prob t f := by
  rw [cesaroDirichletEnergy_eq_cesaro_iterDirichletEnergy,
    cesaroDirichletEnergy_eq_cesaro_iterDirichletEnergy]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  exact iterDirichletEnergy_shift_const S π s f c

/-! ## 4. Joint Even-Power Positivity & Iterated Dirichlet Synthesis -/

/-- Joint synthesis package bundling reversible even-power inner-product positivity,
even-step covariance-to-variance bridge, Cauchy-Schwarz lower bound, even-step iterated
Dirichlet energy variance-relaxation identity, nonnegativity, monotonicity, and Cesàro
Dirichlet energy averaging. -/
theorem general_reversible_even_power_positivity_and_dirichlet_synthesis
    (S : CouplingSource Ω) (π : StationaryLaw S) (hDB : S.DetailedBalanced π.prob)
    {s t : ℕ} (hst : s ≤ t) (f : Ω → ℝ) :
    0 ≤ stationaryInner π.prob f (iterKernelAct S (2 * t) f) ∧
      stationaryInner π.prob f (iterKernelAct S (2 * t) f) ≤ stationaryInner π.prob f f ∧
      stationaryInner π.prob f (iterKernelAct S (2 * t) f) ≤
        stationaryInner π.prob f (iterKernelAct S (2 * s) f) ∧
      iterDirichletEnergy S π.prob (2 * t) f =
        stationaryVariance π.prob f - stationaryVariance π.prob (iterKernelAct S t f) ∧
      0 ≤ iterDirichletEnergy S π.prob (2 * t) f ∧
      iterDirichletEnergy S π.prob (2 * t) f ≤ stationaryVariance π.prob f ∧
      iterDirichletEnergy S π.prob (2 * s) f ≤ iterDirichletEnergy S π.prob (2 * t) f ∧
      cesaroDirichletEnergy S π.prob t f =
        (t + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (t + 1), iterDirichletEnergy S π.prob k f :=
  ⟨stationaryInner_iterKernelAct_two_mul_nonneg S (fun x => le_of_lt (π.positive x)) hDB t f,
    stationaryInner_iterKernelAct_two_mul_le_self S π hDB t f,
    stationaryInner_iterKernelAct_two_mul_anti S π hDB hst f,
    iterDirichletEnergy_two_mul_eq_variance_diff S π hDB t f,
    iterDirichletEnergy_two_mul_nonneg S π hDB t f,
    iterDirichletEnergy_two_mul_le_stationaryVariance S π hDB t f,
    iterDirichletEnergy_two_mul_mono S π hDB hst f,
    cesaroDirichletEnergy_eq_cesaro_iterDirichletEnergy S π.prob t f⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleEvenPowerPositivityAndDirichlet

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (stationaryInner_iterKernelAct_two_mul_nonneg
   stationaryVariance_iterKernelAct_eq_stationaryInner_two_mul
   sq_stationaryExpectation_le_stationaryInner_iterKernelAct_two_mul
   stationaryInner_iterKernelAct_two_mul_le_self
   stationaryInner_iterKernelAct_two_mul_anti
   iterKernelAct_sub
   iterDirichletEnergy
   iterDirichletEnergy_zero
   iterDirichletEnergy_one
   iterDirichletEnergy_eq_stationaryInner_sub_right
   iterDirichletEnergy_shift_const
   iterDirichletEnergy_eq_stationaryVariance_sub_cov
   iterDirichletEnergy_two_mul_eq_variance_diff
   iterDirichletEnergy_two_mul_nonneg
   iterDirichletEnergy_two_mul_le_stationaryVariance
   iterDirichletEnergy_two_mul_mono
   iterDirichletEnergy_two_mul_refreshSource_ge
   iterDirichletEnergy_two_mul_lazyRefreshSource_ge
   cesaroDirichletEnergy
   cesaroDirichletEnergy_zero
   cesaroDirichletEnergy_eq_stationaryInner_sub_right
   cesaroDirichletEnergy_eq_cesaro_iterDirichletEnergy
   cesaroDirichletEnergy_shift_const
   general_reversible_even_power_positivity_and_dirichlet_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleEvenPowerPositivityAndDirichlet

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (stationaryInner_iterKernelAct_two_mul_nonneg
   stationaryVariance_iterKernelAct_eq_stationaryInner_two_mul
   sq_stationaryExpectation_le_stationaryInner_iterKernelAct_two_mul
   stationaryInner_iterKernelAct_two_mul_le_self
   stationaryInner_iterKernelAct_two_mul_anti
   iterKernelAct_sub
   iterDirichletEnergy
   iterDirichletEnergy_zero
   iterDirichletEnergy_one
   iterDirichletEnergy_eq_stationaryInner_sub_right
   iterDirichletEnergy_shift_const
   iterDirichletEnergy_eq_stationaryVariance_sub_cov
   iterDirichletEnergy_two_mul_eq_variance_diff
   iterDirichletEnergy_two_mul_nonneg
   iterDirichletEnergy_two_mul_le_stationaryVariance
   iterDirichletEnergy_two_mul_mono
   iterDirichletEnergy_two_mul_refreshSource_ge
   iterDirichletEnergy_two_mul_lazyRefreshSource_ge
   cesaroDirichletEnergy
   cesaroDirichletEnergy_zero
   cesaroDirichletEnergy_eq_stationaryInner_sub_right
   cesaroDirichletEnergy_eq_cesaro_iterDirichletEnergy
   cesaroDirichletEnergy_shift_const
   general_reversible_even_power_positivity_and_dirichlet_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
