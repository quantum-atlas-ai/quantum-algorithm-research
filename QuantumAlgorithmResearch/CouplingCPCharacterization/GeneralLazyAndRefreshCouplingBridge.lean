import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralUniformMinorizationAndErgodicBridge
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# General two-way coupling mixtures, lazy couplings, and Doeblin reset/refresh bridges

This module removes the equal-kernel restriction (`S₀.kernel = S₁.kernel`) of `convexSource`
by introducing general two-way coupling mixtures `twoWaySource S₀ S₁ α hα0 hα1` that mix both
the one-copy Markov kernel and the two-copy coupling of any two sources sharing a common
stationary distribution `π₀.prob = π₁.prob`:
1. **General Two-Way Coupling Mixture (`twoWaySource` & `twoWayLaw`)**:
   - Mixes any two couplings `(S₀, S₁)` with weights `(1 - α, α)` (`0 ≤ α ≤ 1`), preserving
     any shared stationary distribution `π₀.prob = π₁.prob`.
   - Satisfies `reshuffled (twoWaySource ...) = (1 - α) • reshuffled S₀ + α • reshuffled S₁`
     and `weightedLift (twoWaySource ...) = (1 - α) • weightedLift S₀ + α • weightedLift S₁`,
     preserving complete positivity of `weightedMap`.
   - Satisfies `SourcePair.survival (twoWaySource ...) 1 x y = (1 - α) * survival S₀ 1 x y + α * survival S₁ 1 x y`,
     yielding the 1-step Doeblin bound `1 - α * γ` and quantitative `(1 / 2)^K` step complexity
     whenever `S₁` has 1-step off-diagonal survival `≤ 1 - γ`.
2. **Identity Coupling & Lazy Coupling (`identitySource`, `lazySource`, `lazyLaw`)**:
   - Defines the trivial identity coupling `identitySource Ω` (`kernel a x = δ_{a,x}`,
     `coupling a b x y = δ_{a,x} δ_{b,y}`), its 1-seed `GrandRepresentation` (`identityGrandRep`),
     complete positivity (`identitySource_completelyPositive`), and `weightedLift = id`.
   - Defines `lazySource S α hα0 hα1 := twoWaySource (identitySource Ω) S α hα0 hα1`, proving
     `weightedLift_lazySource`, CP preservation, 1-step survival `(1 - α) + α * survival S 1 x y`,
     and quantitative `(1 / 2)^K` mixing whenever `S` has 1-step survival `≤ 1 - γ`.
3. **Doeblin Reset / Teleportation Refresh Coupling (`refreshSource` & `refreshLaw`)**:
   - Defines `refreshSource S π α hα0 hα1 := twoWaySource S (coalescingSource π.prob ...) α hα0 hα1`
     for **any** coupling `S` and stationary law `π : StationaryLaw S` (without requiring
     `S.kernel` to equal the rank-1 kernel of `coalescingSource`).
   - Proves CP preservation, exact 1-step survival `(1 - α) * survival S 1 x y ≤ 1 - α`,
     exact `t`-step survival `(1 - α)^t` when `S` has zero off-diagonal coalescence, and
     unconditional `(1 / 2)^K` arbitrary-density mixing in `quantitativeMixingSteps N_ε B_c K` steps.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder


variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ## 1. General Two-Way Coupling Mixture (`twoWaySource` & `twoWayLaw`) -/

/-- Convex mixture of two couplings `S₀, S₁ : CouplingSource Ω` with weight `α ∈ [0, 1]`,
mixing both the one-copy Markov kernel and the two-copy coupling without requiring
`S₀.kernel = S₁.kernel`. -/
def twoWaySource (S₀ S₁ : CouplingSource Ω) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    CouplingSource Ω where
  kernel := fun a x => (1 - α) * S₀.kernel a x + α * S₁.kernel a x
  coupling := fun a b x y => (1 - α) * S₀.coupling a b x y + α * S₁.coupling a b x y
  nonneg := by
    intro a b x y
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hα1) (S₀.nonneg a b x y))
      (mul_nonneg hα0 (S₁.nonneg a b x y))
  stochastic := by
    intro x
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, S₀.stochastic, S₁.stochastic]
    ring
  marginal_left := by
    intro a x y
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, S₀.marginal_left, S₁.marginal_left]
  marginal_right := by
    intro b x y
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, S₀.marginal_right, S₁.marginal_right]
  absorbing := by
    intro a b x
    rw [S₀.absorbing, S₁.absorbing]
    split_ifs <;> ring
  symmetric := by
    intro a b x y
    rw [S₀.symmetric a b x y, S₁.symmetric a b x y]

/-- Any distribution shared by `π₀ : StationaryLaw S₀` and `π₁ : StationaryLaw S₁`
(`π₀.prob = π₁.prob`) is stationary for `twoWaySource S₀ S₁ α hα0 hα1`. -/
def twoWayLaw (S₀ S₁ : CouplingSource Ω) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob) :
    StationaryLaw (twoWaySource S₀ S₁ α hα0 hα1) where
  prob := π₀.prob
  positive := π₀.positive
  normalized := π₀.normalized
  stationary := by
    intro a
    have h₁ : ∑ x : Ω, S₁.kernel a x * π₀.prob x = π₀.prob a := by
      simpa only [← hprob] using π₁.stationary a
    have hterm (x : Ω) :
        (twoWaySource S₀ S₁ α hα0 hα1).kernel a x * π₀.prob x =
          (1 - α) * (S₀.kernel a x * π₀.prob x) + α * (S₁.kernel a x * π₀.prob x) := by
      dsimp [twoWaySource]
      ring
    simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, π₀.stationary a, h₁]
    ring

@[simp] theorem twoWayLaw_sourceTarget (S₀ S₁ : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob) :
    sourceTarget (twoWayLaw S₀ S₁ α hα0 hα1 π₀ π₁ hprob) = sourceTarget π₀ := rfl

@[simp] theorem twoWayLaw_diagonalTarget (S₀ S₁ : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob) :
    diagonalTarget (twoWayLaw S₀ S₁ α hα0 hα1 π₀ π₁ hprob) = diagonalTarget π₀ := rfl

/-- Exact affine linearity of the unweighted reshuffled matrix under `twoWaySource`. -/
theorem reshuffled_twoWaySource (S₀ S₁ : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    reshuffled (twoWaySource S₀ S₁ α hα0 hα1) =
      ((1 - α : ℝ) : ℂ) • reshuffled S₀ + (α : ℂ) • reshuffled S₁ := by
  ext i j
  simp [reshuffled, twoWaySource]

/-- Two-way mixtures of couplings with positive semidefinite reshuffled matrices have
positive semidefinite reshuffled matrices. -/
theorem reshuffled_twoWaySource_posSemidef (S₀ S₁ : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (h₀ : (reshuffled S₀).PosSemidef) (h₁ : (reshuffled S₁).PosSemidef) :
    (reshuffled (twoWaySource S₀ S₁ α hα0 hα1)).PosSemidef := by
  rw [reshuffled_twoWaySource]
  have hc₀ : (0 : ℂ) ≤ ((1 - α : ℝ) : ℂ) := by exact_mod_cast sub_nonneg.mpr hα1
  have hc₁ : (0 : ℂ) ≤ (α : ℂ) := by exact_mod_cast hα0
  exact (h₀.smul hc₀).add (h₁.smul hc₁)

/-- Two-way mixtures of couplings with completely positive stationary-weighted channels
induce completely positive stationary-weighted channels. -/
theorem completelyPositive_twoWaySource {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n)) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (hCP₀ : CompletelyPositive (weightedMap S₀ π₀))
    (hCP₁ : CompletelyPositive (weightedMap S₁ π₁)) :
    CompletelyPositive
      (weightedMap (twoWaySource S₀ S₁ α hα0 hα1) (twoWayLaw S₀ S₁ α hα0 hα1 π₀ π₁ hprob)) := by
  rw [weightedMap_completelyPositive_iff] at hCP₀ hCP₁ ⊢
  exact reshuffled_twoWaySource_posSemidef S₀ S₁ α hα0 hα1 hCP₀ hCP₁

/-- Linearity of `weightedLift` across `twoWaySource` under a shared stationary distribution. -/
theorem weightedLift_twoWaySource (S₀ S₁ : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (A : Matrix Ω Ω ℂ) :
    weightedLift (twoWaySource S₀ S₁ α hα0 hα1) (twoWayLaw S₀ S₁ α hα0 hα1 π₀ π₁ hprob) A =
      ((1 - α : ℝ) : ℂ) • weightedLift S₀ π₀ A +
        (α : ℂ) • weightedLift S₁ π₁ A := by
  ext x y
  simp only [weightedLift, twoWaySource, twoWayLaw, sourceAmplitude, hprob,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Exact affine linearity of step-1 classical pair survival under `twoWaySource`. -/
theorem survival_one_twoWaySource (S₀ S₁ : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x y : Ω) :
    SourcePair.survival (twoWaySource S₀ S₁ α hα0 hα1) 1 x y =
      (1 - α) * SourcePair.survival S₀ 1 x y + α * SourcePair.survival S₁ 1 x y := by
  simp only [survival_one_eq_one_sub_coalescence_mass, twoWaySource,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- If `S₁` satisfies a 1-step Doeblin bound `SourcePair.survival S₁ 1 x y ≤ 1 - γ`
for `x ≠ y`, then for **any** coupling `S₀` (even with a different kernel),
`twoWaySource S₀ S₁ α hα0 hα1` satisfies the 1-step Doeblin bound `1 - α * γ`. -/
theorem twoWaySource_doeblin_one_step_le (S₀ S₁ : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {γ : ℝ} (hstep₁ : ∀ x y : Ω, x ≠ y → SourcePair.survival S₁ 1 x y ≤ 1 - γ)
    (x y : Ω) (hxy : x ≠ y) :
    SourcePair.survival (twoWaySource S₀ S₁ α hα0 hα1) 1 x y ≤ 1 - α * γ := by
  rw [survival_one_twoWaySource]
  have h0 : SourcePair.survival S₀ 1 x y ≤ 1 :=
    (SourcePair.survival_bounds S₀ 1 x y).2
  have h1 : SourcePair.survival S₁ 1 x y ≤ 1 - γ := hstep₁ x y hxy
  have hmul0 : (1 - α) * SourcePair.survival S₀ 1 x y ≤ (1 - α) * 1 :=
    mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hα1)
  have hmul1 : α * SourcePair.survival S₁ 1 x y ≤ α * (1 - γ) :=
    mul_le_mul_of_nonneg_left h1 hα0
  linarith

/-- Quantitative step complexity for `twoWaySource S₀ S₁ α hα0 hα1`:
mixing any CP coupling `S₀` with an `α`-fraction of a 1-step Doeblin CP coupling `S₁`
sharing the same stationary distribution `π₀.prob = π₁.prob` yields a CP coupling with
1-step survival `≤ 1 - α * γ` that drives every initial density `A` within half trace
distance `(1 / 2)^K` of `sourceTarget π₀` in `quantitativeMixingSteps N_ε B_c K` steps
whenever `1 ≤ N_ε * (α * γ)`. -/
theorem twoWaySource_doeblin_quantitative_step_complexity {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n)) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (hCP₀ : CompletelyPositive (weightedMap S₀ π₀))
    (hCP₁ : CompletelyPositive (weightedMap S₁ π₁))
    {γ C_dom : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hstep₁ : ∀ x y : Fin n, x ≠ y → SourcePair.survival S₁ 1 x y ≤ 1 - γ)
    {N_ε B_c : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * (α * γ))
    (hC0 : 0 ≤ C_dom) (hCB : C_dom ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ C_dom * π₀.prob x) :
    let S_α := twoWaySource S₀ S₁ α hα0 hα1
    let π_α := twoWayLaw S₀ S₁ α hα0 hα1 π₀ π₁ hprob
    CompletelyPositive (weightedMap S_α π_α) ∧
    (∀ x y : Fin n, x ≠ y → SourcePair.survival S_α 1 x y ≤ 1 - α * γ) ∧
    (∀ (K : ℕ) (A : Operator n), A.PosSemidef → Matrix.trace A = 1 →
      Matrix.traceNorm
          (((weightedLift S_α π_α)^[quantitativeMixingSteps N_ε B_c K]) A -
            sourceTarget π₀) / 2 ≤
        (1 / 2 : ℝ) ^ K ∧
      Matrix.traceNorm
          (((weightedLift S_α π_α)^[quantitativeMixingSteps N_ε B_c (K + 1)]) A -
            sourceTarget π₀) / 2 ≤
        (1 / 2 : ℝ) ^ (K + 1)) := by
  dsimp only
  have hCP := completelyPositive_twoWaySource S₀ S₁ α hα0 hα1 π₀ π₁ hprob hCP₀ hCP₁
  have hstep := twoWaySource_doeblin_one_step_le S₀ S₁ α hα0 hα1 hstep₁
  have hαγ0 : 0 ≤ α * γ := mul_nonneg hα0 hγ0
  have hαγ1 : α * γ ≤ 1 := by nlinarith
  refine ⟨hCP, hstep, fun K A hA htr =>
    density_trace_distance_at_quantitativeMixingSteps
      (twoWaySource S₀ S₁ α hα0 hα1) (twoWayLaw S₀ S₁ α hα0 hα1 π₀ π₁ hprob)
      hCP hαγ0 hαγ1 hstep hN hC0 hCB hmass K A hA htr⟩

/-! ## 2. Identity Coupling & Lazy Coupling (`identitySource`, `lazySource`, `lazyLaw`) -/

/-- The trivial identity coupling on `Ω`, keeping every state and state pair fixed. -/
def identitySource (Ω : Type*) [Fintype Ω] [DecidableEq Ω] : CouplingSource Ω where
  kernel := fun a x => if a = x then 1 else 0
  coupling := fun a b x y => if a = x ∧ b = y then 1 else 0
  nonneg := by
    intro a b x y
    split_ifs <;> norm_num
  stochastic := by
    intro x
    simp
  marginal_left := by
    intro a x y
    by_cases hax : a = x <;> simp [hax]
  marginal_right := by
    intro b x y
    by_cases hby : b = y <;> simp [hby]
  absorbing := by
    intro a b x
    by_cases hab : a = b
    · subst hab
      simp
    · have hfalse : ¬(a = x ∧ b = x) := by
        rintro ⟨rfl, rfl⟩
        exact hab rfl
      simp [hab, hfalse]
  symmetric := by
    intro a b x y
    simp only [and_comm]

/-- Every positive normalized distribution `π` is stationary for `identitySource Ω`. -/
def identityLaw (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1) :
    StationaryLaw (identitySource Ω) where
  prob := π
  positive := hpos
  normalized := hsum
  stationary := by
    intro a
    simp [identitySource]

/-- Canonical 1-seed `GrandRepresentation` of `identitySource (Fin n)` via `image _ x = x`. -/
def identityGrandRep (n : ℕ) : GrandRepresentation (identitySource (Fin n)) 1 where
  probability := fun _ => 1
  nonneg := fun _ => by norm_num
  normalized := by simp
  image := fun _ x => x
  coupling_eq := by
    intro a b x y
    simp [identitySource, eq_comm]

/-- The stationary-weighted channel of `identitySource (Fin n)` is completely positive. -/
theorem identitySource_completelyPositive {n : ℕ}
    (π : StationaryLaw (identitySource (Fin n))) :
    CompletelyPositive (weightedMap (identitySource (Fin n)) π) :=
  (grand_channel_endpoint (identityGrandRep n) π).2.2.1

/-- `identitySource Ω` has zero off-diagonal coalescence (`x ≠ y → coupling a a x y = 0`). -/
theorem identitySource_no_coalescence (a x y : Ω) (hxy : x ≠ y) :
    (identitySource Ω).coupling a a x y = 0 := by
  have hfalse : ¬(a = x ∧ a = y) := by
    rintro ⟨rfl, rfl⟩
    exact hxy rfl
  simp [identitySource, hfalse]

/-- Pair survival of `identitySource Ω` is `if x = y then 0 else 1` at every step `t : ℕ`. -/
theorem survival_identitySource (t : ℕ) (x y : Ω) :
    SourcePair.survival (identitySource Ω) t x y = if x = y then 0 else 1 :=
  survival_eq_ite_of_no_coalescence identitySource_no_coalescence t x y

/-- `weightedLift (identitySource Ω) π` is the identity linear map on `Matrix Ω Ω ℂ`. -/
@[simp] theorem weightedLift_identitySource (π : StationaryLaw (identitySource Ω))
    (A : Matrix Ω Ω ℂ) :
    weightedLift (identitySource Ω) π A = A := by
  ext x y
  have hterm (a b : Ω) :
      (sourceAmplitude π x * sourceAmplitude π y) /
          (sourceAmplitude π a * sourceAmplitude π b) *
          ((identitySource Ω).coupling a b x y : ℂ) * A a b =
        if b = y then (if a = x then A x y else 0) else 0 := by
    by_cases hby : b = y
    · subst hby
      by_cases hax : a = x
      · subst hax
        have hne : sourceAmplitude π a * sourceAmplitude π b ≠ 0 :=
          mul_ne_zero (sourceAmplitude_ne_zero π a) (sourceAmplitude_ne_zero π b)
        change (sourceAmplitude π a * sourceAmplitude π b) /
            (sourceAmplitude π a * sourceAmplitude π b) *
            ((if a = a ∧ b = b then (1 : ℝ) else 0 : ℝ) : ℂ) * A a b = _
        rw [if_pos ⟨rfl, rfl⟩, Complex.ofReal_one, mul_one, div_self hne, one_mul,
          if_pos rfl, if_pos rfl]
      · simp [identitySource, hax]
    · simp [identitySource, hby]
  simp only [weightedLift, hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The `(1 - α)`-lazy coupling `(1 - α) I + α S` associated with any coupling `S`. -/
def lazySource (S : CouplingSource Ω) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    CouplingSource Ω :=
  twoWaySource (identitySource Ω) S α hα0 hα1

/-- Stationary law of `lazySource S α hα0 hα1` induced by `π : StationaryLaw S`. -/
def lazyLaw (S : CouplingSource Ω) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π : StationaryLaw S) :
    StationaryLaw (lazySource S α hα0 hα1) :=
  twoWayLaw (identitySource Ω) S α hα0 hα1
    (identityLaw π.prob π.positive π.normalized) π rfl

/-- `weightedLift` of `lazySource S α hα0 hα1` is `(1 - α) • id + α • weightedLift S π`. -/
theorem weightedLift_lazySource (S : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (π : StationaryLaw S) (A : Matrix Ω Ω ℂ) :
    weightedLift (lazySource S α hα0 hα1) (lazyLaw S α hα0 hα1 π) A =
      ((1 - α : ℝ) : ℂ) • A + (α : ℂ) • weightedLift S π A := by
  dsimp only [lazySource, lazyLaw]
  rw [weightedLift_twoWaySource, weightedLift_identitySource]

/-- Complete positivity of `weightedMap` is preserved under lazy damping `lazySource`. -/
theorem completelyPositive_lazySource {n : ℕ}
    (S : CouplingSource (Fin n)) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π : StationaryLaw S) (hCP : CompletelyPositive (weightedMap S π)) :
    CompletelyPositive (weightedMap (lazySource S α hα0 hα1) (lazyLaw S α hα0 hα1 π)) :=
  completelyPositive_twoWaySource (identitySource (Fin n)) S α hα0 hα1
    (identityLaw π.prob π.positive π.normalized) π rfl
    (identitySource_completelyPositive (identityLaw π.prob π.positive π.normalized)) hCP

/-- Exact 1-step off-diagonal survival of `lazySource`: `(1 - α) + α * survival S 1 x y`. -/
theorem survival_one_lazySource_of_ne (S : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {x y : Ω} (hxy : x ≠ y) :
    SourcePair.survival (lazySource S α hα0 hα1) 1 x y =
      (1 - α) + α * SourcePair.survival S 1 x y := by
  dsimp [lazySource]
  rw [survival_one_twoWaySource, survival_identitySource 1 x y, if_neg hxy, mul_one]

/-- If `S` has 1-step off-diagonal survival `≤ 1 - γ`, then `lazySource S α hα0 hα1`
has 1-step off-diagonal survival `≤ 1 - α * γ`. -/
theorem lazySource_doeblin_one_step_le (S : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {γ : ℝ} (hstep : ∀ x y : Ω, x ≠ y → SourcePair.survival S 1 x y ≤ 1 - γ)
    (x y : Ω) (hxy : x ≠ y) :
    SourcePair.survival (lazySource S α hα0 hα1) 1 x y ≤ 1 - α * γ :=
  twoWaySource_doeblin_one_step_le (identitySource Ω) S α hα0 hα1 hstep x y hxy

/-- Quantitative step complexity for `lazySource S α hα0 hα1`. -/
theorem lazySource_quantitative_step_complexity {n : ℕ}
    (S : CouplingSource (Fin n)) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π : StationaryLaw S) (hCP : CompletelyPositive (weightedMap S π))
    {γ C_dom : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hstep : ∀ x y : Fin n, x ≠ y → SourcePair.survival S 1 x y ≤ 1 - γ)
    {N_ε B_c : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * (α * γ))
    (hC0 : 0 ≤ C_dom) (hCB : C_dom ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x) :
    let S_lazy := lazySource S α hα0 hα1
    let π_lazy := lazyLaw S α hα0 hα1 π
    CompletelyPositive (weightedMap S_lazy π_lazy) ∧
    (∀ x y : Fin n, x ≠ y → SourcePair.survival S_lazy 1 x y ≤ 1 - α * γ) ∧
    (∀ (K : ℕ) (A : Operator n), A.PosSemidef → Matrix.trace A = 1 →
      Matrix.traceNorm
          (((weightedLift S_lazy π_lazy)^[quantitativeMixingSteps N_ε B_c K]) A -
            sourceTarget π) / 2 ≤
        (1 / 2 : ℝ) ^ K ∧
      Matrix.traceNorm
          (((weightedLift S_lazy π_lazy)^[quantitativeMixingSteps N_ε B_c (K + 1)]) A -
            sourceTarget π) / 2 ≤
        (1 / 2 : ℝ) ^ (K + 1)) :=
  twoWaySource_doeblin_quantitative_step_complexity
    (identitySource (Fin n)) S α hα0 hα1
    (identityLaw π.prob π.positive π.normalized) π rfl
    (identitySource_completelyPositive (identityLaw π.prob π.positive π.normalized)) hCP
    hγ0 hγ1 hstep hN hC0 hCB hmass

/-! ## 3. Doeblin Reset / Teleportation Refresh Coupling (`refreshSource` & `refreshLaw`) -/

/-- The `α`-reset / teleportation refresh coupling `(1 - α) S + α coalescingSource` for
**any** coupling `S` and stationary law `π : StationaryLaw S` (without requiring
`S.kernel` to equal the rank-1 kernel of `coalescingSource`). -/
def refreshSource (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    CouplingSource Ω :=
  twoWaySource S (coalescingSource π.prob π.positive π.normalized) α hα0 hα1

/-- Stationary law of `refreshSource S π α hα0 hα1` induced by `π : StationaryLaw S`. -/
def refreshLaw (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    StationaryLaw (refreshSource S π α hα0 hα1) :=
  twoWayLaw S (coalescingSource π.prob π.positive π.normalized) α hα0 hα1
    π (coalescingLaw π.prob π.positive π.normalized) rfl

/-- Complete positivity of `weightedMap` is preserved under `refreshSource` for any
completely positive coupling `S` on `Fin n`. -/
theorem completelyPositive_refreshSource {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hCP : CompletelyPositive (weightedMap S π)) :
    CompletelyPositive (weightedMap (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1)) :=
  completelyPositive_twoWaySource S
    (coalescingSource π.prob π.positive π.normalized) α hα0 hα1
    π (coalescingLaw π.prob π.positive π.normalized) rfl hCP
    (coalescingSource_completelyPositive π.prob π.positive π.normalized
      (coalescingLaw π.prob π.positive π.normalized))

/-- Exact 1-step survival of `refreshSource`: `(1 - α) * SourcePair.survival S 1 x y`. -/
theorem survival_one_refreshSource (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x y : Ω) :
    SourcePair.survival (refreshSource S π α hα0 hα1) 1 x y =
      (1 - α) * SourcePair.survival S 1 x y := by
  dsimp [refreshSource]
  rw [survival_one_twoWaySource,
    survival_coalescingSource_succ π.prob π.positive π.normalized 0 x y,
    mul_zero, add_zero]

/-- Unconditional 1-step Doeblin survival bound `≤ 1 - α` for `refreshSource`. -/
theorem survival_one_refreshSource_le (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x y : Ω) :
    SourcePair.survival (refreshSource S π α hα0 hα1) 1 x y ≤ 1 - α := by
  rw [survival_one_refreshSource]
  exact mul_le_of_le_one_right (sub_nonneg.mpr hα1)
    (SourcePair.survival_bounds S 1 x y).2

/-- Unconditional `t`-step exponential survival bound `(1 - α) ^ t` for `refreshSource`. -/
theorem survival_refreshSource_le_pow (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ) (x y : Ω) :
    SourcePair.survival (refreshSource S π α hα0 hα1) t x y ≤
      if x = y then 0 else (1 - α) ^ t :=
  survival_le_pow_of_step_one_le (refreshSource S π α hα0 hα1) (sub_nonneg.mpr hα1)
    (fun a b _ => survival_one_refreshSource_le S π α hα0 hα1 a b) t x y

/-- When `S` has zero off-diagonal coalescence (`x ≠ y → S.coupling a a x y = 0`),
`refreshSource S π α hα0 hα1` has exact `t`-step survival `if x = y then 0 else (1 - α) ^ t`. -/
theorem survival_refreshSource_eq_pow_of_no_coalescence
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hno : ∀ a x y : Ω, x ≠ y → S.coupling a a x y = 0)
    (t : ℕ) (x y : Ω) :
    SourcePair.survival (refreshSource S π α hα0 hα1) t x y =
      if x = y then 0 else (1 - α) ^ t := by
  apply survival_eq_pow_of_step_one_eq (refreshSource S π α hα0 hα1)
  intro a b hab
  rw [survival_one_refreshSource, survival_eq_ite_of_no_coalescence hno 1 a b,
    if_neg hab, mul_one]

/-- Unconditional quantitative step complexity for `refreshSource S π α hα0 hα1` on `Fin n`:
drives every initial density `A` within half trace distance `(1 / 2)^K` of `sourceTarget π`
in `quantitativeMixingSteps N_ε B_c K` steps whenever `1 ≤ N_ε * α`. -/
theorem refreshSource_quantitative_step_complexity {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hCP : CompletelyPositive (weightedMap S π))
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {N_ε B_c : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * α)
    {C_dom : ℝ} (hC0 : 0 ≤ C_dom) (hCB : C_dom ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x) :
    let S_ref := refreshSource S π α hα0 hα1
    let π_ref := refreshLaw S π α hα0 hα1
    CompletelyPositive (weightedMap S_ref π_ref) ∧
    (∀ x y : Fin n, x ≠ y → SourcePair.survival S_ref 1 x y ≤ 1 - α) ∧
    (∀ (K : ℕ) (A : Operator n), A.PosSemidef → Matrix.trace A = 1 →
      Matrix.traceNorm
          (((weightedLift S_ref π_ref)^[quantitativeMixingSteps N_ε B_c K]) A -
            sourceTarget π) / 2 ≤
        (1 / 2 : ℝ) ^ K ∧
      Matrix.traceNorm
          (((weightedLift S_ref π_ref)^[quantitativeMixingSteps N_ε B_c (K + 1)]) A -
            sourceTarget π) / 2 ≤
        (1 / 2 : ℝ) ^ (K + 1)) := by
  have h1 := twoWaySource_doeblin_quantitative_step_complexity
    S (coalescingSource π.prob π.positive π.normalized) α hα0 hα1
    π (coalescingLaw π.prob π.positive π.normalized) rfl hCP
    (coalescingSource_completelyPositive π.prob π.positive π.normalized
      (coalescingLaw π.prob π.positive π.normalized))
    (γ := 1) (by norm_num) (by norm_num)
    (fun x y _ => by
      rw [survival_coalescingSource_succ π.prob π.positive π.normalized 0 x y, sub_self])
    (by simpa only [mul_one] using hN) hC0 hCB hmass
  simpa only [mul_one, refreshSource, refreshLaw] using h1

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralLazyAndRefreshCouplingBridge

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (twoWaySource
   twoWayLaw
   twoWayLaw_sourceTarget
   twoWayLaw_diagonalTarget
   reshuffled_twoWaySource
   reshuffled_twoWaySource_posSemidef
   completelyPositive_twoWaySource
   weightedLift_twoWaySource
   survival_one_twoWaySource
   twoWaySource_doeblin_one_step_le
   twoWaySource_doeblin_quantitative_step_complexity
   identitySource
   identityLaw
   identityGrandRep
   identitySource_completelyPositive
   identitySource_no_coalescence
   survival_identitySource
   weightedLift_identitySource
   lazySource
   lazyLaw
   weightedLift_lazySource
   completelyPositive_lazySource
   survival_one_lazySource_of_ne
   lazySource_doeblin_one_step_le
   lazySource_quantitative_step_complexity
   refreshSource
   refreshLaw
   completelyPositive_refreshSource
   survival_one_refreshSource
   survival_one_refreshSource_le
   survival_refreshSource_le_pow
   survival_refreshSource_eq_pow_of_no_coalescence
   refreshSource_quantitative_step_complexity)

end QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralLazyAndRefreshCouplingBridge

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (twoWaySource
   twoWayLaw
   twoWayLaw_sourceTarget
   twoWayLaw_diagonalTarget
   reshuffled_twoWaySource
   reshuffled_twoWaySource_posSemidef
   completelyPositive_twoWaySource
   weightedLift_twoWaySource
   survival_one_twoWaySource
   twoWaySource_doeblin_one_step_le
   twoWaySource_doeblin_quantitative_step_complexity
   identitySource
   identityLaw
   identityGrandRep
   identitySource_completelyPositive
   identitySource_no_coalescence
   survival_identitySource
   weightedLift_identitySource
   lazySource
   lazyLaw
   weightedLift_lazySource
   completelyPositive_lazySource
   survival_one_lazySource_of_ne
   lazySource_doeblin_one_step_le
   lazySource_quantitative_step_complexity
   refreshSource
   refreshLaw
   completelyPositive_refreshSource
   survival_one_refreshSource
   survival_one_refreshSource_le
   survival_refreshSource_le_pow
   survival_refreshSource_eq_pow_of_no_coalescence
   refreshSource_quantitative_step_complexity)

end QuantumAlgorithmResearch.CouplingCPCharacterization
