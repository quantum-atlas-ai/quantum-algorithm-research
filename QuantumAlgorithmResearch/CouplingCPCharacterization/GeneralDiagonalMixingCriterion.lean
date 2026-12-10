import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralCoalescenceMixing
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSourceMixing
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# Diagonal mixing equivalence, two-sided Frobenius/deficit sandwich, and uniform coalescence decay

This module establishes the quantitative and qualitative criteria governing convergence
of the iterated stationary diagonal `((weightedLift S π)^[t]) (diagonalTarget π)` to
the coherent stationary qsample `sourceTarget π`:
1. **Real Frobenius squared identity & two-sided sandwich**:
   - The real part of `tr((L^t(Diag(π)) - |√π⟩⟨√π|)† (L^t(Diag(π)) - |√π⟩⟨√π|))`
     equals `∑ x, ∑ y, π(x) π(y) survival(t, x, y)^2`.
   - It is non-negative, upper-bounds every individual squared pair-survival term
     `π(x) π(y) survival(t, x, y)^2`, and is upper-bounded by the target overlap
     deficit `1 - Re tr(|√π⟩⟨√π| L^t(Diag(π)))`.
2. **Exact finite-step diagonal mixing equivalences (`iff`)**:
   - At any step `t : ℕ`, `((weightedLift S π)^[t]) (diagonalTarget π) = sourceTarget π`,
     `Re tr(sourceTarget π * ((weightedLift S π)^[t]) (diagonalTarget π)) = 1`,
     `Re tr((L^t(Diag(π)) - sourceTarget π)† (L^t(Diag(π)) - sourceTarget π)) = 0`,
     and `∀ x y, SourcePair.survival S t x y = 0` are all mutually equivalent.
3. **Uniform coalescence / Doeblin exponential decay**:
   - Exact one-step identity: `SourcePair.survival S 1 x y = 1 - ∑ a, S.coupling a a x y`.
   - If off-diagonal one-step coalescence is bounded below by `γ` (`γ ≤ ∑ a, S.coupling a a x y`),
     then `SourcePair.survival S 1 x y ≤ 1 - γ` for `x ≠ y`.
   - Any one-step off-diagonal survival ceiling `u ≥ 0` (`x ≠ y → survival S 1 x y ≤ u`)
     implies `SourcePair.survival S t x y ≤ if x = y then 0 else u ^ t` for all `t : ℕ`,
     yielding geometric decay `(1 - ∑ x, π(x)^2) u^t` for the target deficit,
     `(1 - ∑ x, π(x)^2) u^{2t}` for the squared Frobenius distance, and
     `√(c u^t)` (as well as the sharpened `√(c (1 - ∑ x, π(x)^2) u^t)`) for arbitrary
     initial quantum density operators under CP.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ## 1. Real Frobenius squared identity & two-sided sandwich -/

/-- The real part of the squared Frobenius distance between
`((weightedLift S π)^[t]) (diagonalTarget π)` and `sourceTarget π` equals the
stationary expected squared pair survival. -/
theorem frobenius_sq_re_eq_expected_survival_sq
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) :
    (Matrix.trace
      ((((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π).conjTranspose *
        (((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π))).re =
      ∑ x : Ω, ∑ y : Ω,
        π.prob x * π.prob y * (SourcePair.survival S t x y) ^ 2 := by
  rw [weightedLift_iter_diagonalTarget_frobenius_sq]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Complex.ofReal_re]

/-- Two-sided sandwich for the squared Frobenius distance: it is non-negative and
bounded above by the target overlap deficit `1 - Re tr(sourceTarget π * L^t(diagonalTarget π))`. -/
theorem frobenius_sq_re_le_target_deficit_re
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) :
    0 ≤ (Matrix.trace
      ((((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π).conjTranspose *
        (((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π))).re ∧
    (Matrix.trace
      ((((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π).conjTranspose *
        (((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π))).re ≤
      1 - (Matrix.trace
        (sourceTarget π * ((weightedLift S π)^[t]) (diagonalTarget π))).re := by
  rw [frobenius_sq_re_eq_expected_survival_sq, target_deficit_re_eq_expected_survival]
  constructor
  · apply Finset.sum_nonneg
    intro x _
    apply Finset.sum_nonneg
    intro y _
    exact mul_nonneg
      (mul_nonneg (le_of_lt (π.positive x)) (le_of_lt (π.positive y)))
      (sq_nonneg _)
  · apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro y _
    have hb := SourcePair.survival_bounds S t x y
    have hsq : (SourcePair.survival S t x y) ^ 2 ≤ SourcePair.survival S t x y := by
      nlinarith [hb.1, hb.2]
    exact mul_le_mul_of_nonneg_left hsq
      (mul_nonneg (le_of_lt (π.positive x)) (le_of_lt (π.positive y)))

/-- Each stationary-weighted squared pair survival term is bounded above by the
squared Frobenius distance. -/
theorem pair_survival_sq_le_frobenius_sq_re
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (x y : Ω) :
    π.prob x * π.prob y * (SourcePair.survival S t x y) ^ 2 ≤
      (Matrix.trace
        ((((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π).conjTranspose *
          (((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π))).re := by
  rw [frobenius_sq_re_eq_expected_survival_sq]
  have hterm (a b : Ω) : 0 ≤ π.prob a * π.prob b * (SourcePair.survival S t a b) ^ 2 :=
    mul_nonneg (mul_nonneg (le_of_lt (π.positive a)) (le_of_lt (π.positive b)))
      (sq_nonneg _)
  calc
    π.prob x * π.prob y * (SourcePair.survival S t x y) ^ 2 ≤
        ∑ b : Ω, π.prob x * π.prob b * (SourcePair.survival S t x b) ^ 2 :=
      Finset.single_le_sum (fun b _ => hterm x b) (Finset.mem_univ y)
    _ ≤ ∑ a : Ω, ∑ b : Ω, π.prob a * π.prob b * (SourcePair.survival S t a b) ^ 2 :=
      Finset.single_le_sum
        (fun a _ => Finset.sum_nonneg (fun b _ => hterm a b))
        (Finset.mem_univ x)

/-! ## 2. Exact finite-step diagonal mixing equivalences (`iff`) -/

/-- Exact finite-step diagonal mixing criterion: `((weightedLift S π)^[t]) (diagonalTarget π)`
equals `sourceTarget π` if and only if pair survival vanishes for all pairs `(x, y)` at step `t`. -/
theorem diagonalTarget_iter_eq_sourceTarget_iff_survival_eq_zero
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) :
    ((weightedLift S π)^[t]) (diagonalTarget π) = sourceTarget π ↔
      ∀ x y : Ω, SourcePair.survival S t x y = 0 := by
  constructor
  · intro h x y
    have hxy : (((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π) x y = 0 := by
      rw [h, sub_self, Matrix.zero_apply]
    rw [weightedLift_iter_diagonalTarget_sub_sourceTarget_apply, neg_eq_zero,
      mul_eq_zero, mul_eq_zero] at hxy
    rcases hxy with (hx | hy) | hs
    · exact False.elim (sourceAmplitude_ne_zero π x hx)
    · exact False.elim (sourceAmplitude_ne_zero π y hy)
    · exact Complex.ofReal_eq_zero.mp hs
  · intro h
    apply sub_eq_zero.mp
    ext x y
    rw [weightedLift_iter_diagonalTarget_sub_sourceTarget_apply, h x y,
      Complex.ofReal_zero, mul_zero, neg_zero, Matrix.zero_apply]

/-- Target overlap equals `1` at step `t` if and only if pair survival vanishes for all pairs. -/
theorem target_overlap_re_eq_one_iff_survival_eq_zero
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) :
    (Matrix.trace (sourceTarget π * ((weightedLift S π)^[t]) (diagonalTarget π))).re = 1 ↔
      ∀ x y : Ω, SourcePair.survival S t x y = 0 := by
  constructor
  · intro h x y
    have hle := pair_survival_le_target_deficit_re π t x y
    rw [h, sub_self] at hle
    have hnonneg : 0 ≤ π.prob x * π.prob y * SourcePair.survival S t x y :=
      mul_nonneg (mul_nonneg (le_of_lt (π.positive x)) (le_of_lt (π.positive y)))
        (SourcePair.survival_bounds S t x y).1
    have heq : π.prob x * π.prob y * SourcePair.survival S t x y = 0 :=
      le_antisymm hle hnonneg
    have hprob : π.prob x * π.prob y ≠ 0 :=
      ne_of_gt (mul_pos (π.positive x) (π.positive y))
    exact (mul_eq_zero.mp heq).resolve_left hprob
  · intro h
    have hdef := target_deficit_re_eq_expected_survival π t
    simp only [h, mul_zero, Finset.sum_const_zero] at hdef
    linarith

/-- Squared Frobenius distance vanishes at step `t` if and only if pair survival vanishes
for all pairs. -/
theorem frobenius_sq_re_eq_zero_iff_survival_eq_zero
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) :
    (Matrix.trace
      ((((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π).conjTranspose *
        (((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π))).re = 0 ↔
      ∀ x y : Ω, SourcePair.survival S t x y = 0 := by
  constructor
  · intro h x y
    have hle := pair_survival_sq_le_frobenius_sq_re S π t x y
    rw [h] at hle
    have hnonneg : 0 ≤ π.prob x * π.prob y * (SourcePair.survival S t x y) ^ 2 :=
      mul_nonneg (mul_nonneg (le_of_lt (π.positive x)) (le_of_lt (π.positive y)))
        (sq_nonneg _)
    have heq : π.prob x * π.prob y * (SourcePair.survival S t x y) ^ 2 = 0 :=
      le_antisymm hle hnonneg
    have hprob : π.prob x * π.prob y ≠ 0 :=
      ne_of_gt (mul_pos (π.positive x) (π.positive y))
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp heq).resolve_left hprob)
  · intro h
    rw [frobenius_sq_re_eq_expected_survival_sq]
    simp [h]

/-! ## 3. Uniform coalescence / Doeblin exponential decay -/

/-- Exact one-step survival identity: `survival S 1 x y` equals one minus the one-step
diagonal coalescence mass `∑ a, S.coupling a a x y`. -/
theorem survival_one_eq_one_sub_coalescence_mass
    (S : CouplingSource Ω) (x y : Ω) :
    SourcePair.survival S 1 x y = 1 - ∑ a : Ω, S.coupling a a x y := by
  rw [SourcePair.survival]
  have hterm (a b : Ω) :
      S.coupling a b x y * SourcePair.survival S 0 a b =
        S.coupling a b x y - if a = b then S.coupling a a x y else 0 := by
    dsimp [SourcePair.survival]
    split_ifs with hab
    · subst hab; ring
    · ring
  simp only [hterm, Finset.sum_sub_distrib, source_coupling_sum,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- If off-diagonal one-step coalescence is bounded below by `γ`, then one-step
off-diagonal survival is bounded above by `1 - γ`. -/
theorem survival_one_le_one_sub_of_coalescence_lower_bound
    (S : CouplingSource Ω) {γ : ℝ}
    (hcoal : ∀ x y : Ω, x ≠ y → γ ≤ ∑ a : Ω, S.coupling a a x y)
    (x y : Ω) (hxy : x ≠ y) :
    SourcePair.survival S 1 x y ≤ 1 - γ := by
  rw [survival_one_eq_one_sub_coalescence_mass]
  linarith [hcoal x y hxy]

/-- Submultiplicative exponential decay of `SourcePair.survival`: a uniform one-step
off-diagonal survival bound `u ≥ 0` implies `survival S t x y ≤ u^t` for all `t : ℕ`
and `x ≠ y` (and `0` on the diagonal). -/
theorem survival_le_pow_of_step_one_le
    (S : CouplingSource Ω) {u : ℝ} (hu : 0 ≤ u)
    (hstep1 : ∀ x y : Ω, x ≠ y → SourcePair.survival S 1 x y ≤ u)
    (t : ℕ) (x y : Ω) :
    SourcePair.survival S t x y ≤ if x = y then 0 else u ^ t := by
  induction t generalizing x y with
  | zero =>
    simp [SourcePair.survival]
  | succ t ih =>
    by_cases hxy : x = y
    · subst hxy
      rw [SourcePair.survival_diagonal, if_pos rfl]
    · rw [if_neg hxy, SourcePair.survival]
      have hite (a b : Ω) :
          (if a = b then (0 : ℝ) else u ^ t) =
            SourcePair.survival S 0 a b * u ^ t := by
        dsimp [SourcePair.survival]
        split_ifs <;> ring
      calc
        (∑ a : Ω, ∑ b : Ω, S.coupling a b x y * SourcePair.survival S t a b) ≤
            ∑ a : Ω, ∑ b : Ω, S.coupling a b x y * (if a = b then 0 else u ^ t) := by
          apply Finset.sum_le_sum
          intro a _
          apply Finset.sum_le_sum
          intro b _
          exact mul_le_mul_of_nonneg_left (ih a b) (S.nonneg a b x y)
        _ = SourcePair.survival S 1 x y * u ^ t := by
          simp only [hite, ← mul_assoc, ← Finset.sum_mul]
          rfl
        _ ≤ u * u ^ t :=
          mul_le_mul_of_nonneg_right (hstep1 x y hxy) (pow_nonneg hu t)
        _ = u ^ (t + 1) := (pow_succ' u t).symm

/-- Uniform bound `SourcePair.survival S t x y ≤ u ^ t` across all pairs `(x, y)`
(including the diagonal `x = y`). -/
theorem survival_le_pow_uniform_of_step_one_le
    (S : CouplingSource Ω) {u : ℝ} (hu : 0 ≤ u)
    (hstep1 : ∀ x y : Ω, x ≠ y → SourcePair.survival S 1 x y ≤ u)
    (t : ℕ) (x y : Ω) :
    SourcePair.survival S t x y ≤ u ^ t := by
  refine (survival_le_pow_of_step_one_le S hu hstep1 t x y).trans ?_
  split_ifs
  · exact pow_nonneg hu t
  · exact le_refl _

/-- Exponential decay of both the target overlap deficit (`O(u^t)`) and the squared
Frobenius distance (`O(u^{2t})`) of `((weightedLift S π)^[t]) (diagonalTarget π)`
under a one-step off-diagonal survival bound `u`. -/
theorem diagonalTarget_mixing_rate_of_step_one_le
    (S : CouplingSource Ω) (π : StationaryLaw S) {u : ℝ} (hu : 0 ≤ u)
    (hstep1 : ∀ x y : Ω, x ≠ y → SourcePair.survival S 1 x y ≤ u) (t : ℕ) :
    1 - (Matrix.trace
        (sourceTarget π * ((weightedLift S π)^[t]) (diagonalTarget π))).re ≤
      (1 - ∑ x : Ω, (π.prob x) ^ 2) * u ^ t ∧
    (Matrix.trace
      ((((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π).conjTranspose *
        (((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π))).re ≤
      (1 - ∑ x : Ω, (π.prob x) ^ 2) * u ^ (2 * t) := by
  constructor
  · rw [target_deficit_re_eq_expected_survival]
    calc
      (∑ x : Ω, ∑ y : Ω, π.prob x * π.prob y * SourcePair.survival S t x y) ≤
          ∑ x : Ω, ∑ y : Ω, π.prob x * π.prob y * (if x = y then 0 else u ^ t) := by
        apply Finset.sum_le_sum
        intro x _
        apply Finset.sum_le_sum
        intro y _
        exact mul_le_mul_of_nonneg_left
          (survival_le_pow_of_step_one_le S hu hstep1 t x y)
          (mul_nonneg (le_of_lt (π.positive x)) (le_of_lt (π.positive y)))
      _ = (∑ x : Ω, ∑ y : Ω, π.prob x * π.prob y * (if x = y then (0 : ℝ) else 1)) * u ^ t := by
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        split_ifs <;> ring
      _ = (1 - ∑ x : Ω, (π.prob x) ^ 2) * u ^ t := by
        rw [sum_prob_mul_prob_ite_ne π.prob π.normalized]
  · rw [frobenius_sq_re_eq_expected_survival_sq]
    calc
      (∑ x : Ω, ∑ y : Ω, π.prob x * π.prob y * (SourcePair.survival S t x y) ^ 2) ≤
          ∑ x : Ω, ∑ y : Ω, π.prob x * π.prob y * (if x = y then (0 : ℝ) else u ^ t) ^ 2 := by
        apply Finset.sum_le_sum
        intro x _
        apply Finset.sum_le_sum
        intro y _
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (SourcePair.survival_bounds S t x y).1
            (survival_le_pow_of_step_one_le S hu hstep1 t x y) 2)
          (mul_nonneg (le_of_lt (π.positive x)) (le_of_lt (π.positive y)))
      _ = (∑ x : Ω, ∑ y : Ω, π.prob x * π.prob y * (if x = y then (0 : ℝ) else 1)) *
            u ^ (2 * t) := by
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        split_ifs
        · ring
        · rw [mul_one, ← pow_mul, mul_comm t 2]
      _ = (1 - ∑ x : Ω, (π.prob x) ^ 2) * u ^ (2 * t) := by
        rw [sum_prob_mul_prob_ite_ne π.prob π.normalized]

/-- Trace-distance convergence bound for arbitrary initial density operators `ρ` on `Fin n`
under a one-step off-diagonal survival bound `u`. -/
theorem density_trace_distance_of_step_one_le {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hCP : CompletelyPositive (weightedMap S π))
    {u : ℝ} (hu : 0 ≤ u)
    (hstep1 : ∀ x y : Fin n, x ≠ y → SourcePair.survival S 1 x y ≤ u)
    (t : ℕ) (ρ : Operator n) (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1)
    (c : ℝ) (hc : 0 ≤ c) (hmass : ∀ x : Fin n, 1 ≤ c * π.prob x) :
    Matrix.traceNorm (((weightedLift S π)^[t]) ρ - sourceTarget π) / 2 ≤
      Real.sqrt (c * u ^ t) :=
  SourceMixing.density_trace_distance_uniform π hCP t ρ hρ htr c hc hmass (u ^ t)
    (survival_le_pow_uniform_of_step_one_le S hu hstep1 t)

/-- Sharpened trace-distance convergence bound incorporating the stationary off-diagonal
factor `1 - ∑ x, π(x)^2`. -/
theorem density_trace_distance_sharpened_of_step_one_le {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hCP : CompletelyPositive (weightedMap S π))
    {u : ℝ} (hu : 0 ≤ u)
    (hstep1 : ∀ x y : Fin n, x ≠ y → SourcePair.survival S 1 x y ≤ u)
    (t : ℕ) (ρ : Operator n) (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1)
    (c : ℝ) (hc : 0 ≤ c) (hmass : ∀ x : Fin n, 1 ≤ c * π.prob x) :
    Matrix.traceNorm (((weightedLift S π)^[t]) ρ - sourceTarget π) / 2 ≤
      Real.sqrt (c * ((1 - ∑ x : Fin n, (π.prob x) ^ 2) * u ^ t)) := by
  have h1 := (diagonalTarget_mixing_rate_of_step_one_le S π hu hstep1 t).1
  rw [target_deficit_re_eq_expected_survival] at h1
  exact (SourceMixing.density_trace_distance π hCP t ρ hρ htr c hc hmass).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1 hc))

/-- Any convex combination `convexSource S₀ (coalescingSource π hpos hsum) hker ε hε0 hε1`
has one-step diagonal coalescence mass at least `ε` for every pair `(x, y)`. -/
theorem convexSource_coalescingSource_coalescence_lower_bound
    (S₀ : CouplingSource Ω) (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1)
    (hker : S₀.kernel = (coalescingSource π hpos hsum).kernel)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x y : Ω) :
    ε ≤ ∑ a : Ω,
      (convexSource S₀ (coalescingSource π hpos hsum) hker ε hε0 hε1).coupling a a x y := by
  calc
    ε = ∑ a : Ω, ε * π a := by
      rw [← Finset.mul_sum, hsum, mul_one]
    _ ≤ ∑ a : Ω,
        (convexSource S₀ (coalescingSource π hpos hsum) hker ε hε0 hε1).coupling a a x y := by
      apply Finset.sum_le_sum
      intro a _
      dsimp [convexSource, coalescingSource]
      rw [if_pos rfl]
      linarith [mul_nonneg (sub_nonneg.mpr hε1) (S₀.nonneg a a x y)]

/-- Exponential survival bound `(1 - ε)^t` for any `ε`-coalescing perturbation
`convexSource S₀ (coalescingSource π hpos hsum) hker ε hε0 hε1`. -/
theorem survival_convexSource_coalescingSource_le
    (S₀ : CouplingSource Ω) (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1)
    (hker : S₀.kernel = (coalescingSource π hpos hsum).kernel)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (t : ℕ) (x y : Ω) :
    SourcePair.survival (convexSource S₀ (coalescingSource π hpos hsum) hker ε hε0 hε1) t x y ≤
      if x = y then 0 else (1 - ε) ^ t :=
  survival_le_pow_of_step_one_le
    (convexSource S₀ (coalescingSource π hpos hsum) hker ε hε0 hε1)
    (sub_nonneg.mpr hε1)
    (fun u v huv =>
      survival_one_le_one_sub_of_coalescence_lower_bound
        (convexSource S₀ (coalescingSource π hpos hsum) hker ε hε0 hε1)
        (fun x' y' _ =>
          convexSource_coalescingSource_coalescence_lower_bound S₀ π hpos hsum hker ε hε0 hε1 x' y')
        u v huv)
    t x y

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralDiagonalMixingCriterion

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (frobenius_sq_re_eq_expected_survival_sq
   frobenius_sq_re_le_target_deficit_re
   pair_survival_sq_le_frobenius_sq_re
   diagonalTarget_iter_eq_sourceTarget_iff_survival_eq_zero
   target_overlap_re_eq_one_iff_survival_eq_zero
   frobenius_sq_re_eq_zero_iff_survival_eq_zero
   survival_one_eq_one_sub_coalescence_mass
   survival_one_le_one_sub_of_coalescence_lower_bound
   survival_le_pow_of_step_one_le
   survival_le_pow_uniform_of_step_one_le
   diagonalTarget_mixing_rate_of_step_one_le
   density_trace_distance_of_step_one_le
   density_trace_distance_sharpened_of_step_one_le
   convexSource_coalescingSource_coalescence_lower_bound
   survival_convexSource_coalescingSource_le)

end QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralDiagonalMixingCriterion
