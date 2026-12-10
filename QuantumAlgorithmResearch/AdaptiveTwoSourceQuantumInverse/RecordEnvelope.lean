module

public import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.PurifiedExtrapolation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Uniform probability envelopes for the actual output records
-/

namespace QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

open MeasureTheory Finset
open scoped BigOperators ContDiff

@[expose] public section

variable {Y J : Type} [Fintype Y] [Fintype J] [Nonempty (Y × J)]

omit [Fintype Y] [Nonempty (Y × J)] in
/-- The mass of a record is the squared norm of its unnormalized amplitude slice. -/
theorem record_mass_eq (φ : ℝ → EuclideanSpace ℂ (Y × J)) (y : Y) (t : ℝ) :
    recordFunction (Equiv.refl J) φ y t = ∑ j : J, ‖φ t (y, j)‖ ^ 2 := by
  unfold recordFunction recordCoefficient stateDensity
  apply sum_congr rfl
  intro j _
  change (φ t (y, j) * star (φ t (y, j))).re = _
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- The record masses of a purified circuit are nonnegative and sum to at most its input norm bound. -/
theorem purified_mass_normalized (ψ : EuclideanSpace ℂ (Y × J)) (hψ : ‖ψ‖ ≤ 1)
    (slots : List (QuerySlot (EuclideanSpace ℂ (Y × J)))) (t : ℝ) :
    (∀ y, 0 ≤ recordFunction (Equiv.refl J) (fun θ => purifiedState ψ θ slots) y t) ∧
      (∑ y, recordFunction (Equiv.refl J) (fun θ => purifiedState ψ θ slots) y t) ≤ 1 := by
  simp only [record_mass_eq]
  constructor
  · exact fun _ => sum_nonneg fun _ _ => sq_nonneg _
  · rw [← Fintype.sum_prod_type (fun p : Y × J => ‖purifiedState ψ t slots p‖ ^ 2),
      ← EuclideanSpace.norm_sq_eq]
    have h : ‖purifiedState ψ t slots‖ ≤ 1 := by
      simpa using purifiedState_derivative_bound ψ hψ slots 0 t
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (one_pow 2)

/-- A common left endpoint plus the total variation of each coordinate bounds the mass at
every angle in the interval. -/
theorem record_interval_envelope (f : Y → ℝ → ℝ) (hf : ∀ y, ContDiff ℝ 1 (f y))
    {a b L M : ℝ} (hab : a ≤ b) (hL : ∀ t, ∑ y, |deriv (f y) t| ≤ L)
    (ha : ∀ y, 0 ≤ f y a) (hM : ∑ y, f y a ≤ M) :
    ∃ W : Y → ℝ, (∀ y, 0 ≤ W y) ∧ (∑ y, W y) ≤ M + L * (b - a) ∧
      ∀ y t, a ≤ t → t ≤ b → f y t ≤ W y := by
  have hd (y : Y) : Continuous (deriv (f y)) := (hf y).continuous_deriv (by simp)
  let W (y : Y) := f y a + ∫ t in a..b, |deriv (f y) t|
  have hInt (y : Y) (x z : ℝ) : IntervalIntegrable (fun t => |deriv (f y) t|) volume x z :=
    (hd y).abs.intervalIntegrable _ _
  have hI (y : Y) (x z : ℝ) : IntervalIntegrable (deriv (f y)) volume x z :=
    (hd y).intervalIntegrable _ _
  refine ⟨W, fun y => add_nonneg (ha y) (intervalIntegral.integral_nonneg hab
    (fun _ _ => abs_nonneg _)), ?_, ?_⟩
  · unfold W
    rw [sum_add_distrib, ← intervalIntegral.integral_finsetSum (fun y _ => hInt y a b)]
    apply add_le_add hM
    have ht := intervalIntegral.integral_mono_on (μ := volume) hab
      ((continuous_finsetSum _ (fun y _ => (hd y).abs)).intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b) (fun t _ => hL t)
    simpa [mul_comm] using ht
  · intro y t hat htb
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := f y) (a := a) (b := t)
      (fun s _ => ((hf y).differentiable (by simp) s).hasDerivAt) (hI y a t)
    have hb := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := deriv (f y)) hat
    simp only [Real.norm_eq_abs, hFTC] at hb
    have hPart : (∫ s in a..t, |deriv (f y) s|) ≤ ∫ s in a..b, |deriv (f y) s| := by
      have hRest := intervalIntegral.integral_nonneg (μ := volume) htb
        (f := fun s => |deriv (f y) s|) (fun _ _ => abs_nonneg _)
      have hSum := intervalIntegral.integral_add_adjacent_intervals (hInt y a t) (hInt y t b)
      linarith
    unfold W
    linarith only [hb.trans hPart, le_abs_self (f y t - f y a)]

/-- The whole admissible smooth interval has a record envelope of total mass at most
one plus its length times twice the number of actual slots. -/
theorem purified_record_envelope (ψ : EuclideanSpace ℂ (Y × J)) (hψ : ‖ψ‖ ≤ 1)
    (slots : List (QuerySlot (EuclideanSpace ℂ (Y × J)))) {h : ℝ} (hh : 0 ≤ h) :
    let m := recordFunction (Equiv.refl J) (fun θ => purifiedState ψ θ slots)
    ∃ W : Y → ℝ, (∀ y, 0 ≤ W y) ∧ (∑ y, W y) ≤ 1 + 4 * (slots.length : ℝ) * h ∧
      ∀ y t, -h ≤ t → t ≤ h → m y t ≤ W y := by
  let m := recordFunction (Equiv.refl J) (fun θ => purifiedState ψ θ slots)
  have hd (y : Y) : ContDiff ℝ 1 (m y) :=
    (recordFunction_smooth _ (purifiedState_smooth ψ slots) y).of_le (by simp)
  obtain ⟨W, hW, hTotal, hPoint⟩ := record_interval_envelope m hd
    (a := -h) (b := h) (L := 2 * (slots.length : ℝ)) (M := 1) (by linarith)
    (fun t => by simpa using purifiedRecord_derivative_bound (Equiv.refl J) ψ hψ slots 1 t)
    (purified_mass_normalized ψ hψ slots (-h)).1 (purified_mass_normalized ψ hψ slots (-h)).2
  refine ⟨W, hW, hTotal.trans_eq ?_, hPoint⟩
  ring

/-- Fine and rough accuracy on actual conditional records forces a hard query bound. The
output-mass and uniform-envelope inequalities follow from the executed slots. -/
theorem purified_hard_budget_from_accuracy [DecidableEq Y] (σ : Equiv.Perm J)
    (R endpoint h α β : ℝ) (hR : 1 ≤ R) (he₁ : 1 ≤ endpoint) (he₂ : endpoint ≤ R)
    (hh : 0 < h) (hα : 0 ≤ α) (hβ : 0 ≤ β) (n : ℕ) (hn : 0 < n)
    (hGap : let D := (24 * Real.exp 1 * (R + 1)) ^ n
      D * α * 2 + (D + 1) * ((12 * (n + 1) + 1 : ℝ) / n.factorial) < β / 12)
    (ψ : EuclideanSpace ℂ (Y × J)) (slots : List (QuerySlot (EuclideanSpace ℂ (Y × J))))
    (hψ : ‖ψ‖ ≤ 1) :
    let m := recordFunction (Equiv.refl J) (fun t => purifiedState ψ t slots)
    let f := recordFunction σ (fun t => purifiedState ψ t slots)
    (∃ rough : Finset Y, (2 / 3 ≤ ∑ y ∈ rough, m y (h * endpoint)) ∧
      ∀ y ∈ rough, β * m y (h * endpoint) ≤ f y (h * endpoint)) →
    (∀ t, -h ≤ t → t ≤ h →
      ∃ smooth : Finset Y, (2 / 3 ≤ ∑ y ∈ smooth, m y t) ∧
        ∀ y ∈ smooth, |f y t| ≤ α * m y t) →
    1 / (48 * h * (R + 1)) < (slots.length : ℝ) := by
  dsimp only
  intro hRough hFine
  by_contra! hCount
  let m := recordFunction (Equiv.refl J) (fun t => purifiedState ψ t slots)
  let f := recordFunction σ (fun t => purifiedState ψ t slots)
  have hD : 0 < 48 * h * (R + 1) := by positivity
  have hc := (le_div_iff₀ hD).mp hCount
  have hQr : (slots.length : ℝ) * (48 * h) ≤ (slots.length : ℝ) * (48 * h * (R + 1)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [mul_nonneg hh.le (show 0 ≤ R by linarith)]
  have hSmallBudget : 4 * (slots.length : ℝ) * h ≤ 1 := by
    linarith only [hQr.trans hc]
  obtain ⟨W, hW, hTotal, hPoint⟩ := purified_record_envelope ψ hψ slots hh.le
  have hm := purified_mass_normalized ψ hψ slots (h * endpoint)
  obtain ⟨rough, hSuccess, hSignal⟩ := hRough
  have hFineGrid (i : Fin (12 * (n + 1))) :
      ∃ good : Finset Y, (2 / 3 ≤ ∑ y ∈ good, m y (h * interpolationGrid n i)) ∧
        ∀ y ∈ good, |f y (h * interpolationGrid n i)| ≤ α * W y := by
    have ha : -h ≤ h * interpolationGrid n i := by
      simpa using mul_le_mul_of_nonneg_left (grid_range n i).1 hh.le
    have hb : h * interpolationGrid n i ≤ h := by
      simpa using mul_le_mul_of_nonneg_left (grid_range n i).2 hh.le
    obtain ⟨good, hg, hError⟩ := hFine _ ha hb
    exact ⟨good, hg, fun y hy => (hError y hy).trans
      (mul_le_mul_of_nonneg_left (hPoint y _ ha hb) hα)⟩
  choose smooth hFineSuccess hError using hFineGrid
  exact (not_lt_of_ge hCount) (purified_hard_budget σ ψ hψ slots n hn h R endpoint α β 2
    hh hR he₁ he₂ hα hβ smooth rough W hW (hTotal.trans (by linarith)) hError hSignal hm.1 hm.2
    hFineSuccess hSuccess hGap)

end
end QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse
