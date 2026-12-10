module

public import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.QueryDerivatives
public import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.RecordSelection
public import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.ExtrapolationScale
import Mathlib.Tactic.GCongr
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# A finite extrapolation bound for actual purified records
-/

namespace QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

open Finset
open scoped BigOperators

public section

/-- Express the Taylor polynomial centered at the left endpoint in normalized grid coordinates. -/
noncomputable def gridTaylor (f : ℝ → ℝ) (h : ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ range (n + 1), Polynomial.C ((k.factorial : ℝ)⁻¹ * iteratedDeriv k f (-h)) *
    (Polynomial.C h * (Polynomial.X + 1)) ^ k

/-- Every monomial in the normalized Taylor polynomial has degree at most its Taylor order. -/
private theorem gridTaylor_degree (f : ℝ → ℝ) (h : ℝ) (n : ℕ) :
    (gridTaylor f h n).degree < (n + 1 : ℕ) := by
  unfold gridTaylor
  apply lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
  apply (Finset.sup_lt_iff (by simp)).2
  intro k hk
  have hlin : (Polynomial.C h * (Polynomial.X + 1)).degree ≤ (1 : WithBot ℕ) := by
    calc
      _ ≤ (Polynomial.C h).degree + (Polynomial.X + 1).degree := Polynomial.degree_mul_le _ _
      _ ≤ _ := by
        have hh : (Polynomial.X + 1 : Polynomial ℝ).degree ≤ (1 : WithBot ℕ) := by
          refine (Polynomial.degree_add_le _ _).trans ?_
          simp
        simpa only [zero_add] using add_le_add (Polynomial.degree_C_le (a := h)) hh
  have hpow := Polynomial.degree_pow_le_of_le k hlin
  have hm := (Polynomial.degree_mul_le (Polynomial.C ((k.factorial : ℝ)⁻¹ *
    iteratedDeriv k f (-h))) _).trans (add_le_add Polynomial.degree_C_le hpow)
  simp only [zero_add, mul_one] at hm
  exact hm.trans_lt (WithBot.coe_lt_coe.mpr (show k < n + 1 from mem_range.mp hk))

/-- Evaluating the normalized polynomial recovers the Taylor sum in physical angles. -/
private theorem gridTaylor_eval (f : ℝ → ℝ) (h z : ℝ) (n : ℕ) :
    (gridTaylor f h n).eval z = ∑ k ∈ range (n + 1),
      ((k.factorial : ℝ)⁻¹ * (h * z - (-h)) ^ k) * iteratedDeriv k f (-h) := by
  simp only [gridTaylor, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  apply sum_congr rfl
  intro k hk
  rw [show h * (z + 1) = h * z - (-h) by ring]
  ring

/-- The aggregate Taylor error at a normalized angle follows from the actual Q-slot
program, including the leftmost grid point. -/
theorem purified_grid_taylor_bound {Y J : Type} [Fintype Y] [Fintype J] [Nonempty (Y × J)]
    (σ : Equiv.Perm J) (ψ : EuclideanSpace ℂ (Y × J)) (hψ : ‖ψ‖ ≤ 1)
    (slots : List (QuerySlot (EuclideanSpace ℂ (Y × J)))) (h z R : ℝ) (n : ℕ)
    (hh : 0 < h) (hz₁ : -1 ≤ z) (hz₂ : z ≤ R) :
    let f := recordFunction σ (fun t => purifiedState ψ t slots)
    (∑ y, |f y (h * z) - (gridTaylor (f y) h n).eval z|) ≤
      (2 * (slots.length : ℝ) * (h * (R + 1))) ^ (n + 1) / n.factorial := by
  let f := recordFunction σ (fun t => purifiedState ψ t slots)
  change (∑ y, |f y (h * z) - (gridTaylor (f y) h n).eval z|) ≤ _
  rcases eq_or_lt_of_le hz₁ with hEq | hlt
  · subst z
    have hf (y : Y) : (gridTaylor (f y) h n).eval (-1) = f y (-h) := by
      rw [gridTaylor_eval]
      simp only [mul_neg, mul_one, sub_self]
      rw [sum_eq_single 0]
      · simp
      · intro k _ hk
        simp [zero_pow hk]
      · simp
    simp only [hf, mul_neg, mul_one, sub_self, abs_zero, sum_const_zero]
    have hR : 0 ≤ R + 1 := by linarith
    positivity
  · have hAngle : -h < h * z := by
      simpa using mul_lt_mul_of_pos_left hlt hh
    simp_rw [gridTaylor_eval]
    refine (purifiedRecord_taylor_error σ ψ hψ slots n hAngle).trans ?_
    rw [← mul_pow]
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀
      (mul_nonneg (by positivity) (sub_nonneg.mpr hAngle.le)) ?_ _) (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hz₂ hh.le]

/-- Every grid point lies in the normalized fine interval. -/
theorem grid_range (n : ℕ) (i : Fin (12 * (n + 1))) :
    -1 ≤ interpolationGrid n i ∧ interpolationGrid n i ≤ 1 := by
  let m := 12 * (n + 1) - 1
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have hi : (i.val : ℝ) ≤ m := by
    exact_mod_cast (show i.val ≤ m by dsimp [m]; have := i.isLt; omega)
  unfold interpolationGrid
  change -1 ≤ -1 + 2 / (m : ℝ) * i.val ∧ -1 + 2 / (m : ℝ) * i.val ≤ 1
  constructor
  · have h : 0 ≤ 2 / (m : ℝ) * i.val := by positivity
    linarith
  · have h := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2 / (m : ℝ) by positivity)
    rw [div_mul_cancel₀ _ (ne_of_gt hm)] at h
    linarith

/-- A Q-slot circuit satisfying the finite-grid smooth guarantees and the rough endpoint
guarantee must obey the extrapolation inequality with an explicit factorial remainder. -/
theorem purified_endpoint_budget {Y J : Type} [Fintype Y] [Fintype J] [DecidableEq Y]
    [Nonempty (Y × J)] (σ : Equiv.Perm J)
    (ψ : EuclideanSpace ℂ (Y × J)) (hψ : ‖ψ‖ ≤ 1)
    (slots : List (QuerySlot (EuclideanSpace ℂ (Y × J)))) (n : ℕ) (hn : 0 < n)
    (h R endpoint α β W : ℝ) (hh : 0 < h) (hR : 1 ≤ R)
    (he₁ : 1 ≤ endpoint) (he₂ : endpoint ≤ R) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (smooth : Fin (12 * (n + 1)) → Finset Y) (rough : Finset Y) (window : Y → ℝ)
    (hWindow : ∀ y, 0 ≤ window y) (hW : ∑ y, window y ≤ W)
    (hFine : ∀ i, ∀ y ∈ smooth i,
      |recordFunction σ (fun t => purifiedState ψ t slots) y
        (h * interpolationGrid n i)| ≤ α * window y)
    (hRough : ∀ y ∈ rough,
      β * recordFunction (Equiv.refl J) (fun t => purifiedState ψ t slots) y (h * endpoint) ≤
        recordFunction σ (fun t => purifiedState ψ t slots) y (h * endpoint))
    (hMass : ∀ y,
      0 ≤ recordFunction (Equiv.refl J) (fun t => purifiedState ψ t slots) y (h * endpoint))
    (hTotal : (∑ y, recordFunction (Equiv.refl J)
      (fun t => purifiedState ψ t slots) y (h * endpoint)) ≤ 1)
    (hOverlap : ∀ i, 5 / 8 ≤ ∑ y ∈ smooth i, recordFunction (Equiv.refl J)
      (fun t => purifiedState ψ t slots) y (h * endpoint))
    (hSuccess : 2 / 3 ≤ ∑ y ∈ rough, recordFunction (Equiv.refl J)
      (fun t => purifiedState ψ t slots) y (h * endpoint)) :
    let D := (24 * Real.exp 1 * (R + 1)) ^ n
    let E := (12 * (n + 1) + 1 : ℝ) *
      ((2 * (slots.length : ℝ) * (h * (R + 1))) ^ (n + 1) / n.factorial)
    β / 12 ≤ D * α * W + (D + 1) * E := by
  classical
  let f := recordFunction σ (fun t => purifiedState ψ t slots)
  let mass (y : Y) := recordFunction (Equiv.refl J)
    (fun t => purifiedState ψ t slots) y (h * endpoint)
  let grid : Finset (Fin (12 * (n + 1))) := univ
  let usable (y : Y) := grid.filter (fun i => y ∈ smooth i)
  let good := rough.filter fun y => n + 1 ≤ (usable y).card
  have hGood : 1 / 12 ≤ ∑ y ∈ good, mass y :=
    enough_records_for_interpolation grid n (by simp [grid]) smooth rough mass hMass
      (fun i _ => (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ =>
        hMass y)).trans hTotal) (fun i _ => hOverlap i) hSuccess
  let nodes (y : Y) : Fin (n + 1) ↪o Fin (12 * (n + 1)) :=
    if hy : n + 1 ≤ (usable y).card then (usable y).orderEmbOfCardLe hy
    else Fin.castLEOrderEmb (by omega)
  have hNodes (y : Y) (hy : y ∈ good) (j : Fin (n + 1)) : y ∈ smooth (nodes y j) := by
    have hc := (mem_filter.mp hy).2
    have hj : (usable y).orderEmbOfCardLe hc j ∈ usable y := Finset.orderEmbOfCardLe_mem _ _ _
    simpa only [nodes, dite_eq_left hc] using (mem_filter.mp hj).2
  let P (y : Y) := gridTaylor (f y) h n
  let diff (y : Y) (z : ℝ) := |f y (h * z) - (P y).eval z|
  let remainder (y : Y) := diff y endpoint + ∑ i ∈ grid, diff y (interpolationGrid n i)
  let T := (2 * (slots.length : ℝ) * (h * (R + 1))) ^ (n + 1) / n.factorial
  have hPoint (z : ℝ) (hz₁ : -1 ≤ z) (hz₂ : z ≤ R) : ∑ y, diff y z ≤ T :=
    purified_grid_taylor_bound σ ψ hψ slots h z R n hh hz₁ hz₂
  have hE : ∑ y ∈ good, remainder y ≤ (12 * (n + 1) + 1 : ℝ) * T := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => by positivity)).trans ?_
    unfold remainder
    rw [sum_add_distrib, sum_comm (s := univ) (t := grid)]
    calc
      _ ≤ T + ∑ _i ∈ grid, T := add_le_add (hPoint endpoint (by linarith) he₂)
        (sum_le_sum fun i _ => hPoint _ (grid_range n i).1 ((grid_range n i).2.trans hR))
      _ = _ := by simp [grid, nsmul_eq_mul]; ring
  have heAbs : |endpoint| ≤ R := by rwa [abs_of_nonneg (by linarith : 0 ≤ endpoint)]
  change β / 12 ≤ _ + _ * ((12 * (n + 1) + 1 : ℝ) * T)
  apply endpoint_extrapolation_necessary good n hn nodes R endpoint α β W _ (by linarith)
    heAbs hα hβ mass window remainder (fun y z => f y (h * z)) P hGood
  · exact fun y _ => hWindow y
  · intro y hy
    positivity
  · exact fun y _ => gridTaylor_degree (f y) h n
  · exact fun y hy j => hFine _ y (hNodes y hy j)
  · intro y hy j
    exact (single_le_sum (f := fun i => diff y (interpolationGrid n i))
      (fun i hi => abs_nonneg _) (mem_univ (nodes y j))).trans
      (le_add_of_nonneg_left (by positivity : 0 ≤ diff y endpoint))
  · intro y hy
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)
  · exact fun y hy => hRough y (mem_filter.mp hy).1
  · exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hWindow y)).trans hW
  · exact hE

/-- Once the fine accuracy and the factorial tail are below the rough endpoint signal,
the finite extrapolation inequality forces a query count exceeding the reciprocal angle scale. -/
theorem hard_budget_of_extrapolation (Q n : ℕ) {h R α β W : ℝ}
    (hh : 0 < h) (hR : 0 ≤ R)
    (hNecessary : let D := (24 * Real.exp 1 * (R + 1)) ^ n
      β / 12 ≤ D * α * W + (D + 1) * ((12 * (n + 1) + 1 : ℝ) *
        ((2 * (Q : ℝ) * (h * (R + 1))) ^ (n + 1) / n.factorial)))
    (hAccurate : let D := (24 * Real.exp 1 * (R + 1)) ^ n
      D * α * W + (D + 1) * ((12 * (n + 1) + 1 : ℝ) / n.factorial) < β / 12) :
    1 / (2 * h * (R + 1)) < (Q : ℝ) := by
  by_contra! hQ
  have hp : 0 < 2 * h * (R + 1) := by positivity
  have hSmall : 2 * (Q : ℝ) * (h * (R + 1)) ≤ 1 := by
    have hc := (le_div_iff₀ hp).mp hQ
    linarith
  have hPow : (2 * (Q : ℝ) * (h * (R + 1))) ^ (n + 1) ≤ 1 :=
    pow_le_one₀ (by positivity) hSmall
  apply (not_lt_of_ge hNecessary) (lt_of_le_of_lt ?_ hAccurate)
  gcongr
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hPow
    (show 0 ≤ (12 * (n + 1) + 1 : ℝ) by positivity)

/-- If the extrapolation error at unit scaled budget is below the rough signal, a purified
finite protocol that succeeds at the fine nodes and the rough endpoint requires
more than 1/(48 h (R+1)) query slots. -/
theorem purified_hard_budget {Y J : Type} [Fintype Y] [Fintype J] [DecidableEq Y]
    [Nonempty (Y × J)] (σ : Equiv.Perm J)
    (ψ : EuclideanSpace ℂ (Y × J)) (hψ : ‖ψ‖ ≤ 1)
    (slots : List (QuerySlot (EuclideanSpace ℂ (Y × J)))) (n : ℕ) (hn : 0 < n)
    (h R endpoint α β W : ℝ) (hh : 0 < h) (hR : 1 ≤ R)
    (he₁ : 1 ≤ endpoint) (he₂ : endpoint ≤ R) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (smooth : Fin (12 * (n + 1)) → Finset Y) (rough : Finset Y) (window : Y → ℝ)
    (hWindow : ∀ y, 0 ≤ window y) (hW : ∑ y, window y ≤ W)
    (hFine : ∀ i, ∀ y ∈ smooth i,
      |recordFunction σ (fun t => purifiedState ψ t slots) y (h * interpolationGrid n i)| ≤
        α * window y)
    (hRough : ∀ y ∈ rough,
      β * recordFunction (Equiv.refl J) (fun t => purifiedState ψ t slots) y (h * endpoint) ≤
        recordFunction σ (fun t => purifiedState ψ t slots) y (h * endpoint))
    (hMass : ∀ y,
      0 ≤ recordFunction (Equiv.refl J) (fun t => purifiedState ψ t slots) y (h * endpoint))
    (hTotal : (∑ y, recordFunction (Equiv.refl J)
      (fun t => purifiedState ψ t slots) y (h * endpoint)) ≤ 1)
    (hFineSuccess : ∀ i, 2 / 3 ≤ ∑ y ∈ smooth i, recordFunction (Equiv.refl J)
      (fun t => purifiedState ψ t slots) y (h * interpolationGrid n i))
    (hSuccess : 2 / 3 ≤ ∑ y ∈ rough, recordFunction (Equiv.refl J)
      (fun t => purifiedState ψ t slots) y (h * endpoint))
    (hAccurate : let D := (24 * Real.exp 1 * (R + 1)) ^ n
      D * α * W + (D + 1) * ((12 * (n + 1) + 1 : ℝ) / n.factorial) < β / 12) :
    1 / (48 * h * (R + 1)) < (slots.length : ℝ) := by
  by_contra! hQ
  have hSmall := (le_div_iff₀ (by positivity : 0 < 48 * h * (R + 1))).mp hQ
  let m := recordFunction (Equiv.refl J) (fun t => purifiedState ψ t slots)
  have hOverlap (i : Fin (12 * (n + 1))) : 5 / 8 ≤ ∑ y ∈ smooth i, m y (h * endpoint) := by
    let a := h * interpolationGrid n i
    let x := h * endpoint
    have hax : a ≤ x :=
      mul_le_mul_of_nonneg_left ((grid_range n i).2.trans he₁) hh.le
    have hLip := purifiedRecord_lipschitz (Equiv.refl J) ψ hψ slots hax
    change (∑ y, |m y x - m y a|) ≤ 2 * (slots.length : ℝ) * (x - a) at hLip
    have hRadius : x - a ≤ h * (R + 1) := by
      have h := mul_le_mul_of_nonneg_left (grid_range n i).1 hh.le
      dsimp [x, a]
      nlinarith only [h, mul_le_mul_of_nonneg_left he₂ hh.le]
    have hBound : (∑ y, |m y x - m y a|) ≤ 1 / 24 := by
      apply hLip.trans
      have hStep := mul_le_mul_of_nonneg_left hRadius
        (show 0 ≤ 2 * (slots.length : ℝ) by positivity)
      linarith only [hStep, hSmall]
    have hDistance : |(∑ y ∈ smooth i, m y x) - ∑ y ∈ smooth i, m y a| ≤ 1 / 24 := by
      rw [← sum_sub_distrib]
      exact (abs_sum_le_sum_abs _ _).trans
        ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)).trans hBound)
    linarith only [(abs_le.mp hDistance).1, hFineSuccess i]
  have hNecessary := purified_endpoint_budget σ ψ hψ slots n hn h R endpoint α β W
    hh hR he₁ he₂ hα hβ smooth rough window hWindow hW hFine hRough hMass hTotal hOverlap hSuccess
  have hLower := hard_budget_of_extrapolation slots.length n hh
    (show 0 ≤ R by linarith) hNecessary hAccurate
  have hLarge := (div_lt_iff₀ (by positivity : 0 < 2 * h * (R + 1))).mp hLower
  linarith only [hSmall, hLarge]

/-- For small cube-root noise, the two finite accuracy scales force inverse-noise hard query
growth in the purified rotation model, provided that the record envelopes have uniformly
bounded total mass. -/
theorem purified_hard_budget_small_noise {Y J : Type} [Fintype Y] [Fintype J] [DecidableEq Y]
    [Nonempty (Y × J)] (σ : Equiv.Perm J) (R endpoint B C W : ℝ)
    (hR : 1 ≤ R) (he₁ : 1 ≤ endpoint) (he₂ : endpoint ≤ R)
    (hB : 0 < B) (hC : 0 ≤ C) (hW : 0 ≤ W) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∀ (ψ : EuclideanSpace ℂ (Y × J)) (slots : List (QuerySlot (EuclideanSpace ℂ (Y × J)))),
      ‖ψ‖ ≤ 1 →
      let h := ρ ^ 3 / B
      let m := recordFunction (Equiv.refl J) (fun t => purifiedState ψ t slots)
      let f := recordFunction σ (fun t => purifiedState ψ t slots)
      (∀ y, 0 ≤ m y (h * endpoint)) →
      (∑ y, m y (h * endpoint)) ≤ 1 →
      (∃ rough : Finset Y, (2 / 3 ≤ ∑ y ∈ rough, m y (h * endpoint)) ∧
        ∀ y ∈ rough, ρ * m y (h * endpoint) ≤ f y (h * endpoint)) →
      (∀ n : ℕ, 0 < n →
        ∃ (smooth : Fin (12 * (n + 1)) → Finset Y) (window : Y → ℝ),
          (∀ y, 0 ≤ window y) ∧ (∑ y, window y) ≤ W ∧
            (∀ i, 2 / 3 ≤ ∑ y ∈ smooth i, m y (h * interpolationGrid n i)) ∧
            (∀ i, ∀ y ∈ smooth i, |f y (h * interpolationGrid n i)| ≤ C * ρ ^ 2 * window y)) →
      B / (48 * (R + 1) * ρ ^ 3) < (slots.length : ℝ) := by
  have hD : 1 < 24 * Real.exp 1 * (R + 1) := by
    have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    nlinarith
  obtain ⟨ρ₀, hρ₀, hDegree⟩ := exists_extrapolation_degree _ C W hD hC hW
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hρSmall ψ slots hψ
  dsimp only
  intro hMass hTotal hRough hFine
  obtain ⟨n, hn, hAccurate⟩ := hDegree ρ hρ hρSmall
  obtain ⟨rough, hSuccess, hSignal⟩ := hRough
  obtain ⟨smooth, window, hWindow, hWeight, hFineSuccess, hFineSignal⟩ := hFine n hn
  have h := purified_hard_budget σ ψ hψ slots n hn (ρ ^ 3 / B) R endpoint (C * ρ ^ 2) ρ W
    (by positivity) hR he₁ he₂ (by positivity) hρ.le smooth rough window
    hWindow hWeight hFineSignal hSignal hMass hTotal hFineSuccess hSuccess hAccurate
  convert h using 1
  have hRpos : 0 < R + 1 := by linarith
  field_simp

end
end QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse
