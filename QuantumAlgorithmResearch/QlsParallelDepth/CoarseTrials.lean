module

public import QuantumAlgorithmResearch.QlsParallelDepth.WindowOnWalk
import Mathlib.Tactic.GCongr

/-!

Independent postselection trials turn a known inverse-polynomial good
amplitude into a coarse state with constant overlap.
-/

@[expose] public section

open scoped InnerProductSpace

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.CoarseTrials

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A Hermitian system sends the normalized inverse solution to a
multiple of the original right-hand side. Thus the easily prepared
direction A b has a controlled overlap with the target. -/
theorem seed_overlap (A : E →ₗ[ℂ] E) (hA : A.IsSymmetric) (x b : E) (r : ℝ)
    (hb : ⟪b, b⟫_ℂ = 1) (hx : A x = (r : ℂ) • b) :
    ⟪x, A b⟫_ℂ = (r : ℂ) := by
  rw [← hA, hx, inner_smul_left, hb, mul_one]
  exact Complex.conj_ofReal _

private theorem norm_seed_sub_le (x y : E) (a : ℝ) (ha : 0 ≤ a) (hx : ‖x‖ = 1) :
    a - ‖y - (a : ℂ) • x‖ ≤ ‖y‖ ∧ ‖y‖ ≤ a + ‖y - (a : ℂ) • x‖ := by
  have hnorm : ‖(a : ℂ) • x‖ = a := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha, hx, mul_one]
  constructor
  · have h := norm_sub_le y (y - (a : ℂ) • x)
    rw [sub_sub_cancel, hnorm] at h
    linarith
  · have h := norm_add_le ((a : ℂ) • x) (y - (a : ℂ) • x)
    rw [add_comm, sub_add_cancel, hnorm] at h
    exact h

/-- The actual output vector of one trial gives both its success mass and
its overlap after normalizing. -/
theorem single_trial (x y : E) (a : ℝ) (ha : 0 < a) (hx : ‖x‖ = 1)
    (herr : ‖y - (a : ℂ) • x‖ ≤ a / 16) :
    (a / 2) ^ 2 ≤ ‖y‖ ^ 2 ∧ (3 / 4 : ℝ) ≤ ‖⟪x, y⟫_ℂ‖ ^ 2 / ‖y‖ ^ 2 := by
  obtain ⟨hlo, hup⟩ := norm_seed_sub_le x y a ha.le hx
  have hnormlo : 0 < ‖y‖ := by linarith
  have hinner : ⟪x, (a : ℂ) • x⟫_ℂ = (a : ℂ) := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hx]
    norm_num
  have herr_inner : ‖⟪x, y⟫_ℂ - (a : ℂ)‖ ≤ a / 16 := by
    rw [← hinner, ← inner_sub_right]
    exact (norm_inner_le_norm _ _).trans (by simpa only [hx, one_mul] using herr)
  have hclose := norm_sub_le (⟪x, y⟫_ℂ) (⟪x, y⟫_ℂ - (a : ℂ))
  rw [sub_sub_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at hclose
  have hgood : (15 / 16 : ℝ) * a ≤ ‖⟪x, y⟫_ℂ‖ := by linarith
  have hmass : ‖y‖ ≤ (17 / 16 : ℝ) * a := by linarith
  constructor
  · exact pow_le_pow_left₀ (by positivity) (by linarith : a / 2 ≤ ‖y‖) 2
  · apply (le_div_iff₀ (sq_pos_of_pos hnormlo)).2
    calc
      (3 / 4 : ℝ) * ‖y‖ ^ 2 ≤ (3 / 4 : ℝ) * ((17 / 16 : ℝ) * a) ^ 2 := by gcongr
      _ ≤ ((15 / 16 : ℝ) * a) ^ 2 := by nlinarith [sq_nonneg a]
      _ ≤ ‖⟪x, y⟫_ℂ‖ ^ 2 := by gcongr

/-- The probability that every independent trial fails, evaluated on
the actual list of repeated trials. -/
noncomputable def failure (probabilities : List ℝ) : ℝ :=
  (probabilities.map (1 - ·)).prod

private theorem failure_bound (p : ℝ) (hp1 : p ≤ 1) (n : ℕ) :
    (1 - p) ^ n * (1 + (n : ℝ) * p) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    apply (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.2 hp1) _)).trans ih
    have h : 0 ≤ ((n : ℝ) + 1) * p ^ 2 := by positivity
    nlinarith

/-- A batch with at least three units of expected success has a constant
probability of producing a postselected output. -/
theorem batch_success (p : ℝ) (hp1 : p ≤ 1) (n : ℕ)
    (hn : (3 : ℝ) ≤ n * p) :
    (3 / 4 : ℝ) ≤ 1 - failure (List.replicate n p) := by
  have hf : failure (List.replicate n p) = (1 - p) ^ n := by
    simp [failure, List.map_replicate]
  have hpos : 0 ≤ (1 - p) ^ n := pow_nonneg (sub_nonneg.2 hp1) _
  have h := (mul_le_mul_of_nonneg_left (by linarith : (4 : ℝ) ≤ 1 + n * p) hpos).trans
    (failure_bound p hp1 n)
  rw [hf]
  linarith

/-- The batch size is chosen only from a uniform lower amplitude bound.
If the circuit trial approximates its good component at relative error
one sixteenth, the unconditional coarse output overlap exceeds one half,
even with an arbitrary normalized fallback on the failure branch. -/
theorem uniform_coarse (budget : ℕ) (hb : 0 < budget) :
    let count := 12 * budget * budget
    ∀ (x y : E) (a f : ℝ), ‖x‖ = 1 → ‖y‖ ≤ 1 →
      (budget : ℝ)⁻¹ ≤ a → ‖y - (a : ℂ) • x‖ ≤ a / 16 → 0 ≤ f →
      let p := ‖y‖ ^ 2
      let s := 1 - failure (List.replicate count p)
      1 / 2 ≤ s * (‖⟪x, y⟫_ℂ‖ ^ 2 / p) + (1 - s) * f := by
  dsimp only
  intro x y a f hx hy ha herror hf
  have hB : (0 : ℝ) < (budget : ℝ) := by exact_mod_cast hb
  have hpos : 0 < a := (inv_pos.2 hB).trans_le ha
  obtain ⟨hp, ho⟩ := single_trial x y a hpos hx herror
  let p := ‖y‖ ^ 2
  let n := 12 * budget * budget
  let s := 1 - failure (List.replicate n p)
  have hp1 : p ≤ 1 := pow_le_one₀ (norm_nonneg _) hy
  have hnp : 3 ≤ (n : ℝ) * p := by
    have hB2 : ((budget : ℝ)⁻¹ / 2) ^ 2 ≤ p :=
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ha (by norm_num)) 2).trans hp
    calc
      (3 : ℝ) = (n : ℝ) * ((budget : ℝ)⁻¹ / 2) ^ 2 := by
        dsimp only [n]
        push_cast
        field_simp
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hB2 (Nat.cast_nonneg _)
  have hs : 3 / 4 ≤ s := batch_success p hp1 n hnp
  have hs1 : s ≤ 1 := by
    have h : 0 ≤ failure (List.replicate n p) := by
      simpa [failure, List.map_replicate] using pow_nonneg (sub_nonneg.2 hp1) n
    linarith
  change 1 / 2 ≤ s * _ + (1 - s) * f
  have hmul : (3 / 4 : ℝ) * (3 / 4) ≤ s * (‖⟪x, y⟫_ℂ‖ ^ 2 / p) :=
    mul_le_mul hs ho (by norm_num) (by linarith)
  linarith [mul_nonneg (sub_nonneg.2 hs1) hf]

end QuantumAlgorithmResearch.QlsParallelDepth.CoarseTrials
