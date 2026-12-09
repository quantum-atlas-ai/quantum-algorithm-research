import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A restricted zero-initialized Newton family for symmetric QSP

This module installs the endpoint-only part of the `symmetric-qsp-newton`
research line.  It formalizes the exact real rotation product, its sparse
Jacobian candidate, the scalar Newton contraction, and a uniform residual bound
for targets whose even Chebyshev support is `{0, 2(n+1)}`.

The declarations here support, but do not solve, the original question: the
general Chebyshev-coefficient Fréchet map, its canonical phase/sign convention,
and finite-precision bit complexity are not yet covered.

-/

namespace QuantumAlgorithmResearch.SymmetricQSPNewton

open Real
open scoped Topology

/-- The real three-dimensional state space used by the pinned QSPPACK product. -/
abbrev V3 : Type := ℝ × ℝ × ℝ

/-- Rotation in the first-second coordinate plane. -/
noncomputable def rot (a : ℝ) (v : V3) : V3 :=
  (Real.cos a * v.1 - Real.sin a * v.2.1,
   Real.sin a * v.1 + Real.cos a * v.2.1, v.2.2)

/-- Signal rotation in the first-third coordinate plane. -/
noncomputable def sig (t : ℝ) (v : V3) : V3 :=
  (Real.cos t * v.1 - Real.sin t * v.2.2, v.2.1,
   Real.sin t * v.1 + Real.cos t * v.2.2)

/-- Iterated signal rotations add their angles. -/
lemma sig_add (s t : ℝ) (v : V3) : sig s (sig t v) = sig (s + t) v := by
  rcases v with ⟨x, y, z⟩
  ext <;> simp [sig, sin_add, cos_add] <;> ring

/-- Iterating the signal rotation multiplies its angle. -/
lemma sig_iterate (t : ℝ) (m : ℕ) (v : V3) :
    (sig t)^[m] v = sig ((m : ℝ) * t) v := by
  induction m with
  | zero => simp [sig]
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih, sig_add]
      congr 1
      push_cast
      ring

/-- Endpoint response of the real rotation product with interior phases zero. -/
noncomputable def endpointResponse (a c t : ℝ) (m : ℕ) : ℝ :=
  (rot c ((sig t)^[m] (rot a (1, 0, 0)))).2.1

/-- Closed form for the endpoint response. -/
lemma endpoint_formula (a c t : ℝ) (m : ℕ) :
    endpointResponse a c t m =
      Real.sin a * Real.cos c +
        Real.cos a * Real.sin c * Real.cos ((m : ℝ) * t) := by
  simp [endpointResponse, sig_iterate, rot, sig]
  ring

/-- The sparse Jacobian candidate `A·I - B·Rev` on coordinate functions. -/
noncomputable def applyJ {ι : Type*} (rev : ι → ι) (A B : ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i => A * x i - B * x (rev i)

/-- Explicit inverse of the sparse Jacobian candidate. -/
noncomputable def inverseJ {ι : Type*} (rev : ι → ι) (A B : ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i => (A * x i + B * x (rev i)) / (A ^ 2 - B ^ 2)

/-- The explicit inverse is a left inverse when reversal is involutive. -/
lemma inverse_left {ι : Type*} (rev : ι → ι) (hr : Function.Involutive rev)
    (A B : ℝ) (h : A ^ 2 - B ^ 2 ≠ 0) (x : ι → ℝ) :
    inverseJ rev A B (applyJ rev A B x) = x := by
  funext i
  simp only [inverseJ, applyJ]
  rw [hr i]
  field_simp
  ring

/-- The explicit inverse is a right inverse when reversal is involutive. -/
lemma inverse_right {ι : Type*} (rev : ι → ι) (hr : Function.Involutive rev)
    (A B : ℝ) (h : A ^ 2 - B ^ 2 ≠ 0) (x : ι → ℝ) :
    applyJ rev A B (inverseJ rev A B x) = x := by
  funext i
  simp only [inverseJ, applyJ]
  rw [hr i]
  field_simp
  ring

/-- The sparse Jacobian candidate is bijective when its determinant is nonzero. -/
lemma invertible {ι : Type*} (rev : ι → ι) (hr : Function.Involutive rev)
    (A B : ℝ) (h : A ^ 2 - B ^ 2 ≠ 0) : Function.Bijective (applyJ rev A B) :=
  ⟨Function.LeftInverse.injective (inverse_left rev hr A B h),
    Function.RightInverse.surjective (inverse_right rev hr A B h)⟩

/-- One undamped scalar Newton step for the sine equation. -/
noncomputable def step (t x : ℝ) : ℝ := x + (t - Real.sin x) / Real.cos x

/-- Iterates of the scalar Newton map, starting at zero. -/
noncomputable def iterate (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => step t (iterate t k)

/-- Two-sided secant bounds for sine on a nonnegative interval. -/
lemma sine_secant (x r : ℝ) (hx : 0 ≤ x) (hxr : x ≤ r) (hr : r < Real.pi / 2) :
    Real.cos r * (r - x) ≤ Real.sin r - Real.sin x ∧
      Real.sin r - Real.sin x ≤ Real.cos x * (r - x) := by
  rcases hxr.eq_or_lt with h | h
  · subst r
    simp
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope sin cos h
    continuous_sin.continuousOn (fun z _ => hasDerivAt_sin z)
  have he' : Real.cos z * (r - x) = Real.sin r - Real.sin x :=
    (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he
  have hz0 : 0 ≤ z := hx.trans hz.1.le
  have h1 := cos_le_cos_of_nonneg_of_le_pi hz0 (by linarith : r ≤ Real.pi) hz.2.le
  have h2 := cos_le_cos_of_nonneg_of_le_pi hx (by linarith [hz.2] : z ≤ Real.pi) hz.1.le
  constructor <;> nlinarith

/-- The scalar Newton step is monotone and contracts toward the root. -/
lemma step_invariant (x r : ℝ) (hx : 0 ≤ x) (hxr : x ≤ r) (hr : r < Real.pi / 2) :
    x ≤ step (Real.sin r) x ∧ step (Real.sin r) x ≤ r ∧
      r - step (Real.sin r) x ≤ (1 - Real.cos r) * (r - x) := by
  have hpi := pi_pos
  have hc : 0 < Real.cos x := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcr : 0 < Real.cos r := cos_pos_of_mem_Ioo ⟨by linarith, hr⟩
  have hs := sine_secant x r hx hxr hr
  have he : 0 ≤ r - x := sub_nonneg.mpr hxr
  have hn : 0 ≤ Real.sin r - Real.sin x := (mul_nonneg hcr.le he).trans hs.1
  have hup : (Real.sin r - Real.sin x) / Real.cos x ≤ r - x :=
    (div_le_iff₀ hc).2 (by simpa [mul_comm] using hs.2)
  have hlo : Real.cos r * (r - x) ≤ (Real.sin r - Real.sin x) / Real.cos x := by
    apply (le_div_iff₀ hc).2
    calc
      _ ≤ Real.cos r * (r - x) :=
        mul_le_of_le_one_right (mul_nonneg hcr.le he) (cos_le_one x)
      _ ≤ _ := hs.1
  dsimp [step]
  exact ⟨le_add_of_nonneg_right (div_nonneg hn hc.le), by linarith, by nlinarith⟩

/-- The scalar iterates stay between zero and a nonnegative root. -/
lemma iterate_invariant (r : ℝ) (hr0 : 0 ≤ r) (hr : r < Real.pi / 2) (k : ℕ) :
    0 ≤ iterate (Real.sin r) k ∧ iterate (Real.sin r) k ≤ r := by
  induction k with
  | zero => exact ⟨le_rfl, hr0⟩
  | succ k ih =>
      have h := step_invariant _ r ih.1 ih.2 hr
      exact ⟨ih.1.trans h.1, h.2.1⟩

/-- Geometric error decay of the nonnegative scalar Newton iteration. -/
lemma iterate_error (r : ℝ) (hr0 : 0 ≤ r) (hr : r < Real.pi / 2) (k : ℕ) :
    r - iterate (Real.sin r) k ≤ (1 - Real.cos r) ^ k * r := by
  have hp : 0 ≤ 1 - Real.cos r := sub_nonneg.mpr (cos_le_one r)
  induction k with
  | zero => simp [iterate]
  | succ k ih =>
      have hi := iterate_invariant r hr0 hr k
      have hs := (step_invariant _ r hi.1 hi.2 hr).2.2
      calc
        _ ≤ (1 - Real.cos r) * (r - iterate (Real.sin r) k) := hs
        _ ≤ (1 - Real.cos r) * ((1 - Real.cos r) ^ k * r) :=
          mul_le_mul_of_nonneg_left ih hp
        _ = _ := by ring

/-- Geometric error decay for a nonnegative scalar target. -/
lemma positive_target_bounds (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) (k : ℕ) :
    |iterate t k - Real.arcsin t| ≤ (1 - Real.cos (Real.arcsin t)) ^ k * |Real.arcsin t| ∧
      Real.cos (Real.arcsin t) ≤ Real.cos (iterate t k) := by
  have hr0 : 0 ≤ Real.arcsin t := arcsin_nonneg.mpr ht
  have hr : Real.arcsin t < Real.pi / 2 := arcsin_lt_pi_div_two.mpr ht1
  have hs : Real.sin (Real.arcsin t) = t := sin_arcsin (by linarith) ht1.le
  have hi := iterate_invariant (Real.arcsin t) hr0 hr k
  have he := iterate_error (Real.arcsin t) hr0 hr k
  have hc : Real.cos (Real.arcsin t) ≤
      Real.cos (iterate (Real.sin (Real.arcsin t)) k) :=
    cos_le_cos_of_nonneg_of_le_pi hi.1 (by linarith [pi_pos]) hi.2
  rw [hs] at hi he hc
  rw [abs_of_nonpos (sub_nonpos.mpr hi.2), abs_of_nonneg hr0]
  exact ⟨by linarith, hc⟩

/-- Oddness of the scalar Newton iteration. -/
lemma iterate_neg (t : ℝ) (k : ℕ) : iterate (-t) k = -iterate t k := by
  induction k with
  | zero => simp [iterate]
  | succ k ih =>
      simp only [iterate, step, ih, sin_neg, cos_neg]
      ring

/-- Geometric error decay for either sign of a scalar target in `(-1,1)`. -/
lemma signed_target_bounds (t : ℝ) (ht : |t| < 1) (k : ℕ) :
    |iterate t k - Real.arcsin t| ≤ (1 - Real.cos (Real.arcsin t)) ^ k * |Real.arcsin t| ∧
      Real.cos (Real.arcsin t) ≤ Real.cos (iterate t k) := by
  rcases le_total 0 t with hp | hn
  · exact positive_target_bounds t hp ((abs_lt.mp ht).2) k
  · have h := positive_target_bounds (-t) (neg_nonneg.mpr hn)
        (by linarith [(abs_lt.mp ht).1]) k
    simpa only [iterate_neg, arcsin_neg, cos_neg, neg_sub_neg, abs_sub_comm, abs_neg] using h

/-- The squared spectral gap determined by a positive Chebyshev margin. -/
noncomputable def gap (eta : ℝ) : ℝ := Real.sqrt (2 * eta - eta ^ 2)

/-- The margin gap is positive. -/
lemma gap_pos (eta : ℝ) (he : 0 < eta) (he1 : eta ≤ 1) : 0 < gap eta := by
  apply sqrt_pos.mpr
  nlinarith [mul_pos he (show 0 < 2 - eta by linarith)]

/-- The gap is a uniform lower bound at the scalar root. -/
lemma cos_root_gap (t eta : ℝ) (he1 : eta ≤ 1)
    (ht : |t| ≤ 1 - eta) : gap eta ≤ Real.cos (Real.arcsin t) := by
  rw [cos_arcsin]
  apply sqrt_le_sqrt
  have hsq : t ^ 2 ≤ (1 - eta) ^ 2 := by
    have ha := abs_nonneg t
    nlinarith [sq_abs t]
  nlinarith

/-- Uniform cosine lower bound along either signed scalar Newton trajectory. -/
lemma uniform_cos_lower (t eta : ℝ) (he : 0 < eta) (he1 : eta ≤ 1)
    (ht : |t| ≤ 1 - eta) (k : ℕ) : gap eta ≤ Real.cos (iterate t k) :=
  (cos_root_gap t eta he1 ht).trans
    (signed_target_bounds t (by linarith) k).2

/-- Uniform scalar phase error for a positive margin. -/
lemma uniform_error (t eta : ℝ) (he : 0 < eta) (he1 : eta ≤ 1)
    (ht : |t| ≤ 1 - eta) (k : ℕ) :
    |iterate t k - Real.arcsin t| ≤ (1 - gap eta) ^ k * (Real.pi / 2) := by
  have hc := cos_root_gap t eta he1 ht
  have hr : |Real.arcsin t| ≤ Real.pi / 2 := abs_le.mpr (arcsin_mem_Icc t)
  have hb : 0 ≤ 1 - Real.cos (Real.arcsin t) := sub_nonneg.mpr (cos_le_one _)
  have hgap : 0 ≤ 1 - gap eta := by linarith
  calc
    _ ≤ (1 - Real.cos (Real.arcsin t)) ^ k * |Real.arcsin t| :=
      (signed_target_bounds t (by linarith) k).1
    _ ≤ (1 - gap eta) ^ k * (Real.pi / 2) := by gcongr

/-- Uniform scalar residual for a positive margin. -/
lemma uniform_residual (t eta : ℝ) (he : 0 < eta) (he1 : eta ≤ 1)
    (ht : |t| ≤ 1 - eta) (k : ℕ) :
    |Real.sin (iterate t k) - t| ≤ (1 - gap eta) ^ k * (Real.pi / 2) := by
  have h := abs_sin_sub_sin_le (iterate t k) (Real.arcsin t)
  rw [sin_arcsin (by linarith [(abs_le.mp ht).1]) (by linarith [(abs_le.mp ht).2])] at h
  exact h.trans (uniform_error t eta he he1 ht k)

/-- Endpoint phases obtained from two signed scalar Newton modes. -/
noncomputable def leftPhase (alpha beta : ℝ) (k : ℕ) : ℝ :=
  (iterate (alpha + beta) k + iterate (alpha - beta) k) / 2

/-- Right endpoint phases obtained from two signed scalar Newton modes. -/
noncomputable def rightPhase (alpha beta : ℝ) (k : ℕ) : ℝ :=
  (iterate (alpha + beta) k - iterate (alpha - beta) k) / 2

/-- The sum of endpoint phases is the plus-mode iterate. -/
lemma phase_sum (alpha beta : ℝ) (k : ℕ) :
    leftPhase alpha beta k + rightPhase alpha beta k = iterate (alpha + beta) k := by
  unfold leftPhase rightPhase
  ring

/-- The difference of endpoint phases is the minus-mode iterate. -/
lemma phase_sub (alpha beta : ℝ) (k : ℕ) :
    leftPhase alpha beta k - rightPhase alpha beta k = iterate (alpha - beta) k := by
  unfold leftPhase rightPhase
  ring

/-- Determinant identity for the sparse endpoint Jacobian. -/
lemma denominator (a c : ℝ) :
    (Real.cos a * Real.cos c) ^ 2 - (Real.sin a * Real.sin c) ^ 2 =
      Real.cos (a + c) * Real.cos (a - c) := by
  simp [cos_add, cos_sub]
  ring

/-- Both signed scalar targets inherit the positive margin. -/
lemma targets_bounded (alpha beta eta : ℝ) (h : |alpha| + |beta| ≤ 1 - eta) :
    |alpha + beta| ≤ 1 - eta ∧ |alpha - beta| ≤ 1 - eta :=
  ⟨(abs_add_le _ _).trans h, (abs_sub _ _).trans h⟩

/-- The sparse endpoint Jacobian stays nonsingular along the Newton modes. -/
lemma jacobian_nonsingular (alpha beta eta : ℝ) (he : 0 < eta) (he1 : eta ≤ 1)
    (h : |alpha| + |beta| ≤ 1 - eta) (k : ℕ) :
    (Real.cos (leftPhase alpha beta k) * Real.cos (rightPhase alpha beta k)) ^ 2 -
      (Real.sin (leftPhase alpha beta k) * Real.sin (rightPhase alpha beta k)) ^ 2 ≠ 0 := by
  rw [denominator, phase_sum, phase_sub]
  have ht := targets_bounded alpha beta eta h
  exact ne_of_gt (mul_pos
    ((gap_pos eta he he1).trans_le (uniform_cos_lower _ eta he he1 ht.1 k))
    ((gap_pos eta he he1).trans_le (uniform_cos_lower _ eta he he1 ht.2 k)))

/-- Sparse full-coordinate bijectivity along the endpoint Newton modes. -/
lemma all_coordinates_invertible (m : ℕ) (alpha beta eta : ℝ)
    (he : 0 < eta) (he1 : eta ≤ 1) (h : |alpha| + |beta| ≤ 1 - eta) (k : ℕ) :
    Function.Bijective (applyJ (Fin.rev : Fin (m + 2) → Fin (m + 2))
      (Real.cos (leftPhase alpha beta k) * Real.cos (rightPhase alpha beta k))
      (Real.sin (leftPhase alpha beta k) * Real.sin (rightPhase alpha beta k))) :=
  invertible _ Fin.rev_involutive _ _
    (jacobian_nonsingular alpha beta eta he he1 h k)

/-- Convex combination bound used to pass from modes to the uniform norm. -/
lemma convex_error (ep em z E : ℝ) (hp : |ep| ≤ E) (hm : |em| ≤ E) (hz : |z| ≤ 1) :
    |((1 + z) / 2) * ep + ((1 - z) / 2) * em| ≤ E := by
  have hz1 := abs_le.mp hz
  have h1 : 0 ≤ (1 + z) / 2 := by linarith
  have h2 : 0 ≤ (1 - z) / 2 := by linarith
  calc
    _ ≤ |((1 + z) / 2) * ep| + |((1 - z) / 2) * em| := abs_add_le _ _
    _ = ((1 + z) / 2) * |ep| + ((1 - z) / 2) * |em| := by
      rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
    _ ≤ ((1 + z) / 2) * E + ((1 - z) / 2) * E := add_le_add
      (mul_le_mul_of_nonneg_left hp h1) (mul_le_mul_of_nonneg_left hm h2)
    _ = E := by ring

/-- **Restricted uniform convergence theorem for the endpoint-only family. -/
theorem endpoint_family_uniform_residual (m : ℕ) (alpha beta eta theta : ℝ)
    (he : 0 < eta) (he1 : eta ≤ 1) (h : |alpha| + |beta| ≤ 1 - eta) (k : ℕ) :
    |endpointResponse (leftPhase alpha beta k) (rightPhase alpha beta k)
        (2 * theta) (m + 1) -
      (alpha + beta * Real.cos (((m + 1 : ℕ) : ℝ) * (2 * theta)))| ≤
        (1 - gap eta) ^ k * (Real.pi / 2) := by
  have ht := targets_bounded alpha beta eta h
  have hp := uniform_residual (alpha + beta) eta he he1 ht.1 k
  have hm := uniform_residual (alpha - beta) eta he he1 ht.2 k
  have hz := abs_cos_le_one (((m + 1 : ℕ) : ℝ) * (2 * theta))
  have hd := convex_error _ _ _ _ hp hm hz
  rw [endpoint_formula]
  rw [← phase_sum alpha beta k, ← phase_sub alpha beta k] at hd
  convert hd using 1
  congr 1
  simp only [sin_add, sin_sub]
  ring

end QuantumAlgorithmResearch.SymmetricQSPNewton
