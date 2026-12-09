module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyKnownPoleModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyEndpoint
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Original-source nonnegativity and an exhaustive integer sign classification.
Finite explicit witnesses exclude a cubic leading term and a negative quadratic
leading term. No boundary root, factor or gap certificate is an input. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- Every real Cayley coordinate lies on the unit circle. -/
theorem boundary_cayley_known_pole_point_norm (t : ℝ) : ‖boundaryCayleyPoint t‖ = 1 := by
  have hden : (t:ℂ)+Complex.I ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    simp at hi
  have he : ‖(t:ℂ)-Complex.I‖ = ‖(t:ℂ)+Complex.I‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    simp [Complex.sq_norm, Complex.normSq_apply]
  rw [boundaryCayleyPoint, norm_div, he, div_self (norm_ne_zero_iff.mpr hden)]

/-- Complete local known-pole G1: the source promise, not a supplied factor,
forces zero quartic coefficient and a nonnegative real-coordinate defect. -/
theorem boundary_cayley_known_pole_source_certificate :
    ∀ p : BoundaryCayleyInput, boundaryCayleyKnownPoleAdmissible p →
      (boundaryCayleyDefect p).c4 = 0 ∧
      (∀ t : ℝ, 0 ≤ (boundaryCayleyQuarticPolynomial (boundaryCayleyDefect p)).eval₂
        (Int.castRingHom ℝ) t) := by
  intro p hp
  obtain ⟨hD, hbound, hpole⟩ := hp
  constructor
  · have he := boundary_cayley_original_defect_one p hD
    rw [hpole, one_pow, sub_self, mul_zero] at he
    exact_mod_cast he.symm
  · intro t
    rw [boundary_cayley_original_defect p hD t]
    have hb := hbound (boundaryCayleyPoint t) (boundary_cayley_known_pole_point_norm t)
    have hs : ‖(boundaryCayleyInputPolynomial p).eval (boundaryCayleyPoint t)‖^2 ≤ (1:ℝ) := by
      simpa only [one_pow] using
        (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).2 hb
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sub_nonneg.mpr hs)

private theorem negative_cubic_witness (a k l c : ℝ) (ha : a ≤ -1) :
    ∃ t : ℝ, a*t^3+k*t^2+l*t+c < 0 := by
  let N : ℝ := 1+|k|+|l|+|c|
  have hN : 1 ≤ N := by dsimp [N]; linarith only [abs_nonneg k, abs_nonneg l, abs_nonneg c]
  have hNp : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hNN : N ≤ N^2 := by
    simpa only [pow_two] using le_mul_of_one_le_right hNp.le hN
  have hN2 : 1 ≤ N^2 := hN.trans hNN
  have hlead : a*N^3 ≤ -N^3 := by
    simpa only [neg_one_mul] using mul_le_mul_of_nonneg_right ha (pow_nonneg hNp.le 3)
  have hk : k*N^2 ≤ |k| *N^2 := mul_le_mul_of_nonneg_right (le_abs_self k) (sq_nonneg N)
  have hl : l*N ≤ |l| *N^2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self l) hNp.le).trans
      (mul_le_mul_of_nonneg_left hNN (abs_nonneg l))
  have hc : c ≤ |c| *N^2 :=
    (le_abs_self c).trans (le_mul_of_one_le_right (abs_nonneg c) hN2)
  refine ⟨N, ?_⟩
  calc
    a*N^3+k*N^2+l*N+c ≤ -N^3+|k| *N^2+|l| *N^2+|c| *N^2 :=
      add_le_add (add_le_add (add_le_add hlead hk) hl) hc
    _ = -N^2 := by dsimp [N]; ring
    _ < 0 := neg_lt_zero.mpr (sq_pos_of_pos hNp)

private theorem negative_quadratic_witness (k l c : ℝ) (hk : k ≤ -1) :
    ∃ t : ℝ, k*t^2+l*t+c < 0 := by
  let N : ℝ := 1+|l|+|c|
  have hN : 1 ≤ N := by dsimp [N]; linarith only [abs_nonneg l, abs_nonneg c]
  have hNp : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hlead : k*N^2 ≤ -N^2 := by
    simpa only [neg_one_mul] using mul_le_mul_of_nonneg_right hk (sq_nonneg N)
  have hl : l*N ≤ |l| *N := mul_le_mul_of_nonneg_right (le_abs_self l) hNp.le
  have hc : c ≤ |c| *N := (le_abs_self c).trans (le_mul_of_one_le_right (abs_nonneg c) hN)
  refine ⟨N, ?_⟩
  calc
    k*N^2+l*N+c ≤ -N^2+|l| *N+|c| *N := add_le_add (add_le_add hlead hl) hc
    _ = -N := by dsimp [N]; ring
    _ < 0 := neg_lt_zero.mpr hNp

private theorem nonnegative_linear_zero (l c : ℝ)
    (h : ∀ t : ℝ, 0 ≤ l*t+c) : l = 0 := by
  by_contra hl
  have hv := h (-(c+1)/l)
  have he : l*(-(c+1)/l)+c = -1 := by field_simp [hl]; ring
  rw [he] at hv
  norm_num at hv

private theorem nonnegative_quadratic_discriminant (k l c : ℝ) (hk : 0 < k)
    (h : ∀ t : ℝ, 0 ≤ k*t^2+l*t+c) : 0 ≤ 4*k*c-l^2 := by
  have hv := h (-l/(2*k))
  have he : 4*k*(k*(-l/(2*k))^2+l*(-l/(2*k))+c) = 4*k*c-l^2 := by
    field_simp [ne_of_gt hk]
    ring
  have hm := mul_nonneg (by positivity : 0 ≤ 4*k) hv
  rwa [he] at hm

private theorem quartic_eval_cubic (q : BoundaryCayleyQuartic) (h4 : q.c4 = 0) (t : ℝ) :
    (boundaryCayleyQuarticPolynomial q).eval₂ (Int.castRingHom ℝ) t =
      (q.c3:ℝ)*t^3+(q.c2:ℝ)*t^2+(q.c1:ℝ)*t+(q.c0:ℝ) := by
  simp only [boundaryCayleyQuarticPolynomial, eval₂_add, eval₂_mul, eval₂_C,
    eval₂_pow, eval₂_X, Int.coe_castRingHom, h4, Int.cast_zero, zero_mul, add_zero]
  ring

/-- Complete local known-pole G2. Every nonnegative integer cubic drops to
an exhaustively classified nonnegative quadratic, including all zero cases. -/
theorem boundary_cayley_known_pole_classification_certificate :
    ∀ q : BoundaryCayleyQuartic, q.c4 = 0 →
      (∀ t : ℝ, 0 ≤ (boundaryCayleyQuarticPolynomial q).eval₂ (Int.castRingHom ℝ) t) →
      q.c3 = 0 ∧ 0 ≤ q.c2 ∧ 0 ≤ q.c0 ∧
      (q.c2 = 0 → q.c1 = 0) ∧
      (0 < q.c2 → 0 ≤ 4*q.c2*q.c0-q.c1^2) := by
  intro q h4 hn
  have hcubic : ∀ t : ℝ, 0 ≤ (q.c3:ℝ)*t^3+(q.c2:ℝ)*t^2+(q.c1:ℝ)*t+(q.c0:ℝ) := by
    intro t
    simpa only [quartic_eval_cubic q h4 t] using hn t
  have h3 : q.c3 = 0 := by
    by_contra ha
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · have hi : q.c3 ≤ -1 := by omega
      have hr : (q.c3:ℝ) ≤ -1 := by exact_mod_cast hi
      obtain ⟨t, ht⟩ := negative_cubic_witness (q.c3:ℝ) (q.c2:ℝ) (q.c1:ℝ) (q.c0:ℝ) hr
      exact (not_lt_of_ge (hcubic t)) ht
    · have hi : -q.c3 ≤ -1 := by omega
      have hr : -(q.c3:ℝ) ≤ -1 := by exact_mod_cast hi
      obtain ⟨t, ht⟩ := negative_cubic_witness (-(q.c3:ℝ)) (q.c2:ℝ) (-(q.c1:ℝ)) (q.c0:ℝ) hr
      nlinarith only [ht, hcubic (-t)]
  have hquad : ∀ t : ℝ, 0 ≤ (q.c2:ℝ)*t^2+(q.c1:ℝ)*t+(q.c0:ℝ) := by
    intro t
    simpa only [h3, Int.cast_zero, zero_mul, zero_add] using hcubic t
  have hK : 0 ≤ q.c2 := by
    by_contra! hk
    have hi : q.c2 ≤ -1 := by omega
    have hr : (q.c2:ℝ) ≤ -1 := by exact_mod_cast hi
    obtain ⟨t, ht⟩ := negative_quadratic_witness (q.c2:ℝ) (q.c1:ℝ) (q.c0:ℝ) hr
    exact (not_lt_of_ge (hquad t)) ht
  have hC : 0 ≤ q.c0 := by
    have hc : (0:ℝ) ≤ q.c0 := by simpa using hquad 0
    exact_mod_cast hc
  refine ⟨h3, hK, hC, ?_, ?_⟩
  · intro hk
    have hl : (q.c1:ℝ) = 0 := nonnegative_linear_zero (q.c1:ℝ) (q.c0:ℝ) (by
      intro t
      simpa only [hk, Int.cast_zero, zero_mul, zero_add] using hquad t)
    exact_mod_cast hl
  · intro hk
    have hr : (0:ℝ) < q.c2 := by exact_mod_cast hk
    exact_mod_cast nonnegative_quadratic_discriminant (q.c2:ℝ) (q.c1:ℝ) (q.c0:ℝ) hr hquad

/-- The entire sign classification is derived from the original input promise. -/
theorem boundary_cayley_known_pole_classified_source (p : BoundaryCayleyInput)
    (hp : boundaryCayleyKnownPoleAdmissible p) :
    (boundaryCayleyDefect p).c4 = 0 ∧
    (boundaryCayleyDefect p).c3 = 0 ∧
    0 ≤ (boundaryCayleyDefect p).c2 ∧ 0 ≤ (boundaryCayleyDefect p).c0 ∧
    ((boundaryCayleyDefect p).c2 = 0 → (boundaryCayleyDefect p).c1 = 0) ∧
    (0 < (boundaryCayleyDefect p).c2 →
      0 ≤ 4*(boundaryCayleyDefect p).c2*(boundaryCayleyDefect p).c0-(boundaryCayleyDefect p).c1^2) := by
  obtain ⟨h4, hn⟩ := boundary_cayley_known_pole_source_certificate p hp
  exact ⟨h4, boundary_cayley_known_pole_classification_certificate (boundaryCayleyDefect p) h4 hn⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
