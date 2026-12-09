module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyPoleRecognize
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyPoleGeometry
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyWords
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyEndpoint
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! The new pole packet's positive n/d gives an exact complement of the
original input. This proof uses the generic homogeneous source identities,
never the old u²-based scale or the old non-pole complement at u=0. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- The actual integer-word block has squared modulus S times that of H. -/
theorem boundary_cayley_pole_words_norm_sq (b : BoundaryCayleyBlock) (z : ℂ) :
    ‖(boundaryCayleyWordPolynomial b).eval z‖^2 =
      (boundaryCayleyOriginSq b : ℝ)*‖(boundaryCayleyReverse b).eval z‖^2 := by
  have hc : ‖(((b.w-b.u : ℤ) : ℂ)-(b.v : ℂ)*Complex.I)‖^2 =
      (boundaryCayleyOriginSq b : ℝ) := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, boundaryCayleyOriginSq, Complex.mul_re, Complex.mul_im]
    ring
  rw [boundary_cayley_words_eq_reverse, eval_mul, eval_C, norm_mul, mul_pow, hc]

/-- Both factories satisfy the exact source/whole-block coefficient relation.
All casts of toNat fields are justified by the executable positive tests. -/
theorem boundary_cayley_pole_packet_coordinate (p : BoundaryCayleyInput)
    (a : BoundaryCayleyPolePacket) (hs : boundaryCayleyPoleRecognize p = some a) (t : ℝ) :
    (a.denominator : ℝ) *
        (boundaryCayleyQuarticPolynomial (boundaryCayleyDefect p)).eval₂ (Int.castRingHom ℝ) t =
      (a.numerator : ℝ)*(p.denominator : ℝ)^2*16*(boundaryCayleyOriginSq a.block : ℝ)*
        ((a.block.w : ℝ)+(a.block.v : ℝ)*t+(a.block.u : ℝ)*t^2)^2 := by
  obtain ⟨_, h4, h3, hbranch, _, hS, _, _⟩ :=
    boundary_cayley_pole_recognize_certificate p a hs
  rcases hbranch with ⟨hB, hdisc, rfl⟩ | ⟨hB, hL, hC, rfl⟩
  · have hBr : (((boundaryCayleyDefect p).c2.toNat : ℕ) : ℝ) =
        ((boundaryCayleyDefect p).c2 : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hB.le)
    have hSr : (((boundaryCayleyOriginSq (boundaryCayleyPoleQuadraticPacket p).block).toNat : ℕ) : ℝ) =
        (boundaryCayleyOriginSq (boundaryCayleyPoleQuadraticPacket p).block : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hS.le)
    have he : ((boundaryCayleyDefect p).c1 : ℝ)^2 =
        4*((boundaryCayleyDefect p).c2 : ℝ)*((boundaryCayleyDefect p).c0 : ℝ) := by
      exact_mod_cast hdisc
    dsimp only [boundaryCayleyPoleQuadraticPacket] at hSr ⊢
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hBr, hSr,
      boundaryCayleyQuarticPolynomial, eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
      Int.coe_castRingHom, h4, h3, Int.cast_zero, zero_mul, add_zero]
    push_cast
    linear_combination -16*(p.denominator : ℝ)^2*
      (boundaryCayleyOriginSq
        (⟨0, 2*(boundaryCayleyDefect p).c2, (boundaryCayleyDefect p).c1⟩ : BoundaryCayleyBlock) : ℝ)*he
  · have hCr : (((boundaryCayleyDefect p).c0.toNat : ℕ) : ℝ) =
        ((boundaryCayleyDefect p).c0 : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hC.le)
    simp only [boundaryCayleyPoleConstantPacket, boundaryCayleyQuarticPolynomial,
      eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, Int.coe_castRingHom,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hCr, h4, h3, hB, hL,
      Int.cast_zero, Int.cast_one, zero_mul, add_zero,
      boundaryCayleyOriginSq, sub_zero, one_pow]
    ring

private theorem pole_defect_coordinate (p : BoundaryCayleyInput)
    (a : BoundaryCayleyPolePacket) (hs : boundaryCayleyPoleRecognize p = some a) (t : ℝ) :
    (a.denominator : ℝ) *
        (1-‖(boundaryCayleyInputPolynomial p).eval (boundaryCayleyPoint t)‖^2) =
      (a.numerator : ℝ)*‖(boundaryCayleyWordPolynomial a.block).eval (boundaryCayleyPoint t)‖^2 := by
  have hD := (boundary_cayley_pole_recognize_certificate p a hs).1
  have hp := boundary_cayley_original_defect p hD t
  have hm := boundary_cayley_pole_packet_coordinate p a hs t
  have hw : (t^2+1)^2*
        ‖(boundaryCayleyWordPolynomial a.block).eval (boundaryCayleyPoint t)‖^2 =
      16*(boundaryCayleyOriginSq a.block : ℝ)*
        ((a.block.w : ℝ)+(a.block.v : ℝ)*t+(a.block.u : ℝ)*t^2)^2 := by
    rw [boundary_cayley_pole_words_norm_sq]
    calc
      _ = (boundaryCayleyOriginSq a.block : ℝ)*
          ((t^2+1)^2*‖(boundaryCayleyReverse a.block).eval (boundaryCayleyPoint t)‖^2) := by ring
      _ = _ := by rw [boundary_cayley_reverse_coordinate_norm]; ring
  have he : ((p.denominator : ℝ)^2*(t^2+1)^2)*
      ((a.denominator : ℝ)*(1-‖(boundaryCayleyInputPolynomial p).eval (boundaryCayleyPoint t)‖^2)-
        (a.numerator : ℝ)*‖(boundaryCayleyWordPolynomial a.block).eval (boundaryCayleyPoint t)‖^2) = 0 := by
    linear_combination hm - (a.denominator : ℝ)*hp -
      (a.numerator : ℝ)*(p.denominator : ℝ)^2*hw
  have hdR : (0:ℝ) < p.denominator := by exact_mod_cast hD
  have hnz : (p.denominator : ℝ)^2*(t^2+1)^2 ≠ 0 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hnz)

/-- The new packet identifies the original defect on the entire circle,
including the previously omitted point z=1, without a u² denominator. -/
theorem boundary_cayley_pole_original_defect (p : BoundaryCayleyInput)
    (a : BoundaryCayleyPolePacket) (hs : boundaryCayleyPoleRecognize p = some a)
    (z : ℂ) (hz : ‖z‖ = 1) :
    (a.denominator : ℝ)*(1-‖(boundaryCayleyInputPolynomial p).eval z‖^2) =
      (a.numerator : ℝ)*‖(boundaryCayleyWordPolynomial a.block).eval z‖^2 := by
  by_cases hz1 : z = 1
  · subst z
    obtain ⟨hD, h4, _, _, hu, _, _, _⟩ := boundary_cayley_pole_recognize_certificate p a hs
    have hh : (boundaryCayleyReverse a.block).eval 1 = 0 := by
      rw [boundary_cayley_reverse_eval_one, hu]
      simp
    have hw : (boundaryCayleyWordPolynomial a.block).eval 1 = 0 := by
      rw [boundary_cayley_words_eq_reverse, eval_mul, hh, mul_zero]
    have hp := boundary_cayley_original_defect_one p hD
    rw [h4, Int.cast_zero] at hp
    have hdR : (p.denominator : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hD)
    have hp0 : 1-‖(boundaryCayleyInputPolynomial p).eval 1‖^2 = 0 :=
      (mul_eq_zero.mp hp).resolve_left (pow_ne_zero 2 hdR)
    simp [hp0, hw]
  · have h := pole_defect_coordinate p a hs (Complex.I*(1+z)/(1-z)).re
    simpa only [boundary_cayley_point_inverse z hz hz1] using h

/-- The new positive n/d comparison is an exact original-input complement. -/
theorem boundary_cayley_pole_complement_identity (p : BoundaryCayleyInput)
    (a : BoundaryCayleyPolePacket) (hs : boundaryCayleyPoleRecognize p = some a)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(boundaryCayleyInputPolynomial p).eval z‖^2 +
      ‖(boundaryCayleyPoleComplement a).eval z‖^2 = 1 := by
  obtain ⟨_, _, _, _, _, _, hn, hd⟩ := boundary_cayley_pole_recognize_certificate p a hs
  have hnR : (0:ℝ) < a.numerator := by exact_mod_cast hn
  have hdR : (0:ℝ) < a.denominator := by exact_mod_cast hd
  have hq : 0 ≤ (a.numerator : ℝ)/(a.denominator : ℝ) := (div_pos hnR hdR).le
  have hc := boundary_cayley_pole_original_defect p a hs z hz
  have he : (a.numerator : ℝ)/(a.denominator : ℝ)*
        ‖(boundaryCayleyWordPolynomial a.block).eval z‖^2 =
      1-‖(boundaryCayleyInputPolynomial p).eval z‖^2 := by
    rw [div_mul_eq_mul_div]
    exact (div_eq_iff (ne_of_gt hdR)).2 (by linear_combination -hc)
  simp only [boundaryCayleyPoleComplement, eval_mul, eval_C, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hq]
  rw [he]
  ring

/-- Complete local pole G3: the NEW packet comparison has positive real origin,
its full boundary root multiset, and the ORIGINAL exact all-circle identity. -/
theorem boundary_cayley_pole_complement_certificate :
    ∀ (p : BoundaryCayleyInput) (a : BoundaryCayleyPolePacket),
      boundaryCayleyPoleRecognize p = some a →
        (boundaryCayleyPoleComplement a).natDegree ≤ 2 ∧
        ((boundaryCayleyPoleComplement a).eval 0).im = 0 ∧
        0 < ((boundaryCayleyPoleComplement a).eval 0).re ∧
        (boundaryCayleyPoleComplement a).roots = (boundaryCayleyReverse a.block).roots ∧
        (∀ z : ℂ, ‖z‖ = 1 →
          ‖(boundaryCayleyInputPolynomial p).eval z‖^2 +
            ‖(boundaryCayleyPoleComplement a).eval z‖^2 = 1) ∧
        (∀ z : ℂ, (boundaryCayleyPoleComplement a).eval z = 0 → ‖z‖ = 1) := by
  intro p a hs
  obtain ⟨_, _, _, _, hu, hS, hn, hd⟩ := boundary_cayley_pole_recognize_certificate p a hs
  have hnR : (0:ℝ) < a.numerator := by exact_mod_cast hn
  have hdR : (0:ℝ) < a.denominator := by exact_mod_cast hd
  have hbeta : 0 < Real.sqrt ((a.numerator : ℝ)/(a.denominator : ℝ)) :=
    Real.sqrt_pos.mpr (div_pos hnR hdR)
  have hbeta0 : (Real.sqrt ((a.numerator : ℝ)/(a.denominator : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hbeta)
  have him : ((boundaryCayleyPoleComplement a).eval 0).im = 0 := by
    simp [boundaryCayleyPoleComplement, boundary_cayley_words_eval_zero a.block hS]
  have hpos : 0 < ((boundaryCayleyPoleComplement a).eval 0).re := by
    have hSr : (0:ℝ) < boundaryCayleyOriginSq a.block := by exact_mod_cast hS
    simpa [boundaryCayleyPoleComplement, boundary_cayley_words_eval_zero a.block hS,
      Complex.mul_re] using (mul_pos hbeta hSr)
  have hroots : (boundaryCayleyPoleComplement a).roots = (boundaryCayleyReverse a.block).roots := by
    rw [boundaryCayleyPoleComplement, roots_C_mul _ hbeta0]
    exact (boundary_cayley_words_certificate a.block hS).2
  refine ⟨?_, him, hpos, hroots, boundary_cayley_pole_complement_identity p a hs, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (boundary_cayley_words_degree a.block)
  · intro z hz
    have hQne : boundaryCayleyPoleComplement a ≠ 0 := by
      intro hQ
      simp [hQ] at hpos
    have hmem : z ∈ (boundaryCayleyPoleComplement a).roots := (mem_roots hQne).2 hz
    rw [hroots] at hmem
    exact boundary_cayley_pole_allroot_norm a.block hu hS z (isRoot_of_mem_roots hmem)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
