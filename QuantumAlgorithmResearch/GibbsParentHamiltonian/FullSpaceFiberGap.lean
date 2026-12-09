module

public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceRayleighGap
public import Mathlib.Tactic.FinCases
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapProjection
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.SiteFlipDomination

@[expose] public section

/-! # A two-fiber lower bound from the exact orthogonal Rayleigh minimum

For a positive semidefinite matrix, the sum of its quadratic forms on two
orthogonal vectors of the same norm dominates the exact Rayleigh gap times
that norm. A complex two-vector rotation constructs a direction orthogonal
to the reference vector and cancels all mixed quadratic terms. The reference
vector need not be normalized, nonzero, or in the matrix kernel.

The final consumer uses the two actual coordinate fibers of `Fin 2 × κ`.
Their averaged principal compression is bounded below by half the full
orthogonal gap. No invariance of either fiber is assumed.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι]

/-- The two-vector complex rotation cancels all mixed quadratic terms. -/
theorem fullRayleigh_pair_rotation (M : Matrix ι ι ℂ) (u v : ι → ℂ)
    (a b : ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M (b • u - a • v) +
        Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M (star a • u + star b • v) =
      (Complex.normSq a + Complex.normSq b) *
        (Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M u + Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M v) := by
  have ha : star a * a = (Complex.normSq a : ℂ) := by
    simpa only [Complex.star_def, mul_comm] using Complex.mul_conj a
  have hb : star b * b = (Complex.normSq b : ℂ) := by
    simpa only [Complex.star_def, mul_comm] using Complex.mul_conj b
  have he :
      star (b • u - a • v) ⬝ᵥ (M *ᵥ (b • u - a • v)) +
          star (star a • u + star b • v) ⬝ᵥ
            (M *ᵥ (star a • u + star b • v)) =
        ((Complex.normSq a + Complex.normSq b : ℝ) : ℂ) *
          (star u ⬝ᵥ (M *ᵥ u) + star v ⬝ᵥ (M *ᵥ v)) := by
    rw [Complex.ofReal_add, ← ha, ← hb]
    simp only [star_sub, star_add, star_smul, star_star,
      Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
      sub_dotProduct, add_dotProduct, smul_dotProduct,
      dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
    congrArg Complex.re he

/-- Orthogonality and equal norms give the norm of the gap-test direction. -/
theorem fullNormSq_pair_rotation_left (u v : ι → ℂ) (a b : ℂ)
    (huv : star u ⬝ᵥ v = 0) (hnorm : Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq u = Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq v) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq (b • u - a • v) =
      (Complex.normSq a + Complex.normSq b) * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq u := by
  have hvu : star v ⬝ᵥ u = 0 := by
    rw [Qatlib.Concepts.GibbsSource.SourceForms.fullStarDot_conj v u, huv, star_zero]
  have ha : star a * a = (Complex.normSq a : ℂ) := by
    simpa only [Complex.star_def, mul_comm] using Complex.mul_conj a
  have hb : star b * b = (Complex.normSq b : ℂ) := by
    simpa only [Complex.star_def, mul_comm] using Complex.mul_conj b
  have he : star (b • u - a • v) ⬝ᵥ (b • u - a • v) =
      ((Complex.normSq a + Complex.normSq b : ℝ) : ℂ) *
        (Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq u : ℂ) := by
    simp only [star_sub, star_smul, sub_dotProduct, smul_dotProduct,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, huv, hvu,
      Qatlib.Concepts.GibbsSource.SourceForms.fullStarDot_self_eq, mul_zero, sub_zero, zero_sub]
    rw [← hnorm, Complex.ofReal_add, ← ha, ← hb]
    ring
  change (star (b • u - a • v) ⬝ᵥ (b • u - a • v)).re = _
  rw [he]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

/-- Two orthogonal, equal-norm directions control the exact reference-
orthogonal Rayleigh gap. No kernel or positive-gap hypothesis is needed. -/
theorem fullRayleighGap_mul_normSq_le_pair {M : Matrix ι ι ℂ}
    (hM : M.PosSemidef) (g u v : ι → ℂ)
    (huv : star u ⬝ᵥ v = 0) (hnorm : Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq u = Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq v) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap M g * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq u ≤
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M u + Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M v := by
  let a : ℂ := star g ⬝ᵥ u
  let b : ℂ := star g ⬝ᵥ v
  by_cases hs : Complex.normSq a + Complex.normSq b = 0
  · have ha : a = 0 := Complex.normSq_eq_zero.mp (by
      nlinarith [Complex.normSq_nonneg a, Complex.normSq_nonneg b])
    exact (Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap_mul_normSq_le M g u ha).trans
      (le_add_of_nonneg_right (Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_nonneg hM v))
  · have hp : 0 < Complex.normSq a + Complex.normSq b :=
      lt_of_le_of_ne (add_nonneg (Complex.normSq_nonneg a)
        (Complex.normSq_nonneg b)) (Ne.symm hs)
    have ho : star g ⬝ᵥ (b • u - a • v) = 0 := by
      simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      change b * a - a * b = 0
      ring
    have hgap := Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap_mul_normSq_le M g (b • u - a • v) ho
    rw [fullNormSq_pair_rotation_left u v a b huv hnorm] at hgap
    have hscaled : (Complex.normSq a + Complex.normSq b) *
        (Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap M g * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq u) ≤
        (Complex.normSq a + Complex.normSq b) *
          (Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M u + Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M v) := by
      calc
        (Complex.normSq a + Complex.normSq b) *
            (Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap M g * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq u) =
            Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap M g *
              ((Complex.normSq a + Complex.normSq b) * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq u) := by ring
        _ ≤ Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M (b • u - a • v) := hgap
        _ ≤ Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M (b • u - a • v) +
            Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M (star a • u + star b • v) :=
          le_add_of_nonneg_right (Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_nonneg hM _)
        _ = _ := fullRayleigh_pair_rotation M u v a b
    by_contra hnot
    have hstrict : 0 < (Complex.normSq a + Complex.normSq b) *
        (Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap M g * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq u -
          (Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M u + Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M v)) :=
      mul_pos hp (sub_pos.mpr (lt_of_not_ge hnot))
    nlinarith

theorem fullRayleighGap_le_pair_of_unit {M : Matrix ι ι ℂ}
    (hM : M.PosSemidef) (g u v : ι → ℂ)
    (huv : star u ⬝ᵥ v = 0) (hu : Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq u = 1)
    (hv : Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq v = 1) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap M g ≤ Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M u + Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M v := by
  simpa only [hu, mul_one] using
    fullRayleighGap_mul_normSq_le_pair hM g u v huv (hu.trans hv.symm)

variable {κ : Type*} [Fintype κ]

/-- Embedding in one actual coordinate fiber, retaining complex amplitudes. -/
def fullPairFiberVec (a : Fin 2) (z : κ → ℂ) : Fin 2 × κ → ℂ :=
  fun p => if p.1 = a then z p.2 else 0

theorem fullPairFiberVec_starDot (a : Fin 2) (u v : κ → ℂ) :
    star (fullPairFiberVec a u) ⬝ᵥ fullPairFiberVec a v = star u ⬝ᵥ v := by
  classical
  fin_cases a <;>
    simp [fullPairFiberVec, dotProduct, Fintype.sum_prod_type]

theorem fullPairFiberVec_orthogonal (u v : κ → ℂ) :
    star (fullPairFiberVec 0 u) ⬝ᵥ fullPairFiberVec 1 v = 0 := by
  classical
  simp [fullPairFiberVec, dotProduct, Fintype.sum_prod_type]

theorem fullNormSq_pairFiberVec (a : Fin 2) (z : κ → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq (fullPairFiberVec a z) = Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z := by
  unfold Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq
  rw [fullPairFiberVec_starDot]

theorem fullRayleigh_pairFiberVec (M : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ)
    (a : Fin 2) (z : κ → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M (fullPairFiberVec a z) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (M.submatrix (Prod.mk a) (Prod.mk a)) z := by
  classical
  fin_cases a <;>
    simp [Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh, fullPairFiberVec, Matrix.submatrix,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- The arithmetic mean of the two actual principal fiber compressions.
The diagonal keeps all entries of the original matrix, including escape
rates from one fiber to the other. -/
noncomputable def fullPairFiberAverage
    (M : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ) : Matrix κ κ ℂ :=
  ((1 / 2 : ℝ) : ℂ) •
    (M.submatrix (Prod.mk 0) (Prod.mk 0) +
      M.submatrix (Prod.mk 1) (Prod.mk 1))

omit [Fintype κ] in
theorem fullPairFiberAverage_isHermitian
    {M : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ} (hM : M.IsHermitian) :
    (fullPairFiberAverage M).IsHermitian := by
  exact ((hM.submatrix (Prod.mk 0)).add
    (hM.submatrix (Prod.mk 1))).smul (by simp [IsSelfAdjoint])

theorem fullPairFiberAverage_rayleigh
    (M : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ) (z : κ → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullPairFiberAverage M) z =
      (Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M (fullPairFiberVec 0 z) +
        Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M (fullPairFiberVec 1 z)) / 2 := by
  rw [fullPairFiberAverage, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_real_smul,
    fullRayleigh_pairFiberVec, fullRayleigh_pairFiberVec]
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  ring

/-- An averaged fiber compression has a lower bound equal to half the
full exact orthogonal gap, for every complex input vector. -/
theorem fullPairFiberAverage_gap_quadratic
    {M : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ} (hM : M.PosSemidef)
    (g : Fin 2 × κ → ℂ) (z : κ → ℂ) :
    (Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap M g / 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z ≤
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullPairFiberAverage M) z := by
  have h := fullRayleighGap_mul_normSq_le_pair hM g
    (fullPairFiberVec 0 z) (fullPairFiberVec 1 z)
    (fullPairFiberVec_orthogonal z z)
    (by rw [fullNormSq_pairFiberVec, fullNormSq_pairFiberVec])
  rw [fullNormSq_pairFiberVec] at h
  rw [fullPairFiberAverage_rayleigh]
  linarith

/-- Matrix form of the two-fiber bound; fiber invariance is not required. -/
theorem fullPairFiberAverage_gap_lowerBound [DecidableEq κ]
    {M : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ} (hM : M.PosSemidef)
    (g : Fin 2 × κ → ℂ) :
    (fullPairFiberAverage M -
      ((Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap M g / 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)).PosSemidef := by
  have hH : (fullPairFiberAverage M -
      ((Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap M g / 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)).IsHermitian :=
    (fullPairFiberAverage_isHermitian hM.isHermitian).sub
      (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]))
  apply (Qatlib.Concepts.GibbsSource.SourceForms.fullHermitian_posSemidef_iff hH).mpr
  intro z
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_sub, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_real_smul, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_one]
  exact sub_nonneg.mpr (fullPairFiberAverage_gap_quadratic hM g z)

end QuantumAlgorithmResearch.GibbsParentHamiltonian
