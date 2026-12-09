import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.RationalSqrtSeries
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchingRelaxationRounding
import Qatlib.Concepts.ScaledSqrt.SqrtBounds.ScaledRationalSqrt
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.ScaledSqrt.SqrtBounds

/-!
# The actual rational polynomial Gram factor

The finite matrix polynomial uses the proved rational square-root recurrence.
Its scale is the upper endpoint of the existing executed rational bisection.
Spectral estimates compare this concrete output to the same positive matrix
square root used by the ideal rounding consumer. Matrix norms in this module
are explicitly Euclidean operator norms, not Frobenius norms.
-/

set_option autoImplicit false

open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
open Matrix

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.RationalGramFactor

open Qatlib.Concepts.FinitePrecision.ComputableInput.RationalSqrtSeries MatchingRelaxationRounding

/-- Rational input to the binomial polynomial. -/
def rationalA {n : ℕ} (Cq : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  1 - (1 / (n : ℚ)) • Cq

/-- The actual finite rational polynomial, with coefficient `k` at degree `k+1`. -/
def rationalQ {n : ℕ} (Cq : Matrix (Fin n) (Fin n) ℚ) (L : ℕ) :
    Matrix (Fin n) (Fin n) ℚ :=
  1 - ∑ k ∈ Finset.range L, Qatlib.Concepts.FinitePrecision.ComputableInput.RationalSqrtSeries.sqrtCoeff k • rationalA Cq ^ (k + 1)

/-- The upper endpoint of the executed bisection at the public scale `n`. -/
def sqrtScale (n k : ℕ) : ℚ :=
  (Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket (n : ℚ) (n : ℚ) k).2.1

/-- Complete rational matrix output of the polynomial-and-bisection procedure. -/
def rationalFactor {n : ℕ} (Cq : Matrix (Fin n) (Fin n) ℚ) (L k : ℕ) :
    Matrix (Fin n) (Fin n) ℚ :=
  sqrtScale n k • rationalQ Cq L

noncomputable section

def castMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℝ :=
  A.map (algebraMap ℚ ℝ)

private theorem castMatrix_smul {n : ℕ} (r : ℚ) (A : Matrix (Fin n) (Fin n) ℚ) :
    castMatrix (r • A) = (r : ℝ) • castMatrix A := by
  ext i j
  simp [castMatrix, Matrix.smul_apply]

private theorem castMatrix_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) :
    castMatrix (A - B) = castMatrix A - castMatrix B := by
  exact (algebraMap ℚ ℝ).mapMatrix.map_sub A B

private theorem castMatrix_one (n : ℕ) :
    castMatrix (1 : Matrix (Fin n) (Fin n) ℚ) = 1 :=
  (algebraMap ℚ ℝ).mapMatrix.map_one

private theorem castMatrix_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) :
    castMatrix (A ^ k) = (castMatrix A) ^ k :=
  (algebraMap ℚ ℝ).mapMatrix.map_pow A k

private theorem castMatrix_sum {n : ℕ} (L : ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℚ) :
    castMatrix (∑ k ∈ Finset.range L, A k) = ∑ k ∈ Finset.range L, castMatrix (A k) :=
  map_sum (algebraMap ℚ ℝ).mapMatrix A (Finset.range L)

def realQ {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (L : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 - ∑ k ∈ Finset.range L,
    (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalSqrtSeries.sqrtCoeff k : ℝ) • (1 - (1 / (n : ℝ)) • C) ^ (k + 1)

theorem rationalQ_cast {n : ℕ} (Cq : Matrix (Fin n) (Fin n) ℚ) (L : ℕ) :
    castMatrix (rationalQ Cq L) = realQ (castMatrix Cq) L := by
  simp only [rationalQ, rationalA, castMatrix_sub, castMatrix_one, castMatrix_sum,
    castMatrix_smul, castMatrix_pow, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, realQ]

@[fun_prop] private theorem continuous_realSqrtPolynomial (L : ℕ) :
    Continuous (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalSqrtSeries.realSqrtPolynomial L) := by
  unfold Qatlib.Concepts.FinitePrecision.ComputableInput.RationalSqrtSeries.realSqrtPolynomial
  fun_prop

private theorem realQ_eq_cfc {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : C.IsHermitian) (L : ℕ) :
    realQ C L = cfc (fun x : ℝ => Qatlib.Concepts.FinitePrecision.ComputableInput.RationalSqrtSeries.realSqrtPolynomial L (1 - x / (n : ℝ))) C := by
  have ha : IsSelfAdjoint C := hC
  have hcont : Continuous (fun x : ℝ => 1 - x / (n : ℝ)) :=
    continuous_const.sub (continuous_id.div_const _)
  have hbase : cfc (fun x : ℝ => 1 - x / (n : ℝ)) C =
      1 - (1 / (n : ℝ)) • C := by
    have hf : (fun x : ℝ => 1 - x / (n : ℝ)) =
        fun x => 1 - (1 / (n : ℝ)) * x := by funext x; ring
    rw [hf]
    rw [cfc_sub, cfc_const_one ℝ C, cfc_const_mul_id (1 / (n : ℝ)) C ha]
  unfold realQ Qatlib.Concepts.FinitePrecision.ComputableInput.RationalSqrtSeries.realSqrtPolynomial
  rw [cfc_sub, cfc_const_one ℝ C]
  congr 1
  have hsum : cfc (fun x : ℝ => ∑ k ∈ Finset.range L,
      (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalSqrtSeries.sqrtCoeff k : ℝ) * (1 - x / (n : ℝ)) ^ (k + 1)) C =
      ∑ k ∈ Finset.range L,
        cfc (fun x : ℝ => (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalSqrtSeries.sqrtCoeff k : ℝ) * (1 - x / (n : ℝ)) ^ (k + 1)) C := by
    simpa only [Finset.sum_fn] using cfc_sum (fun k (x : ℝ) =>
      (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalSqrtSeries.sqrtCoeff k : ℝ) * (1 - x / (n : ℝ)) ^ (k + 1)) C (Finset.range L)
  rw [hsum]
  apply Finset.sum_congr rfl
  intro k _
  rw [cfc_const_mul,
    cfc_pow (fun x : ℝ => 1 - x / (n : ℝ)) (k + 1) C (by fun_prop) ha, hbase]

/-- Unit diagonal and positivity give the required spectral upper bound from
the actual trace. The lower bound is the explicit repaired matrix floor. -/
theorem spectrum_mem_Icc {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (beta : ℝ) (hC : C.PosSemidef) (hdiag : ∀ v, C v v = 1)
    (hfloor : (C - beta • 1).PosSemidef) {x : ℝ} (hx : x ∈ spectrum ℝ C) :
    x ∈ Set.Icc beta (n : ℝ) := by
  have ha : IsSelfAdjoint C := hC.isHermitian
  have hl : algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) beta ≤ C := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Matrix.le_iff.mpr hfloor
  refine ⟨(algebraMap_le_iff_le_spectrum ha).mp hl x hx, ?_⟩
  rw [hC.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  calc
    _ ≤ ∑ j, hC.isHermitian.eigenvalues j :=
      Finset.single_le_sum (fun j _ => hC.eigenvalues_nonneg j) (Finset.mem_univ i)
    _ = Matrix.trace C := by simpa using hC.isHermitian.trace_eq_sum_eigenvalues.symm
    _ = (n : ℝ) := by simp [Matrix.trace, hdiag]

/-- The scale is produced by rational bisection, with its actual finite width. -/
theorem sqrtScale_bounds (n k : ℕ) (hn : 1 ≤ n) :
    Real.sqrt (n : ℝ) ≤ (sqrtScale n k : ℝ) ∧
      (sqrtScale n k : ℝ) - Real.sqrt (n : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ k := by
  have hnq : (1 : ℚ) ≤ n := by exact_mod_cast hn
  obtain ⟨_, _, _, _, _, hwidth, _, hlo, hhi⟩ :=
    Qatlib.Concepts.ScaledSqrt.SqrtBounds.g1 (n : ℚ) (n : ℚ) k
      (by linarith) (by positivity) (by nlinarith)
  simp only [Rat.cast_natCast] at hlo hhi
  refine ⟨hhi, ?_⟩
  have hw : ((Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket (n : ℚ) (n : ℚ) k).2.1 : ℝ) -
      ((Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket (n : ℚ) (n : ℚ) k).1 : ℝ) =
        (n : ℝ) / (2 : ℝ) ^ k := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) hwidth
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
      Rat.cast_ofNat] using h
  change ((Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket (n : ℚ) (n : ℚ) k).2.1 : ℝ) -
    Real.sqrt (n : ℝ) ≤ _
  linarith

theorem rationalFactor_cast_eq_cfc {n : ℕ} (Cq : Matrix (Fin n) (Fin n) ℚ)
    (hC : (castMatrix Cq).IsHermitian) (L k : ℕ) :
    castMatrix (rationalFactor Cq L k) =
      cfc (fun x : ℝ => (sqrtScale n k : ℝ) *
        Qatlib.Concepts.FinitePrecision.ComputableInput.RationalSqrtSeries.realSqrtPolynomial L (1 - x / (n : ℝ))) (castMatrix Cq) := by
  rw [rationalFactor, castMatrix_smul, rationalQ_cast, realQ_eq_cfc _ hC]
  exact (cfc_const_mul _ _ _ (by fun_prop)).symm

private theorem scalar_factor_error (n L k : ℕ) (hn : 1 ≤ n)
    (beta x : ℝ) (hbeta : 0 < beta) (hbeta1 : beta ≤ 1)
    (hx : x ∈ Set.Icc beta (n : ℝ)) :
    |(sqrtScale n k : ℝ) * Qatlib.Concepts.FinitePrecision.ComputableInput.RationalSqrtSeries.realSqrtPolynomial L (1 - x / (n : ℝ)) - Real.sqrt x| ≤
      (n : ℝ) * (1 - beta / (n : ℝ)) ^ (L + 1) + (n : ℝ) / (2 : ℝ) ^ k := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hq0 : 0 ≤ 1 - beta / (n : ℝ) := by
    have hbn : beta ≤ (n : ℝ) := hbeta1.trans hn1
    exact sub_nonneg.mpr ((div_le_one hn0).mpr hbn)
  have hq1 : 1 - beta / (n : ℝ) < 1 := by
    have hb := div_pos hbeta hn0
    linarith
  have hz0 : 0 ≤ 1 - x / (n : ℝ) :=
    sub_nonneg.mpr ((div_le_one hn0).mpr hx.2)
  have hzq : 1 - x / (n : ℝ) ≤ 1 - beta / (n : ℝ) := by
    exact sub_le_sub_left (div_le_div_of_nonneg_right hx.1 hn0.le) 1
  have he := Qatlib.Concepts.FinitePrecision.ComputableInput.RationalSqrtSeries.realSqrtPolynomial_error L hz0 hzq hq1
  have hp := Qatlib.Concepts.FinitePrecision.ComputableInput.RationalSqrtSeries.realSqrtPolynomial_mem_Icc L hz0 (hzq.trans_lt hq1)
  have hs := sqrtScale_bounds n k hn
  have hroot : Real.sqrt (n : ℝ) * Real.sqrt (1 - (1 - x / (n : ℝ))) = Real.sqrt x := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
    ring
  have hsn : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    apply (Real.sqrt_le_left hn0.le).mpr
    nlinarith
  have hfirst : ((sqrtScale n k : ℝ) - Real.sqrt (n : ℝ)) *
      Qatlib.Concepts.FinitePrecision.ComputableInput.RationalSqrtSeries.realSqrtPolynomial L (1 - x / (n : ℝ)) ≤ (n : ℝ) / (2 : ℝ) ^ k := by
    calc
      _ ≤ ((sqrtScale n k : ℝ) - Real.sqrt (n : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hp.2 (sub_nonneg.mpr hs.1)
      _ ≤ _ := by simpa only [mul_one] using hs.2
  have hsecond : Real.sqrt (n : ℝ) *
      (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalSqrtSeries.realSqrtPolynomial L (1 - x / (n : ℝ)) -
        Real.sqrt (1 - (1 - x / (n : ℝ)))) ≤
      (n : ℝ) * (1 - beta / (n : ℝ)) ^ (L + 1) :=
    mul_le_mul hsn he.2 he.1 hn0.le
  have hdecomp : (sqrtScale n k : ℝ) * Qatlib.Concepts.FinitePrecision.ComputableInput.RationalSqrtSeries.realSqrtPolynomial L (1 - x / (n : ℝ)) - Real.sqrt x =
      ((sqrtScale n k : ℝ) - Real.sqrt (n : ℝ)) * Qatlib.Concepts.FinitePrecision.ComputableInput.RationalSqrtSeries.realSqrtPolynomial L (1 - x / (n : ℝ)) +
        Real.sqrt (n : ℝ) * (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalSqrtSeries.realSqrtPolynomial L (1 - x / (n : ℝ)) -
          Real.sqrt (1 - (1 - x / (n : ℝ)))) := by
    rw [← hroot]
    ring
  rw [hdecomp, abs_of_nonneg (add_nonneg
    (mul_nonneg (sub_nonneg.mpr hs.1) hp.1) (mul_nonneg (Real.sqrt_nonneg _) he.1))]
  linarith

private theorem real_matrix_norm_cfc_le {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : C.IsHermitian) (f : ℝ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hf : ∀ x ∈ spectrum ℝ C, |f x| ≤ c) : ‖cfc f C‖ ≤ c := by
  rw [hC.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg hc).mpr
  intro i
  have hi : hC.eigenvalues i ∈ spectrum ℝ C := by
    rw [hC.spectrum_real_eq_range_eigenvalues]
    exact ⟨i, rfl⟩
  simpa only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs]
    using hf (hC.eigenvalues i) hi

/-- Euclidean operator error of the actual rational factor, obtained by
applying the scalar recurrence estimate on the actual spectrum. -/
theorem rationalFactor_norm_error {n : ℕ} (Cq : Matrix (Fin n) (Fin n) ℚ)
    (L k : ℕ) (hn : 1 ≤ n) (beta : ℝ) (hbeta : 0 < beta) (hbeta1 : beta ≤ 1)
    (hC : (castMatrix Cq).PosSemidef) (hdiag : ∀ v, Cq v v = 1)
    (hfloor : (castMatrix Cq - beta • 1).PosSemidef) :
    ‖castMatrix (rationalFactor Cq L k) - CFC.sqrt (castMatrix Cq)‖ ≤
      (n : ℝ) * (1 - beta / (n : ℝ)) ^ (L + 1) + (n : ℝ) / (2 : ℝ) ^ k := by
  have ha : IsSelfAdjoint (castMatrix Cq) := hC.isHermitian
  have hdiag' (v : Fin n) : castMatrix Cq v v = 1 := by simp [castMatrix, hdiag]
  have hq0 : 0 ≤ 1 - beta / (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    exact sub_nonneg.mpr ((div_le_one hn0).mpr (hbeta1.trans hn1))
  have hroot : CFC.sqrt (castMatrix Cq) = cfc Real.sqrt (castMatrix Cq) := by
    rw [CFC.sqrt_eq_real_sqrt _ hC.nonneg, cfcₙ_eq_cfc]
  rw [rationalFactor_cast_eq_cfc Cq hC.isHermitian L k, hroot, ← cfc_sub]
  apply real_matrix_norm_cfc_le _ hC.isHermitian _ _ (by positivity)
  intro x hx
  exact scalar_factor_error n L k hn beta x hbeta hbeta1
    (spectrum_mem_Icc (castMatrix Cq) beta hC hdiag' hfloor hx)

/-- The original degree threshold makes the actual spectral tail small.
The finite geometric bound also handles the endpoint `q = 0`. -/
theorem degree_tail_bound (n L : ℕ) (hn : 1 ≤ n)
    (beta kappa : ℝ) (hbeta : 0 < beta) (hbeta1 : beta ≤ 1) (hkappa : 0 < kappa)
    (hL : 4 * (n : ℝ) ^ 2 / (beta * kappa) ≤ (L : ℝ)) :
    (n : ℝ) * (1 - beta / (n : ℝ)) ^ (L + 1) ≤ kappa / 4 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hq0 : 0 ≤ 1 - beta / (n : ℝ) :=
    sub_nonneg.mpr ((div_le_one hn0).mpr (hbeta1.trans hn1))
  have hq1 : 1 - beta / (n : ℝ) ≤ 1 := by
    have hb := div_nonneg hbeta.le hn0.le
    linarith
  have hg := Qatlib.Concepts.FinitePrecision.ComputableInput.RationalSqrtSeries.geometric_power_bound (L + 1) hq0 hq1
  have hd : 0 < 1 + ((L + 1 : ℕ) : ℝ) * (1 - (1 - beta / (n : ℝ))) := by
    have hp : 0 ≤ 1 - (1 - beta / (n : ℝ)) := by linarith
    positivity
  have hmul := (div_le_iff₀ (mul_pos hbeta hkappa)).mp hL
  have hlower : 4 * (n : ℝ) ≤
      kappa * (1 + ((L + 1 : ℕ) : ℝ) * (1 - (1 - beta / (n : ℝ)))) := by
    have he : kappa * (1 + ((L + 1 : ℕ) : ℝ) * (1 - (1 - beta / (n : ℝ)))) * (n : ℝ) =
        kappa * (n : ℝ) + kappa * ((L + 1 : ℕ) : ℝ) * beta := by
      field_simp
      ring
    have hprod : (4 * (n : ℝ)) * (n : ℝ) ≤
        (kappa * (1 + ((L + 1 : ℕ) : ℝ) * (1 - (1 - beta / (n : ℝ))))) * (n : ℝ) := by
      rw [he]
      push_cast
      nlinarith
    exact le_of_mul_le_mul_right hprod hn0
  calc
    _ ≤ (n : ℝ) * (1 / (1 + ((L + 1 : ℕ) : ℝ) * (1 - (1 - beta / (n : ℝ))))) :=
      mul_le_mul_of_nonneg_left hg hn0.le
    _ ≤ kappa / 4 := by
      rw [mul_one_div]
      apply (div_le_iff₀ hd).mpr
      nlinarith

private theorem column_norm_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n) :
    ‖WithLp.toLp 2 (fun i => A i v)‖ ≤ ‖A‖ := by
  have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 (Pi.single v (1 : ℝ)))
  change ‖WithLp.toLp 2 (A *ᵥ Pi.single v (1 : ℝ))‖ ≤
    ‖A‖ * ‖PiLp.single 2 (β := fun _ : Fin n => ℝ) v (1 : ℝ)‖ at h
  simpa only [PiLp.norm_single, norm_one, mul_one, Matrix.mulVec_single_one, Matrix.col_apply'] using h

/-- The actual rational output approximates every column of the same positive
square root used by the ideal rounding theorem. -/
theorem rationalFactor_column_error {n : ℕ}
    (Cq : Matrix (Fin n) (Fin n) ℚ) (beta kappa : ℚ) (L k : ℕ)
    (hn : 2 ≤ n) (hbeta : 0 < beta) (hbeta1 : beta ≤ 1)
    (hkappa : 0 < kappa) (_hkappa1 : kappa ≤ 1)
    (hC : (Cq.map (algebraMap ℚ ℝ)).PosSemidef) (hdiag : ∀ v, Cq v v = 1)
    (hfloor : (Cq.map (algebraMap ℚ ℝ) - (beta : ℝ) • 1).PosSemidef)
    (hL : 4 * (n : ℝ) ^ 2 / ((beta : ℝ) * (kappa : ℝ)) ≤ (L : ℝ))
    (hk : (n : ℝ) / (2 : ℝ) ^ k ≤ (kappa : ℝ) / (4 * (n : ℝ))) (v : Fin n) :
    ‖WithLp.toLp 2 (fun i => (rationalFactor Cq L k i v : ℝ)) -
      relaxationGramVec (Cq.map (algebraMap ℚ ℝ)) v‖ ≤ (kappa : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hbetaR : (0 : ℝ) < beta := by exact_mod_cast hbeta
  have hbeta1R : (beta : ℝ) ≤ 1 := by exact_mod_cast hbeta1
  have hkappaR : (0 : ℝ) < kappa := by exact_mod_cast hkappa
  have htail := degree_tail_bound n L hn1 (beta : ℝ) (kappa : ℝ)
    hbetaR hbeta1R hkappaR hL
  have hround : (n : ℝ) / (2 : ℝ) ^ k ≤ (kappa : ℝ) / 4 := by
    apply hk.trans
    exact div_le_div_of_nonneg_left hkappaR.le (by norm_num) (by nlinarith)
  have hnorm := rationalFactor_norm_error Cq L k hn1 (beta : ℝ)
    hbetaR hbeta1R hC hdiag hfloor
  have hcol := column_norm_le (castMatrix (rationalFactor Cq L k) - CFC.sqrt (castMatrix Cq)) v
  have he : WithLp.toLp 2 (fun i =>
      (castMatrix (rationalFactor Cq L k) - CFC.sqrt (castMatrix Cq)) i v) =
      WithLp.toLp 2 (fun i => (rationalFactor Cq L k i v : ℝ)) -
        relaxationGramVec (Cq.map (algebraMap ℚ ℝ)) v := by
    rfl
  rw [he] at hcol
  linarith

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.RationalGramFactor
