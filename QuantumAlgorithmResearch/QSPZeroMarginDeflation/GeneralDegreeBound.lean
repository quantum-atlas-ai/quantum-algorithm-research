module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralZeroMarginFFT
public import Qatlib.Concepts.LaurentPolys.CircleComplement
public import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

@[expose] public section

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! A degree-only consequence of the general-complex producer. The input's
circle promise bounds its literal coefficients via the existing exact DFT
identity, so the algorithmic scale is not an additional uncontrolled parameter.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- A whole-circle bound controls every literal input coefficient. -/
theorem general_floor_input_coefficient_bound (d : ℕ) (p : Fin (d + 1) → ℂ)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1)
    (i : Fin (d + 1)) : ‖p i‖ ≤ 1 := by
  classical
  let N := d + 1
  let ω := Complex.exp ((2 * Real.pi / (N : ℝ) : ℝ) * Complex.I)
  have hN : 0 < N := by dsimp only [N]; omega
  have hNreal : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hω : IsPrimitiveRoot ω N := by
    convert Complex.isPrimitiveRoot_exp N hN.ne' using 1
    dsimp only [ω]
    congr 1; push_cast; ring
  have hωnorm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hdegree : (generalFloorInput p).natDegree < N := by
    have hd := laurentCoefficientPolynomial_degree p
    change (laurentCoefficientPolynomial p).natDegree < d + 1
    omega
  have hcoeff : (generalFloorInput p).coeff i.val = p i := by
    rw [generalFloorInput, laurentCoefficientPolynomial_coeff, dif_pos i.isLt]
  have hdft := canonicalComplement_polynomial_dft_exact (generalFloorInput p) N hN hdegree ω hω i.val i.isLt
  rw [hcoeff] at hdft
  have hs : (∑ j : Fin N, ‖(generalFloorInput p).eval (ω ^ j.val)‖) ≤ (N : ℝ) := by
    calc
      _ ≤ ∑ _j : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun j _ =>
        hP _ (by rw [norm_pow, hωnorm, one_pow]))
      _ = (N : ℝ) := by simp
  calc
    ‖p i‖ = ‖(N : ℂ)⁻¹ * ∑ j : Fin N,
      (generalFloorInput p).eval (ω ^ j.val) * ω ^ (-(i.val * j.val : ℤ))‖ := congrArg norm hdft.symm
    _ = (N : ℝ)⁻¹ * ‖∑ j : Fin N,
      (generalFloorInput p).eval (ω ^ j.val) * ω ^ (-(i.val * j.val : ℤ))‖ := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
    _ ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, ‖(generalFloorInput p).eval (ω ^ j.val)‖ := by
      apply mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNreal.le)
      simpa only [norm_mul, norm_zpow, hωnorm, _root_.one_zpow, mul_one] using
        norm_sum_le Finset.univ (fun j : Fin N =>
          (generalFloorInput p).eval (ω ^ j.val) * ω ^ (-(i.val * j.val : ℤ)))
    _ ≤ (N : ℝ)⁻¹ * (N : ℝ) := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hNreal.le)
    _ = 1 := inv_mul_cancel₀ hNreal.ne'

/-- Rescaling the existing unit-circle coefficient bound accommodates
floored outputs, whose circle norm need not be at most one. -/
theorem general_floor_input_coefficient_bound_of_bound
    (d : ℕ) (p : Fin (d + 1) → ℂ) (B : ℝ) (hB : 0 < B)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ B)
    (i : Fin (d + 1)) : ‖p i‖ ≤ B := by
  let u : Fin (d + 1) → ℂ := fun j => (B : ℂ)⁻¹ * p j
  have heval (z : ℂ) :
      (generalFloorInput u).eval z = (B : ℂ)⁻¹ * (generalFloorInput p).eval z := by
    simp only [generalFloorInput, laurentCoefficientPolynomial_eval, Finset.mul_sum, u]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hu : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput u).eval z‖ ≤ 1 := by
    intro z hz
    rw [heval, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hB.le]
    calc
      _ ≤ B⁻¹ * B := mul_le_mul_of_nonneg_left (hP z hz) (inv_nonneg.mpr hB.le)
      _ = 1 := inv_mul_cancel₀ hB.ne'
  have hi := general_floor_input_coefficient_bound d u hu i
  change ‖(B : ℂ)⁻¹ * p i‖ ≤ 1 at hi
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hB.le,
    ← div_eq_inv_mul] at hi
  exact (div_le_one hB).mp hi

/-- The actual scale has a polynomial degree bound for every valid input. -/
theorem general_floor_scale_degree_bound (d : ℕ) (p : Fin (d + 1) → ℂ)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) :
    generalFloorScale p ≤ 6 * ((d + 1 : ℕ) : ℝ) ^ 2 ∧
      Real.sqrt (generalFloorScale p) ≤ 3 * ((d + 1 : ℕ) : ℝ) := by
  let S := ∑ i, (|(p i).re| + |(p i).im|)
  have hD : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast (show 1 ≤ d + 1 by omega)
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hterm (i : Fin (d + 1)) : |(p i).re| + |(p i).im| ≤ 2 := by
    have hi := general_floor_input_coefficient_bound d p hP i
    have hre := (Complex.abs_re_le_norm (p i)).trans hi
    have him := (Complex.abs_im_le_norm (p i)).trans hi
    linarith
  have hS : S ≤ 2 * ((d + 1 : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin (d + 1), (2 : ℝ) := Finset.sum_le_sum (fun i _ => hterm i)
      _ = _ := by simp; ring
  have hscale : generalFloorScale p = 2 + S ^ 2 := rfl
  have hbound : generalFloorScale p ≤ 6 * ((d + 1 : ℕ) : ℝ) ^ 2 := by
    rw [hscale]
    nlinarith [sq_nonneg (((d + 1 : ℕ) : ℝ) - 1)]
  refine ⟨hbound, ?_⟩
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith [sq_nonneg ((d + 1 : ℕ) : ℝ)]

/-- G41: a uniform degree/tolerance majorant for this general-complex output.
This strengthens G39's sampling consequence; its original contract is retained. -/
theorem general_zero_margin_floor_fft_degree_bound
    (d : ℕ) (p : Fin (d + 1) → ℂ) (ε : ℝ)
    (hd : 0 < d) (hε : 0 < ε) (hε1 : ε < 1)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ 2 * d < 2 ^ k ∧
      ((2 ^ k : ℕ) : ℝ) ≤ 1048576 * (d : ℝ) * (d + 1 : ℕ) / Real.sqrt ε *
        (1 + Real.log (((d + 1 : ℕ) : ℝ) / ε)) ∧
      (generalFloorOutput p (ε / 8) k).natDegree ≤ d ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        circleResidual (generalFloorInput p) (generalFloorOutput p (ε / 8) k) z ≤ ε ∧
        ‖(circleCompletion (generalFloorInput p) (generalFloorOutput p (ε / 8) k) z)ᴴ *
          circleCompletion (generalFloorInput p) (generalFloorOutput p (ε / 8) k) z - 1‖ ≤ ε) := by
  let M := generalFloorScale p
  let D : ℝ := (d + 1 : ℕ)
  let L := 1 + Real.log (D / ε)
  have hM : 0 < M := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (general_floor_scale_two_le p)
  have hD1 : 1 ≤ D := by dsimp only [D]; exact_mod_cast (show 1 ≤ d + 1 by omega)
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hratio : D ≤ D / ε := by apply (le_div_iff₀ hε).mpr; nlinarith
  have hratio1 : 1 ≤ D / ε := hD1.trans hratio
  have hlogD : Real.log D ≤ Real.log (D / ε) := Real.log_le_log hD hratio
  have hL1 : 1 ≤ L := by dsimp only [L]; exact le_add_of_nonneg_right (Real.log_nonneg hratio1)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hscale := general_floor_scale_degree_bound d p hP
  have hlog6 : Real.log (6 : ℝ) ≤ 3 := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 6) (by norm_num : (6 : ℝ) ≤ 2 ^ 3)
    rw [Real.log_pow] at hh
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    norm_num at hh
    linarith
  have hlogM : Real.log M ≤ 3 + 2 * Real.log D := by
    have hh := Real.log_le_log hM hscale.1
    change Real.log M ≤ Real.log (6 * D ^ 2) at hh
    rw [Real.log_mul (by norm_num : (6 : ℝ) ≠ 0) (pow_ne_zero _ hD.ne'), Real.log_pow] at hh
    norm_num at hh
    linarith
  have hlogEq : Real.log (D * M / ε) = Real.log M + Real.log (D / ε) := by
    rw [show D * M / ε = M * (D / ε) by ring,
      Real.log_mul hM.ne' (div_ne_zero hD.ne' hε.ne')]
  have hlogUpper : 1 + Real.log (D * M / ε) ≤ 4 * L := by
    rw [hlogEq]
    dsimp only [L]
    linarith
  have hlog0 : 0 ≤ 1 + Real.log (D * M / ε) := by
    have hh : 1 ≤ D * M / ε := by
      apply (le_div_iff₀ hε).mpr
      have hM2 : 2 ≤ M := general_floor_scale_two_le p
      nlinarith
    have hr := Real.log_nonneg hh
    linarith
  have hsε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  obtain ⟨k, hk, hfit, hN, hout, herr⟩ := general_zero_margin_floor_fft_residual d p ε hd hε hε1 hP
  have hN' : ((2 ^ k : ℕ) : ℝ) ≤ 1048576 * (d : ℝ) * D / Real.sqrt ε * L := by
    have hfirst : 65536 * (d : ℝ) * Real.sqrt M / Real.sqrt ε ≤
        65536 * (d : ℝ) * (3 * D) / Real.sqrt ε :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hscale.2 (by positivity)) hsε.le
    calc
      _ ≤ (65536 * (d : ℝ) * Real.sqrt M / Real.sqrt ε) * (1 + Real.log (D * M / ε)) := hN
      _ ≤ (65536 * (d : ℝ) * (3 * D) / Real.sqrt ε) * (4 * L) :=
        mul_le_mul hfirst hlogUpper hlog0 (by positivity)
      _ = 786432 * (d : ℝ) * D / Real.sqrt ε * L := by ring
      _ ≤ 1048576 * (d : ℝ) * D / Real.sqrt ε * L := by
        have hh : 0 ≤ (d : ℝ) * D / Real.sqrt ε * L := by positivity
        calc
          _ = 786432 * ((d : ℝ) * D / Real.sqrt ε * L) := by ring
          _ ≤ 1048576 * ((d : ℝ) * D / Real.sqrt ε * L) :=
            mul_le_mul_of_nonneg_right (by norm_num) hh
          _ = _ := by ring
  exact ⟨k, hk, hfit, hN', hout, herr⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
