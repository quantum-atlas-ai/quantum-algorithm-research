import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyContactProfile
import Mathlib.Algebra.BigOperators.Intervals
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralLaurentAlgebra
import Qatlib.Concepts.NativeNumerics.NlfftPipeline.NonlinearFourierSU2
import Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteGatePhaseBoundary
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralProfileMass
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.NativeNumerics.NlfftPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-!
# Actual noisy source coefficient error and returned-profile evaluation

Coefficient mass is the sum, not maximum, of complex coefficient norms.
The source-error theorem is derived from all represented coefficients and an
explicit original-polynomial degree cap; it is not inferred from circle errors.
The actual half-array clears to the returned polynomial for nonzero arguments.
Its real-projection interpretation is restricted to the unit circle.
Quotient binomial/Lipschitz, Gamma, positivity and final FFT remain separate.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open Qatlib Polynomial
open scoped BigOperators

/-- Sum of complex coefficient norms, not the polynomial coefficient maximum. -/
noncomputable def noisyCoefficientMass (p : Polynomial ℂ) : ℝ :=
  p.sum (fun _ c => ‖c‖)

private theorem noisy_mass_on (p : Polynomial ℂ) (s : Finset ℕ) (hs : p.support ⊆ s) :
    noisyCoefficientMass p = ∑ i ∈ s, ‖p.coeff i‖ := by
  classical
  change (∑ i ∈ p.support, ‖p.coeff i‖) = _
  apply Finset.sum_subset hs
  intro i _ hi
  have hc : p.coeff i = 0 := by simpa only [Polynomial.mem_support_iff, not_not] using hi
  simp [hc]

private theorem noisy_mass_nonneg (p : Polynomial ℂ) : 0 ≤ noisyCoefficientMass p := by
  classical
  exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)

private theorem noisy_mass_zero : noisyCoefficientMass 0 = 0 := by
  simp [noisyCoefficientMass]

private theorem noisy_mass_add (p q : Polynomial ℂ) :
    noisyCoefficientMass (p + q) ≤ noisyCoefficientMass p + noisyCoefficientMass q := by
  classical
  let s := p.support ∪ q.support
  have hp : p.support ⊆ s := Finset.subset_union_left
  have hq : q.support ⊆ s := Finset.subset_union_right
  rw [noisy_mass_on (p + q) s Polynomial.support_add, noisy_mass_on p s hp, noisy_mass_on q s hq]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Polynomial.coeff_add]
  exact norm_add_le _ _

private theorem noisy_mass_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) :
    noisyCoefficientMass (∑ i ∈ s, f i) ≤ ∑ i ∈ s, noisyCoefficientMass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [noisy_mass_zero]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (noisy_mass_add _ _).trans (add_le_add (le_refl _) ih)

private theorem noisy_mass_monomial (i : ℕ) (c : ℂ) :
    noisyCoefficientMass (monomial i c) = ‖c‖ := by
  exact Polynomial.sum_monomial_index c (fun _ a => ‖a‖) (by simp)

private theorem noisy_mass_mul (p q : Polynomial ℂ) :
    noisyCoefficientMass (p * q) ≤ noisyCoefficientMass p * noisyCoefficientMass q := by
  classical
  rw [Polynomial.mul_eq_sum_sum]
  apply (noisy_mass_sum p.support _).trans
  calc
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, ‖p.coeff i‖ * ‖q.coeff j‖ := by
      apply Finset.sum_le_sum
      intro i _
      exact (noisy_mass_sum q.support _).trans_eq (by
        simp only [noisy_mass_monomial, norm_mul])
    _ = _ := by
      simp only [noisyCoefficientMass, Polynomial.sum]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]

private theorem noisy_mass_neg (p : Polynomial ℂ) :
    noisyCoefficientMass (-p) = noisyCoefficientMass p := by
  simp [noisyCoefficientMass, Polynomial.sum]

private theorem noisy_mass_sub (p q : Polynomial ℂ) :
    noisyCoefficientMass (p - q) ≤ noisyCoefficientMass p + noisyCoefficientMass q := by
  simpa only [sub_eq_add_neg, noisy_mass_neg] using noisy_mass_add p (-q)

private theorem noisy_mass_range (p : Polynomial ℂ) (d : ℕ) (hd : p.natDegree ≤ d) :
    noisyCoefficientMass p = ∑ i ∈ Finset.range (d + 1), ‖p.coeff i‖ := by
  apply noisy_mass_on
  intro i hi
  have hle : i ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
  exact Finset.mem_range.mpr (by omega)

private theorem noisy_mass_reflect_star (p : Polynomial ℂ) (d : ℕ) (hd : p.natDegree ≤ d) :
    noisyCoefficientMass ((p.map (starRingEnd ℂ)).reflect d) = noisyCoefficientMass p := by
  have hdeg : ((p.map (starRingEnd ℂ)).reflect d).natDegree ≤ d :=
    Polynomial.natDegree_reflect_le.trans (max_le (le_refl d) (Polynomial.natDegree_map_le.trans hd))
  rw [noisy_mass_range _ d hdeg, noisy_mass_range p d hd]
  calc
    _ = ∑ i ∈ Finset.range (d + 1), ‖p.coeff (d - i)‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Polynomial.coeff_reflect, Polynomial.coeff_map,
        Polynomial.revAt_le (by have := Finset.mem_range.mp hi; omega)]
      simp
    _ = _ := by simpa only [Nat.add_sub_cancel] using
      Finset.sum_range_reflect (fun i => ‖p.coeff i‖) (d + 1)

private theorem noisy_mass_fin (p : Polynomial ℂ) (d : ℕ) (hd : p.natDegree ≤ d) :
    noisyCoefficientMass p = ∑ i : Fin (d + 1), ‖p.coeff i.val‖ := by
  rw [noisy_mass_range p d hd]
  exact (Fin.sum_univ_eq_sum_range (fun i => ‖p.coeff i‖) (d + 1)).symm

private theorem noisy_data_degree (xs : List GaussianRat) (d : ℕ) (hlen : xs.length = d + 1) :
    (dataPolynomial xs).natDegree ≤ d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [dataPolynomial_coeff, List.getD_eq_default xs gzero (by omega), complex_gzero]

private theorem noisy_data_mass (xs : List GaussianRat) (d : ℕ) (hlen : xs.length = d + 1) :
    noisyCoefficientMass (dataPolynomial xs) ≤ (noisyPacketMass d xs : ℝ) := by
  rw [noisy_mass_fin _ d (noisy_data_degree xs d hlen)]
  simp only [dataPolynomial_coeff]
  change (∑ i : Fin (d + 1), ‖gaussianRatComplex (xs.getD i.val gzero)‖) ≤ _
  have hpair (q : GaussianRat) : ‖gaussianRatComplex q‖ ≤ ((|q.1| + |q.2| : ℚ) : ℝ) := by
    simpa [gaussianRatComplex] using Complex.norm_le_abs_re_add_abs_im (gaussianRatComplex q)
  calc
    _ ≤ ∑ i : Fin (d + 1), (((|(xs.getD i.val gzero).1| + |(xs.getD i.val gzero).2| : ℚ) : ℝ)) :=
      Finset.sum_le_sum (fun i _ => hpair _)
    _ = _ := by simp [noisyPacketMass]

/-- Coefficient-l1 noise of the actual source defect, not merely pointwise noise.
The true polynomial is a theorem comparison object; no true root/profile is read. -/
theorem noisy_profile_source_coefficient_noise
    (d m : ℕ) (xs : List GaussianRat) (κ B ρ δ : ℚ) (P : Polynomial ℂ)
    (hlen : xs.length = d + 1) (hP : P.natDegree ≤ d) (hδ : 0 ≤ δ)
    (hdist : (∑ i : Fin (d + 1),
      ‖P.coeff i.val - gaussianRatComplex (xs.getD i.val gzero)‖) ≤ (δ : ℝ)) :
    let out := noisyContactProfile xs d m κ B ρ
    let F := X ^ d - P * (P.map (starRingEnd ℂ)).reflect d
    noisyCoefficientMass (boundaryReinsertionPolynomial out.source - F) ≤
      (((2 * (noisyPacketMass d xs + δ) + δ) * δ : ℚ) : ℝ) := by
  let q := dataPolynomial xs
  let E := P - q
  let Uq := noisyPacketMass d xs + δ
  have hq : q.natDegree ≤ d := noisy_data_degree xs d hlen
  have hE : E.natDegree ≤ d :=
    (Polynomial.natDegree_sub_le P q).trans (max_le hP hq)
  have he : noisyCoefficientMass E ≤ (δ : ℝ) := by
    rw [noisy_mass_fin E d hE]
    simpa only [E, Polynomial.coeff_sub, q, dataPolynomial_coeff] using hdist
  have hqm : noisyCoefficientMass q ≤ (noisyPacketMass d xs : ℝ) := noisy_data_mass xs d hlen
  have hδr : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hPm : noisyCoefficientMass P ≤ (Uq : ℝ) := by
    calc
      _ = noisyCoefficientMass (E + q) := by congr 1; dsimp [E]; ring
      _ ≤ noisyCoefficientMass E + noisyCoefficientMass q := noisy_mass_add _ _
      _ ≤ (δ : ℝ) + (noisyPacketMass d xs : ℝ) := add_le_add he hqm
      _ = _ := by dsimp [Uq]; push_cast; ring
  have hUm : 0 ≤ (Uq : ℝ) := (noisy_mass_nonneg P).trans hPm
  have hqmU : noisyCoefficientMass q ≤ (Uq : ℝ) := by
    dsimp [Uq]
    push_cast
    linarith
  have hsrc : boundaryReinsertionPolynomial (noisyContactProfile xs d m κ B ρ).source =
      X ^ d - q * (q.map (starRingEnd ℂ)).reflect d := by
    change boundaryReinsertionPolynomial (noisySourcePacket (noisySourceDefect xs d)) = _
    rw [noisy_source_packet_decode, noisy_source_defect_decode, noisy_reverse_conj_decode xs d hlen]
  change noisyCoefficientMass (boundaryReinsertionPolynomial (noisyContactProfile xs d m κ B ρ).source -
      (X ^ d - P * (P.map (starRingEnd ℂ)).reflect d)) ≤ _
  rw [hsrc]
  have hid : (X ^ d - q * (q.map (starRingEnd ℂ)).reflect d) -
      (X ^ d - P * (P.map (starRingEnd ℂ)).reflect d) =
      E * (P.map (starRingEnd ℂ)).reflect d + q * (E.map (starRingEnd ℂ)).reflect d := by
    dsimp [E]
    simp only [Polynomial.map_sub, Polynomial.reflect_sub]
    ring
  rw [hid]
  calc
    _ ≤ noisyCoefficientMass (E * (P.map (starRingEnd ℂ)).reflect d) +
        noisyCoefficientMass (q * (E.map (starRingEnd ℂ)).reflect d) := noisy_mass_add _ _
    _ ≤ noisyCoefficientMass E * noisyCoefficientMass ((P.map (starRingEnd ℂ)).reflect d) +
        noisyCoefficientMass q * noisyCoefficientMass ((E.map (starRingEnd ℂ)).reflect d) :=
      add_le_add (noisy_mass_mul _ _) (noisy_mass_mul _ _)
    _ = noisyCoefficientMass E * noisyCoefficientMass P + noisyCoefficientMass q * noisyCoefficientMass E := by
      rw [noisy_mass_reflect_star P d hP, noisy_mass_reflect_star E d hE]
    _ ≤ (δ : ℝ) * (Uq : ℝ) + (Uq : ℝ) * (δ : ℝ) :=
      add_le_add (mul_le_mul he hPm (noisy_mass_nonneg P) hδr)
        (mul_le_mul hqmU he (noisy_mass_nonneg E) hUm)
    _ ≤ _ := by dsimp [Uq]; push_cast; nlinarith [sq_nonneg (δ : ℝ)]

open Qatlib Polynomial
open scoped BigOperators

private theorem noisy_eval_data_degree (as : List GaussianRat) (N : ℕ)
    (hlen : as.length = N + 1) : (dataPolynomial as).natDegree ≤ N := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [dataPolynomial_coeff, List.getD_eq_default as gzero (by omega), complex_gzero]

private theorem noisy_packet_degree_le (a : BoundaryReinsertionPacket) (N : ℕ)
    (hlen : a.coefficients.length = N + 1) :
    (boundaryReinsertionPolynomial a).natDegree ≤ N := by
  rw [← noisy_packet_data_decode a]
  apply noisy_eval_data_degree
  simpa only [noisyPacketData, List.length_map] using hlen

private theorem noisy_projected_coeff_pair (J : Polynomial ℂ) (n k : ℕ)
    (hk : k ≤ 2 * n) :
    let R := C (1 / 2 : ℂ) * (J + (J.map (starRingEnd ℂ)).reflect (2 * n))
    R.coeff (2 * n - k) = star (R.coeff k) := by
  let R := C (1 / 2 : ℂ) * (J + (J.map (starRingEnd ℂ)).reflect (2 * n))
  have hform (i : ℕ) (hi : i ≤ 2 * n) :
      R.coeff i = (1 / 2 : ℂ) * (J.coeff i + star (J.coeff (2 * n - i))) := by
    simp only [R, Polynomial.coeff_C_mul, Polynomial.coeff_add,
      Polynomial.coeff_reflect, Polynomial.coeff_map, Polynomial.revAt_le hi,
      starRingEnd_apply]
  change R.coeff (2 * n - k) = star (R.coeff k)
  rw [hform (2 * n - k) (by omega), hform k hk]
  have hback : 2 * n - (2 * n - k) = k := by omega
  rw [hback]
  simp only [star_mul, star_add, star_star]
  norm_num
  ring

private theorem noisy_centered_coefficient (R : Polynomial ℂ) (n : ℕ)
    (hsym : ∀ k : ℕ, k ≤ 2 * n → R.coeff (2 * n - k) = star (R.coeff k))
    (j : ℤ) (hj : -(n : ℤ) ≤ j ∧ j ≤ (n : ℤ)) :
    complexLaurentCoefficient (fun i : Fin (n + 1) => R.coeff (n + i.val)) j =
      R.coeff (((n : ℤ) + j).toNat) := by
  have hlt : j.natAbs < n + 1 := by omega
  unfold complexLaurentCoefficient
  rw [dif_pos hlt]
  by_cases hjneg : j < 0
  · rw [if_pos hjneg]
    have habs : (j.natAbs : ℤ) = -j := by omega
    have hk : n + j.natAbs ≤ 2 * n := by omega
    have hi : 2 * n - (n + j.natAbs) = ((n : ℤ) + j).toNat := by omega
    change star (R.coeff (n + j.natAbs)) = _
    rw [← hsym (n + j.natAbs) hk, hi]
  · rw [if_neg hjneg]
    change R.coeff (n + j.natAbs) = _
    congr 1
    omega

private theorem noisy_centered_clear (R : Polynomial ℂ) (n : ℕ)
    (hcap : R.natDegree ≤ 2 * n)
    (hsym : ∀ k : ℕ, k ≤ 2 * n → R.coeff (2 * n - k) = star (R.coeff k))
    (z : ℂ) (hz : z ≠ 0) :
    z ^ n * complexLaurentEval (fun i : Fin (n + 1) => R.coeff (n + i.val)) z = R.eval z := by
  classical
  have hwin : Finset.Icc (-((n + 1 : ℕ) : ℤ) + 1) (((n + 1 : ℕ) : ℤ) - 1) =
      Finset.Icc (-(n : ℤ)) (n : ℤ) := by
    congr 1 <;> omega
  rw [complexLaurentEval, hwin, Finset.mul_sum,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hcap) z]
  apply Finset.sum_bij (fun j _ => ((n : ℤ) + j).toNat)
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_range]
    omega
  · intro i hi j hj hij
    simp only [Finset.mem_Icc] at hi hj
    omega
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    refine ⟨(k : ℤ) - (n : ℤ), ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      omega
    · omega
  · intro j hj
    have hj' := Finset.mem_Icc.mp hj
    rw [noisy_centered_coefficient R n hsym j hj']
    have hn : 0 ≤ (n : ℤ) + j := by omega
    have hc : (((n : ℤ) + j).toNat : ℤ) = (n : ℤ) + j := Int.toNat_of_nonneg hn
    have hp : z ^ n * z ^ j = z ^ (((n : ℤ) + j).toNat) := by
      calc
        _ = z ^ (n : ℤ) * z ^ j := by simp only [zpow_natCast]
        _ = z ^ ((n : ℤ) + j) := (zpow_add₀ hz _ _).symm
        _ = z ^ ((((n : ℤ) + j).toNat : ℕ) : ℤ) := congrArg (fun e : ℤ => z ^ e) hc.symm
        _ = _ := by simp only [zpow_natCast]
    calc
      _ = R.coeff (((n : ℤ) + j).toNat) * (z ^ n * z ^ j) := by ring
      _ = _ := by rw [hp]

private theorem noisy_shifted_projection_real (u a : ℂ) (hu : ‖u‖ = 1) :
    u⁻¹ * ((1 / 2 : ℂ) * (a + u ^ 2 * star a)) =
      (((u⁻¹ * a).re : ℝ) : ℂ) := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hsu : star u = u⁻¹ := by
    simpa only [Complex.star_def] using (Complex.inv_eq_conj hu).symm
  have hs : star (u⁻¹) = u := by rw [← hsu, star_star]
  rw [Complex.re_eq_add_conj]
  change u⁻¹ * ((1 / 2 : ℂ) * (a + u ^ 2 * star a)) =
    (u⁻¹ * a + star (u⁻¹ * a)) / 2
  rw [star_mul, hs]
  field_simp [hu0]

/-- The actual returned half-array, not a supplied Hermitian profile, has the
cleared polynomial semantics off zero and the real projection on the unit circle. -/
theorem noisy_profile_centered_evaluation (d m : ℕ) (xs : List GaussianRat) (κ B ρ : ℚ)
    (hlen : xs.length = d + 1) (hm : m ≤ d) :
    let out := noisyContactProfile xs d m κ B ρ
    let n := d - m
    let c := fun i : Fin (n + 1) => gaussianRatComplex (out.half.getD i.val gzero)
    (∀ z : ℂ, z ≠ 0 → z ^ n * complexLaurentEval c z =
      (boundaryReinsertionPolynomial out.profile).eval z) ∧
    (∀ z : ℂ, ‖z‖ = 1 → complexLaurentEval c z =
      (((((z ^ n)⁻¹ * (dataPolynomial out.phased).eval z).re) : ℝ) : ℂ)) := by
  let out := noisyContactProfile xs d m κ B ρ
  let n := d - m
  let c := fun i : Fin (n + 1) => gaussianRatComplex (out.half.getD i.val gzero)
  let J := dataPolynomial out.phased
  let R := boundaryReinsertionPolynomial out.profile
  obtain ⟨hloc, hrpos, hrval, hsrcpos, hsrclen, hsrcval, hqpos, hqlen, hqval,
    hjslen, hjsval, hprofpos, hproflen, hprofval, hhalflen, hhalf, hDC⟩ :=
      noisy_contact_profile_algebra d m xs κ B ρ hlen hm
  have hJcap : J.natDegree ≤ 2 * n := noisy_eval_data_degree out.phased (2 * n) hjslen
  have hRcap : R.natDegree ≤ 2 * n := noisy_packet_degree_le out.profile (2 * n) hproflen
  have hproj : R = C (1 / 2 : ℂ) * (J + (J.map (starRingEnd ℂ)).reflect (2 * n)) := by
    change boundaryReinsertionPolynomial out.profile = _
    rw [← hjsval] at hprofval
    exact hprofval
  have hsym : ∀ k : ℕ, k ≤ 2 * n → R.coeff (2 * n - k) = star (R.coeff k) := by
    intro k hk
    rw [hproj]
    exact noisy_projected_coeff_pair J n k hk
  have hc : c = (fun i : Fin (n + 1) => R.coeff (n + i.val)) := funext hhalf
  have hclear (z : ℂ) (hz : z ≠ 0) : z ^ n * complexLaurentEval c z = R.eval z := by
    rw [hc]
    exact noisy_centered_clear R n hRcap hsym z hz
  refine ⟨hclear, ?_⟩
  intro z hz
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hu : ‖z ^ n‖ = 1 := by simp [norm_pow, hz]
  have hevalref : ((J.map (starRingEnd ℂ)).reflect (2 * n)).eval z =
      z ^ (2 * n) * star (J.eval z) := by
    simpa only [conjRevN, starRingEnd_apply] using conjRevN_eval_circle (2 * n) J hJcap z hz
  have hreval : R.eval z = (1 / 2 : ℂ) * (J.eval z + (z ^ n) ^ 2 * star (J.eval z)) := by
    rw [hproj, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, hevalref]
    rw [show z ^ (2 * n) = (z ^ n) ^ 2 by rw [Nat.mul_comm 2 n, pow_mul]]
  have hL : complexLaurentEval c z = (z ^ n)⁻¹ * R.eval z := by
    rw [← hclear z hz0]
    field_simp [hz0]
  rw [hL, hreval]
  exact noisy_shifted_projection_real (z ^ n) (J.eval z) hu

/-- The true defect mass used by quotient displacement is derived from the same
noisy packet and full coefficient error, not supplied as an exact-norm oracle. -/
theorem noisy_original_defect_mass (d : ℕ) (xs : List GaussianRat) (δ : ℚ) (P : Polynomial ℂ)
    (hlen : xs.length = d + 1) (hP : P.natDegree ≤ d) (hδ : 0 ≤ δ)
    (hdist : (∑ i : Fin (d + 1),
      ‖P.coeff i.val - gaussianRatComplex (xs.getD i.val gzero)‖) ≤ (δ : ℝ)) :
    noisyCoefficientMass (X ^ d - P * (P.map (starRingEnd ℂ)).reflect d) ≤
      1 + ((noisyPacketMass d xs + δ : ℚ) : ℝ) ^ 2 := by
  let q := dataPolynomial xs
  let E := P - q
  let Uq := noisyPacketMass d xs + δ
  have hE : E.natDegree ≤ d :=
    (Polynomial.natDegree_sub_le P q).trans (max_le hP (noisy_data_degree xs d hlen))
  have he : noisyCoefficientMass E ≤ (δ : ℝ) := by
    rw [noisy_mass_fin E d hE]
    simpa only [E, Polynomial.coeff_sub, q, dataPolynomial_coeff] using hdist
  have hqm : noisyCoefficientMass q ≤ (noisyPacketMass d xs : ℝ) := noisy_data_mass xs d hlen
  have hPm : noisyCoefficientMass P ≤ (Uq : ℝ) := by
    calc
      _ = noisyCoefficientMass (E + q) := by congr 1; dsimp [E]; ring
      _ ≤ noisyCoefficientMass E + noisyCoefficientMass q := noisy_mass_add _ _
      _ ≤ (δ : ℝ) + (noisyPacketMass d xs : ℝ) := add_le_add he hqm
      _ = _ := by dsimp [Uq]; push_cast; ring
  have hUm : 0 ≤ (Uq : ℝ) := by
    dsimp [Uq]
    push_cast
    have hC := (noisy_mass_nonneg q).trans hqm
    have hδr : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
    linarith
  have hpow : noisyCoefficientMass (X ^ d) = 1 := by
    rw [Polynomial.X_pow_eq_monomial, noisy_mass_monomial]
    norm_num
  calc
    _ ≤ noisyCoefficientMass (X ^ d) + noisyCoefficientMass (P * (P.map (starRingEnd ℂ)).reflect d) :=
      noisy_mass_sub _ _
    _ ≤ 1 + noisyCoefficientMass P * noisyCoefficientMass ((P.map (starRingEnd ℂ)).reflect d) := by
      rw [hpow]
      exact add_le_add (le_refl _) (noisy_mass_mul _ _)
    _ = 1 + noisyCoefficientMass P ^ 2 := by rw [noisy_mass_reflect_star P d hP]; ring
    _ ≤ _ := by nlinarith [noisy_mass_nonneg P]

private theorem noisy_mass_C_mul (c : ℂ) (P : Polynomial ℂ) :
    noisyCoefficientMass (C c * P) = ‖c‖ * noisyCoefficientMass P := by
  classical
  rw [noisy_mass_range _ P.natDegree (Polynomial.natDegree_C_mul_le _ _),
    noisy_mass_range P P.natDegree (le_refl _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.coeff_C_mul, norm_mul]

/-- Phase perturbation uses the TRUE quotient as its norm base, avoiding any
additional product between source noise and contact displacement. -/
theorem noisy_phase_mass_error (Qσ Qτ : Polynomial ℂ) (σ τ : ℂ) (m : ℕ) (E T ρ : ℝ)
    (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1)
    (hE : noisyCoefficientMass (Qσ - Qτ) ≤ E) (hT : noisyCoefficientMass Qτ ≤ T)
    (hnear : ‖σ - τ‖ ≤ ρ) :
    noisyCoefficientMass (C ((-σ) ^ m) * Qσ - C ((-τ) ^ m) * Qτ) ≤ E + (m : ℝ) * ρ * T := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hnear
  have hα : ‖(-σ) ^ m‖ = 1 := by simp [norm_pow, hσ]
  have hphase : ‖(-σ) ^ m - (-τ) ^ m‖ ≤ (m : ℝ) * ρ := by
    have h := Qatlib.Concepts.UniformBqp.FiniteGateWord.finite_phase_power_difference (-σ) (-τ)
      (by simpa using hσ) (by simpa using hτ) m
    have hp : ‖(-σ) ^ m - (-τ) ^ m‖ ≤ (m : ℝ) * ‖σ - τ‖ := by
      simpa only [neg_sub_neg, norm_sub_rev] using h
    exact hp.trans (mul_le_mul_of_nonneg_left hnear (Nat.cast_nonneg _))
  have hid : C ((-σ) ^ m) * Qσ - C ((-τ) ^ m) * Qτ =
      C ((-σ) ^ m) * (Qσ - Qτ) + C ((-σ) ^ m - (-τ) ^ m) * Qτ := by
    rw [Polynomial.C_sub]
    ring
  rw [hid]
  calc
    _ ≤ noisyCoefficientMass (C ((-σ) ^ m) * (Qσ - Qτ)) +
        noisyCoefficientMass (C ((-σ) ^ m - (-τ) ^ m) * Qτ) := noisy_mass_add _ _
    _ = noisyCoefficientMass (Qσ - Qτ) + ‖(-σ) ^ m - (-τ) ^ m‖ * noisyCoefficientMass Qτ := by
      rw [noisy_mass_C_mul, noisy_mass_C_mul, hα, one_mul]
    _ ≤ _ := add_le_add hE (mul_le_mul hphase hT (noisy_mass_nonneg Qτ)
      (mul_nonneg (Nat.cast_nonneg _) hρ))

/-- Cleared Hermitian projection; this is a proof-side polynomial interpretation. -/
noncomputable def noisyProfileProjection (n : ℕ) (P : Polynomial ℂ) : Polynomial ℂ :=
  C (1 / 2) * (P + (P.map (starRingEnd ℂ)).reflect (2 * n))

theorem noisy_projection_mass_difference (n : ℕ) (P Q : Polynomial ℂ)
    (hP : P.natDegree ≤ 2 * n) (hQ : Q.natDegree ≤ 2 * n) :
    noisyCoefficientMass (noisyProfileProjection n P - noisyProfileProjection n Q) ≤
      noisyCoefficientMass (P - Q) := by
  let E := P - Q
  have hE : E.natDegree ≤ 2 * n := (Polynomial.natDegree_sub_le P Q).trans (max_le hP hQ)
  have hid : noisyProfileProjection n P - noisyProfileProjection n Q =
      C (1 / 2 : ℂ) * (E + (E.map (starRingEnd ℂ)).reflect (2 * n)) := by
    simp only [noisyProfileProjection, E, Polynomial.map_sub, Polynomial.reflect_sub]
    ring
  rw [hid, noisy_mass_C_mul]
  have h := noisy_mass_add E ((E.map (starRingEnd ℂ)).reflect (2 * n))
  rw [noisy_mass_reflect_star E (2 * n) hE] at h
  have hnorm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hnorm]
  calc
    _ ≤ (1 / 2 : ℝ) * (noisyCoefficientMass E + noisyCoefficientMass E) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by dsimp [E]; ring

/-- Centered full-coefficient mass is exactly the half-spectrum mass: DC once,
all nonzero frequencies twice. The n=0 case has the same identity. -/
theorem noisy_centered_profile_mass (R : Polynomial ℂ) (n : ℕ)
    (hcap : R.natDegree ≤ 2 * n)
    (hsym : ∀ k : ℕ, k ≤ 2 * n → R.coeff (2 * n - k) = star (R.coeff k)) :
    hermitianProfileMass (fun i : Fin (n + 1) => R.coeff (n + i.val)) = noisyCoefficientMass R := by
  classical
  have hwin : Finset.Icc (-((n + 1 : ℕ) : ℤ) + 1) (((n + 1 : ℕ) : ℤ) - 1) =
      Finset.Icc (-(n : ℤ)) (n : ℤ) := by congr 1 <;> omega
  rw [hermitian_profile_mass_window, hwin, noisy_mass_range R (2 * n) hcap]
  apply Finset.sum_bij (fun j _ => ((n : ℤ) + j).toNat)
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_range]
    omega
  · intro i hi j hj hij
    simp only [Finset.mem_Icc] at hi hj
    omega
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    refine ⟨(k : ℤ) - (n : ℤ), ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      omega
    · omega
  · intro j hj
    rw [noisy_centered_coefficient R n hsym j (Finset.mem_Icc.mp hj)]

/-- Coefficient pairing is derived by the actual projection, not an input certificate. -/
theorem noisy_projection_coefficient_symmetry (n : ℕ) (P : Polynomial ℂ) (k : ℕ)
    (hk : k ≤ 2 * n) :
    (noisyProfileProjection n P).coeff (2 * n - k) = star ((noisyProfileProjection n P).coeff k) :=
  noisy_projected_coeff_pair P n k hk

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
