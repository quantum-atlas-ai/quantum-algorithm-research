module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralLaurentAlgebra
public import Mathlib.Tactic.Positivity
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentGram

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

/-! Absolute Hermitian mass is bounded by actual input coefficient products.
This bound neither reads nor assumes any unknown complementary factor.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open scoped BigOperators ComplexOrder

private theorem negative_coefficient {m : ℕ} (a : Fin (m + 1) → ℂ)
    (i : Fin (m + 1)) (hi : i.val ≠ 0) :
    complexLaurentCoefficient a (-(i.val : ℤ)) = star (a i) := by
  simp only [complexLaurentCoefficient, Int.natAbs_neg, Int.natAbs_natCast,
    dif_pos i.isLt]
  rw [if_pos (by omega : -(i.val : ℤ) < 0)]

/-- Absolute mass is the norm sum over the actual integer coefficient window. -/
theorem hermitian_profile_mass_window {m : ℕ} (a : Fin (m + 1) → ℂ) :
    hermitianProfileMass a = ∑ j ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ) + 1) (((m + 1 : ℕ) : ℤ) - 1),
      ‖complexLaurentCoefficient a j‖ := by
  classical
  have he := congrArg Complex.re (sum_laurent_window (n := m + 1)
    (fun j => ((‖complexLaurentCoefficient a j‖ : ℝ) : ℂ)))
  simp only [Complex.re_sum, apply_ite, Complex.add_re, Complex.ofReal_re] at he
  rw [he]
  unfold hermitianProfileMass
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi
    subst i; simp [complexLaurentCoefficient]
  · rw [if_neg hi, if_neg hi, complexLaurentCoefficient_nat,
      negative_coefficient a i hi, norm_star]
    ring

/-- Each matrix entry is counted once across generalized trace diagonals. -/
theorem hermitian_gram_mass_le_square {m : ℕ} (p : Fin (m + 1) → ℂ) :
    hermitianProfileMass (fun i : Fin (m + 1) => genTrace (gramOuter p) (i.val : ℤ)) ≤
      (∑ i, ‖p i‖) ^ 2 := by
  classical
  let W : Finset ℤ := Finset.Icc (-((m + 1 : ℕ) : ℤ) + 1) (((m + 1 : ℕ) : ℤ) - 1)
  have hcoeff (j : ℤ) :
      complexLaurentCoefficient (fun i : Fin (m + 1) => genTrace (gramOuter p) (i.val : ℤ)) j =
        genTrace (gramOuter p) j :=
    (genTrace_eq_complexLaurentCoefficient_of_positive _ _
      (gramOuter_posSemidef p).isHermitian (fun _ => rfl) j).symm
  have hdiag (j : ℤ) : ‖genTrace (gramOuter p) j‖ ≤
      ∑ i : Fin (m + 1), ∑ l : Fin (m + 1),
        if (l.val : ℤ) - i.val = j then ‖p i‖ * ‖p l‖ else 0 := by
    unfold genTrace
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro l _
    by_cases h : (l.val : ℤ) - i.val = j
    · simp [h, gramOuter]
    · simp [h]
  calc
    _ = ∑ j ∈ W, ‖genTrace (gramOuter p) j‖ := by
      rw [hermitian_profile_mass_window]
      simp_rw [hcoeff]
      rfl
    _ ≤ ∑ j ∈ W, ∑ i : Fin (m + 1), ∑ l : Fin (m + 1),
        if (l.val : ℤ) - i.val = j then ‖p i‖ * ‖p l‖ else 0 :=
      Finset.sum_le_sum (fun j _ => hdiag j)
    _ = ∑ i : Fin (m + 1), ∑ l : Fin (m + 1), ‖p i‖ * ‖p l‖ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      have hmem : (l.val : ℤ) - i.val ∈ W := by
        dsimp [W]
        have hi := i.isLt; have hl := l.isLt
        simp only [Finset.mem_Icc]
        omega
      simp [hmem, eq_comm]
    _ = (∑ i, ‖p i‖) ^ 2 := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      ring

/-- The normalized input-derived floor has absolute mass at most one. -/
theorem general_floor_profile_mass {d : ℕ} (p : Fin (d + 1) → ℂ) (η : ℝ)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    hermitianProfileMass (generalFloorProfile p η) ≤ 1 := by
  classical
  let S := ∑ i, (|(p i).re| + |(p i).im|)
  let M := generalFloorScale p
  have hM : 0 < M := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (general_floor_scale_two_le p)
  have hsum : (∑ i, ‖p i‖) ≤ S :=
    Finset.sum_le_sum (fun i _ => Complex.norm_le_abs_re_add_abs_im (p i))
  have hsum0 : 0 ≤ ∑ i, ‖p i‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hsquare : (∑ i, ‖p i‖) ^ 2 ≤ S ^ 2 := by nlinarith
  have hgram := (hermitian_gram_mass_le_square p).trans hsquare
  let b : Fin (d + 1) → ℂ := fun i => genTrace (gramOuter p) (i.val : ℤ)
  have hraw : (∑ i : Fin (d + 1), if i.val = 0 then
      ‖(1 + η : ℂ) - b i‖ else 2 * ‖b i‖) ≤ M := by
    have hcentral : (∑ i : Fin (d + 1), if i.val = 0 then (1 + η) else 0) = 1 + η := by
      simp only [Fin.val_eq_zero_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hterm (i : Fin (d + 1)) : (if i.val = 0 then ‖(1 + η : ℂ) - b i‖ else 2 * ‖b i‖) ≤
        (if i.val = 0 then 1 + η else 0) + (if i.val = 0 then ‖b i‖ else 2 * ‖b i‖) := by
      by_cases hi : i.val = 0
      · simp only [hi, if_true]
        have hh := norm_sub_le (1 + η : ℂ) (b i)
        have hc : ‖(1 + η : ℂ)‖ = 1 + η := by
          rw [show (1 + η : ℂ) = ((1 + η : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        rwa [hc] at hh
      · simp [hi]
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
    rw [Finset.sum_add_distrib, hcentral] at hh
    change _ ≤ 1 + η + hermitianProfileMass b at hh
    have hg : hermitianProfileMass b ≤ S ^ 2 := hgram
    change _ ≤ 2 + S ^ 2
    exact hh.trans (by linarith)
  have hmass : hermitianProfileMass (generalFloorProfile p η) =
      (∑ i : Fin (d + 1), if i.val = 0 then ‖(1 + η : ℂ) - b i‖ else 2 * ‖b i‖) / M := by
    change (∑ i : Fin (d + 1), if i.val = 0 then
      ‖((if i.val = 0 then (1 + η : ℂ) else 0) - b i) / (M : ℂ)‖ else
      2 * ‖((if i.val = 0 then (1 + η : ℂ) else 0) - b i) / (M : ℂ)‖) = _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    have hmnorm : ‖(M : ℂ)‖ = M := by rw [Complex.norm_real, Real.norm_of_nonneg hM.le]
    by_cases hi : i.val = 0
    · simp only [hi, if_true, norm_div, hmnorm]
    · simp only [hi, if_false, zero_sub, norm_div, norm_neg, hmnorm]
      ring
  rw [hmass]
  exact (div_le_one hM).mpr hraw

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
