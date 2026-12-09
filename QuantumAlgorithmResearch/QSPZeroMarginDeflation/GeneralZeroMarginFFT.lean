module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralFloorResidual
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralSamplingBudget
public import Qatlib.Concepts.LaurentPolys.CircleComplement
public import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT

@[expose] public section

open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! The preregistered general-complex zero-margin weak endpoint. The input is
unchanged and the entire circle is controlled by this specified four-FFT output.
Root preservation, finite bits and total machine costs are not asserted.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Matrix
open scoped Matrix.Norms.L2Operator

/-- G39: arbitrary bounded complex input, with an explicit input-dependent
square-root-tolerance sample majorant for the same actual output. -/
theorem general_zero_margin_floor_fft_residual
    (d : ℕ) (p : Fin (d + 1) → ℂ) (ε : ℝ)
    (hd : 0 < d) (hε : 0 < ε) (hε1 : ε < 1)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) :
    let M := generalFloorScale p
    ∃ k : ℕ, 1 ≤ k ∧ 2 * d < 2 ^ k ∧
      ((2 ^ k : ℕ) : ℝ) ≤ 65536 * (d : ℝ) * Real.sqrt M / Real.sqrt ε *
        (1 + Real.log (((d + 1 : ℕ) : ℝ) * M / ε)) ∧
      (generalFloorOutput p (ε / 8) k).natDegree ≤ d ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        circleResidual (generalFloorInput p) (generalFloorOutput p (ε / 8) k) z ≤ ε ∧
        ‖(circleCompletion (generalFloorInput p) (generalFloorOutput p (ε / 8) k) z)ᴴ *
          circleCompletion (generalFloorInput p) (generalFloorOutput p (ε / 8) k) z - 1‖ ≤ ε) := by
  classical
  let M := generalFloorScale p
  let η := ε / 8
  let α := ε / (8 * M)
  let τ := ε / (128 * M * (d + 1 : ℕ))
  let r := Real.exp (Real.sqrt α / (2 * (d : ℝ)))
  let C := Real.log (2 / α) + Real.pi / 2
  let Δ := 2 * (d + 1 : ℕ) * τ
  have hM2 : 2 ≤ M := general_floor_scale_two_le p
  have hM : 0 < M := by linarith
  have hdp : (0 : ℝ) < (d + 1 : ℕ) := by positivity
  have hdp1 : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast (show 1 ≤ d + 1 by omega)
  have hη : 0 < η := by dsimp only [η]; positivity
  have hη1 : η ≤ 1 := by dsimp only [η]; linarith
  have hα : 0 < α := by dsimp only [α]; positivity
  have hα1 : α ≤ 1 := by
    dsimp only [α]
    apply (div_le_one (by positivity : (0 : ℝ) < 8 * M)).mpr
    linarith
  have hgap : α ≤ η / M := by dsimp only [α, η]; exact le_of_eq (by ring)
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hτhalf : τ ≤ 1 / 2 := by
    dsimp only [τ]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 128 * M * (d + 1 : ℕ))).mpr
    have hh : 2 ≤ M * (d + 1 : ℕ) := by
      simpa using mul_le_mul hM2 hdp1 (by norm_num : (0 : ℝ) ≤ 1) hM.le
    nlinarith only [hh, hε1]
  have hΔ : 0 ≤ Δ := by dsimp only [Δ]; positivity
  have hΔeq : Δ = ε / (64 * M) := by
    dsimp only [Δ, τ]
    field_simp [hM.ne', hdp.ne']
    ring
  have hΔ1 : Δ ≤ 1 := by
    rw [hΔeq]
    apply (div_le_one (by positivity : (0 : ℝ) < 64 * M)).mpr
    linarith
  have hMΔ : M * Δ = ε / 64 := by
    rw [hΔeq]
    field_simp [hM.ne']
  have hfinal : M * Δ * (2 + Δ) + η ≤ ε := by
    rw [hMΔ]
    have hh : (ε / 64) * (2 + Δ) ≤ (ε / 64) * 3 :=
      mul_le_mul_of_nonneg_left (by linarith only [hΔ1]) (by positivity)
    dsimp only [η]
    linarith
  have hrad := profile_sqrt_radius_choice d α hd hα hα1
  change 1 < r ∧ r ≤ 2 ∧ Real.cosh ((d : ℝ) * Real.log r) ≤ 1 + α / 2 ∧
    Real.log r = Real.sqrt α / (2 * (d : ℝ)) ∧
    (r - 1)⁻¹ ≤ 2 * (d : ℝ) / Real.sqrt α at hrad
  have hr : 1 < r := hrad.1
  have hr2 : r ≤ 2 := hrad.2.1
  have hbudget : Real.cosh ((d : ℝ) * Real.log r) - 1 ≤ α / 2 := by linarith [hrad.2.2.1]
  have hsamples := general_floor_dyadic_sampling d M ε hd hM2 hε hε1
  change ∃ k : ℕ, 1 ≤ k ∧ 2 * d + 1 ≤ 2 ^ k ∧
    Nat.ceil (2 / Real.log r * Real.log (max 2 (4 * C / ((r - 1) * τ)))) ≤ 2 ^ k ∧
    ((2 ^ k : ℕ) : ℝ) ≤ 65536 * (d : ℝ) * Real.sqrt M / Real.sqrt ε *
      (1 + Real.log (((d + 1 : ℕ) : ℝ) * M / ε)) at hsamples
  obtain ⟨k, hk, hpadding, hceiling, hN⟩ := hsamples
  have hfit : 2 * d < 2 ^ k := by omega
  have heven : 2 * (2 ^ k / 2) = 2 ^ k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ]; omega
  let A := max 2 (4 * C / ((r - 1) * τ))
  have hA : 0 < A := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  have hceilingHalf : Nat.ceil (2 / Real.log r * Real.log A) ≤ 2 * (2 ^ k / 2) := by
    rw [heven]; exact hceiling
  have hpower := canonicalComplement_threshold_power r A (2 ^ k / 2) hr hA hceilingHalf
  have hlarge : 4 * C / ((r - 1) * τ) ≤ r ^ (2 ^ k / 2) := (le_max_right _ _).trans hpower
  have hcross := (div_le_iff₀ (mul_pos (sub_pos.mpr hr) hτ)).mp hlarge
  have hkernel : 4 * C / ((r - 1) * r ^ (2 ^ k / 2)) ≤ τ := by
    apply (div_le_iff₀ (mul_pos (sub_pos.mpr hr) (pow_pos (by linarith : 0 < r) _))).mpr
    nlinarith only [hcross]
  have hactual := general_floor_residual_bound d k p η α r τ hP hη hη1 hα hα1
    hgap hr hr2 hbudget hk hfit hτ.le hτhalf hkernel
  refine ⟨k, hk, hfit, hN, hactual.1, ?_⟩
  intro z hz
  obtain ⟨hres, hfilter⟩ := hactual.2 z hz
  exact ⟨hres.trans hfinal, hfilter.trans hfinal⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
