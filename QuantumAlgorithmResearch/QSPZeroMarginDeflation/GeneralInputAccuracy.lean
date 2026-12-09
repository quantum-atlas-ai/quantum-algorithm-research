module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralZeroMarginFFT
public import Qatlib.Concepts.LaurentPolys.CircleComplement
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
public import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT

@[expose] public section

open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! Input representation error for the same four-FFT floor producer.
The runtime reads only q. A compatible true input p is a specification object;
the selected grid precedes all such p in the endpoint quantifiers.
This bridge does not claim finite-bit FFT or transcendental implementations.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- Coefficient ℓ1 distance bounds the actual whole-circle evaluation error. -/
theorem general_input_circle_error (d : ℕ) (p q : Fin (d + 1) → ℂ)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(generalFloorInput p).eval z - (generalFloorInput q).eval z‖ ≤
      ∑ i, ‖p i - q i‖ := by
  classical
  simp only [generalFloorInput, laurentCoefficientPolynomial_eval]
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin (d + 1), ‖p i * z ^ i.val - q i * z ^ i.val‖ := norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← sub_mul, norm_mul, norm_pow, hz, one_pow, mul_one]

/-- Reading the first d+1 coefficients loses nothing when the degree fits. -/
theorem general_floor_input_of_coefficients (d : ℕ) (Q : Polynomial ℂ)
    (hQ : Q.natDegree ≤ d) :
    generalFloorInput (fun i : Fin (d + 1) => Q.coeff i.val) = Q := by
  classical
  ext n
  rw [generalFloorInput, laurentCoefficientPolynomial_coeff]
  by_cases hn : n < d + 1
  · simp only [dif_pos hn]
  · rw [dif_neg hn, coeff_eq_zero_of_natDegree_lt (by omega)]

/-- Squared-modulus input error has room for an outward-rounded sample. -/
theorem general_input_squared_error (d : ℕ) (p q : Fin (d + 1) → ℂ) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1)
    (hdist : (∑ i, ‖p i - q i‖) ≤ ε / 64) :
    ∀ z : ℂ, ‖z‖ = 1 →
      |‖(generalFloorInput q).eval z‖ ^ 2 - ‖(generalFloorInput p).eval z‖ ^ 2| ≤ ε / 8 := by
  intro z hz
  have he := (general_input_circle_error d p q z hz).trans hdist
  have hs := squared_norm_error_of_norm_error
    ((generalFloorInput p).eval z) ((generalFloorInput q).eval z)
    1 (ε / 64) (by positivity) (hP z hz) he
  have hδ : ε / 64 ≤ 1 := by linarith
  have hδ0 : 0 ≤ ε / 64 := by positivity
  nlinarith

/-- The output is unchanged while the benchmark input is transported. -/
theorem circle_residual_input_transport (P Q R : Polynomial ℂ) (z : ℂ) :
    circleResidual P R z ≤ circleResidual Q R z + |‖Q.eval z‖ ^ 2 - ‖P.eval z‖ ^ 2| := by
  unfold circleResidual
  rw [show ‖P.eval z‖ ^ 2 + ‖R.eval z‖ ^ 2 - 1 =
    (‖Q.eval z‖ ^ 2 + ‖R.eval z‖ ^ 2 - 1) + (‖P.eval z‖ ^ 2 - ‖Q.eval z‖ ^ 2) by ring]
  calc
    _ ≤ |‖Q.eval z‖ ^ 2 + ‖R.eval z‖ ^ 2 - 1| +
        |‖P.eval z‖ ^ 2 - ‖Q.eval z‖ ^ 2| := abs_add_le _ _
    _ = _ := by rw [abs_sub_comm (‖P.eval z‖ ^ 2) (‖Q.eval z‖ ^ 2)]

/-- The benchmark input is unchanged while the output is transported. -/
theorem circle_residual_output_transport (P Q R : Polynomial ℂ) (z : ℂ) :
    circleResidual P R z ≤ circleResidual P Q z + |‖Q.eval z‖ ^ 2 - ‖R.eval z‖ ^ 2| := by
  simpa only [circleResidual, add_comm] using circle_residual_input_transport R Q P z

/-- A small residual bounds the output even at saturated or zero inputs. -/
theorem circle_residual_output_norm_le_two (P Q : Polynomial ℂ) (z : ℂ) (ε : ℝ)
    (hε1 : ε < 1) (hres : circleResidual P Q z ≤ ε / 2) : ‖Q.eval z‖ ≤ 2 := by
  have hh := (abs_le.mp hres).2
  change ‖P.eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 - 1 ≤ ε / 2 at hh
  nlinarith [sq_nonneg ‖P.eval z‖, norm_nonneg (Q.eval z)]

/-- A final coefficient perturbation fits the reserved half-tolerance.
This kernel's approximation premise is discharged by the literal dyadic
rounding in G44, not supplied to that endpoint by its caller. -/
theorem general_output_rounding_residual (d : ℕ) (P Q : Polynomial ℂ)
    (r : Fin (d + 1) → ℂ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hQ : Q.natDegree ≤ d)
    (hres : ∀ z : ℂ, ‖z‖ = 1 → circleResidual P Q z ≤ ε / 2)
    (hdist : (∑ i : Fin (d + 1), ‖Q.coeff i.val - r i‖) ≤ ε / 64) :
    ∀ z : ℂ, ‖z‖ = 1 →
      circleResidual P (generalFloorInput r) z ≤ ε ∧
      ‖(circleCompletion P (generalFloorInput r) z)ᴴ *
        circleCompletion P (generalFloorInput r) z - 1‖ ≤ ε := by
  intro z hz
  have he := (general_input_circle_error d (fun i => Q.coeff i.val) r z hz).trans hdist
  rw [general_floor_input_of_coefficients d Q hQ] at he
  have hnorm := circle_residual_output_norm_le_two P Q z ε hε1 (hres z hz)
  have hs := squared_norm_error_of_norm_error (Q.eval z) ((generalFloorInput r).eval z)
    2 (ε / 64) (by positivity) hnorm he
  have hs' : |‖Q.eval z‖ ^ 2 - ‖(generalFloorInput r).eval z‖ ^ 2| ≤ ε / 2 := by
    rw [abs_sub_comm]
    have hεsq : ε * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right hε1.le hε.le
    nlinarith
  have hfinal : circleResidual P (generalFloorInput r) z ≤ ε := by
    calc
      _ ≤ circleResidual P Q z + |‖Q.eval z‖ ^ 2 - ‖(generalFloorInput r).eval z‖ ^ 2| :=
        circle_residual_output_transport P Q _ z
      _ ≤ ε / 2 + ε / 2 := add_le_add (hres z hz) hs'
      _ = ε := by ring
  exact ⟨hfinal, (circleCompletion_unitarity_defect_eq_residual _ _ _).trans_le hfinal⟩

/-- Explicit analytic budgets imply the original-input residual of this output.
This internal kernel accepts a lower bound on the actual profile circle.
The robust endpoint below derives it from the input representation promise. -/
theorem general_floor_residual_of_circle_gap
    (d k : ℕ) (p : Fin (d + 1) → ℂ) (η α r τ : ℝ)
    (hη : 0 < η) (hη1 : η ≤ 1) (hα : 0 < α) (hα1 : α ≤ 1)
    (hcircle : ∀ z : ℂ, ‖z‖ = 1 →
      α ≤ (complexLaurentEval (generalFloorProfile p η) z).re)
    (hr : 1 < r) (hr2 : r ≤ 2)
    (hbudget : Real.cosh ((d : ℝ) * Real.log r) - 1 ≤ α / 2)
    (hk : 1 ≤ k) (hfit : 2 * d < 2 ^ k) (hτ : 0 ≤ τ) (hτhalf : τ ≤ 1 / 2)
    (hthreshold : 4 * (Real.log (2 / α) + Real.pi / 2) /
      ((r - 1) * r ^ (2 ^ k / 2)) ≤ τ) :
    let M := generalFloorScale p
    let Δ := 2 * (d + 1 : ℕ) * τ
    (generalFloorOutput p η k).natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (generalFloorInput p) (generalFloorOutput p η k) z ≤ M * Δ * (2 + Δ) + η ∧
      ‖(circleCompletion (generalFloorInput p) (generalFloorOutput p η k) z)ᴴ *
        circleCompletion (generalFloorInput p) (generalFloorOutput p η k) z - 1‖ ≤ M * Δ * (2 + Δ) + η) := by
  classical
  let M := generalFloorScale p
  let Δ := 2 * (d + 1 : ℕ) * τ
  let a := generalFloorProfile p η
  have hM : 0 < M := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (general_floor_scale_two_le p)
  have ha0 : (a 0).im = 0 := general_floor_profile_dc_real p η
  have hmass : hermitianProfileMass a ≤ 1 := general_floor_profile_mass p η hη.le hη1
  obtain ⟨_R, _hd, _hre, _him, _hn, _hc, _herr, _hout, hactual⟩ :=
    hermitian_profile_fft_accuracy d k a α r τ ha0 hα hα1 hr hr2 hmass hcircle
      hbudget hk hfit hτ hτhalf hthreshold
  have hpadding : d + 1 ≤ 2 ^ k := by omega
  have hout := general_floor_output_correct d k p η hpadding
  have hqnorm (z : ℂ) : ‖(generalFloorOutput p η k).eval z‖ ^ 2 =
      M * ‖(hermitianProfileFFTOutput a k).eval z‖ ^ 2 := by
    rw [hout, eval_mul, eval_C, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hM.le]
  refine ⟨(general_floor_run_cost d k p η).2.2.2.2, ?_⟩
  intro z hz
  have hprofile : M * (complexLaurentEval a z).re = 1 + η - ‖(generalFloorInput p).eval z‖ ^ 2 := by
    rw [general_floor_profile_circle p η z hz, Complex.ofReal_re]
    exact mul_div_cancel₀ _ hM.ne'
  have he := (hactual z hz).2
  change |‖(hermitianProfileFFTOutput a k).eval z‖ ^ 2 - (complexLaurentEval a z).re| ≤ Δ * (2 + Δ) at he
  have hid : circleResidual (generalFloorInput p) (generalFloorOutput p η k) z =
      |M * (‖(hermitianProfileFFTOutput a k).eval z‖ ^ 2 - (complexLaurentEval a z).re) + η| := by
    unfold circleResidual
    rw [hqnorm]
    congr 1
    nlinarith [hprofile]
  have hb : circleResidual (generalFloorInput p) (generalFloorOutput p η k) z ≤
      M * Δ * (2 + Δ) + η := by
    rw [hid]
    calc
      _ ≤ |M * (‖(hermitianProfileFFTOutput a k).eval z‖ ^ 2 - (complexLaurentEval a z).re)| + |η| := abs_add_le _ _
      _ = M * |‖(hermitianProfileFFTOutput a k).eval z‖ ^ 2 - (complexLaurentEval a z).re| + η := by
        rw [abs_mul, abs_of_nonneg hM.le, abs_of_nonneg hη.le]
      _ ≤ M * (Δ * (2 + Δ)) + η := add_le_add (mul_le_mul_of_nonneg_left he hM.le) (le_refl η)
      _ = _ := by ring
  exact ⟨hb, (circleCompletion_unitarity_defect_eq_residual _ _ _).trans_le hb⟩


/-- G42: choose the grid from q, then uniformly control every bounded true
input whose coefficient ℓ1 distance to q is at most ε/64. -/
theorem general_floor_fft_input_robust
    (d : ℕ) (q : Fin (d + 1) → ℂ) (ε : ℝ)
    (hd : 0 < d) (hε : 0 < ε) (hε1 : ε < 1) :
    let M := generalFloorScale q
    ∃ k : ℕ, 1 ≤ k ∧ 2 * d < 2 ^ k ∧
      ((2 ^ k : ℕ) : ℝ) ≤ 65536 * (d : ℝ) * Real.sqrt M / Real.sqrt ε *
        (1 + Real.log (((d + 1 : ℕ) : ℝ) * M / ε)) ∧
      (generalFloorOutput q (ε / 4) k).natDegree ≤ d ∧
      (∀ p : Fin (d + 1) → ℂ,
        (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
        (∑ i, ‖p i - q i‖) ≤ ε / 64 →
        ∀ z : ℂ, ‖z‖ = 1 →
        circleResidual (generalFloorInput p) (generalFloorOutput q (ε / 4) k) z ≤ ε ∧
        ‖(circleCompletion (generalFloorInput p) (generalFloorOutput q (ε / 4) k) z)ᴴ *
          circleCompletion (generalFloorInput p) (generalFloorOutput q (ε / 4) k) z - 1‖ ≤ ε) := by
  classical
  let M := generalFloorScale q
  let η := ε / 4
  let α := ε / (8 * M)
  let τ := ε / (128 * M * (d + 1 : ℕ))
  let r := Real.exp (Real.sqrt α / (2 * (d : ℝ)))
  let C := Real.log (2 / α) + Real.pi / 2
  let Δ := 2 * (d + 1 : ℕ) * τ
  have hM2 : 2 ≤ M := general_floor_scale_two_le q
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
  have hfinal : M * Δ * (2 + Δ) + η ≤ ε / 2 := by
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
  refine ⟨k, hk, hfit, hN, (general_floor_run_cost d k q η).2.2.2.2, ?_⟩
  intro p hP hdist z hz
  have hsquared := general_input_squared_error d p q ε hε hε1 hP hdist
  have hcircle : ∀ w : ℂ, ‖w‖ = 1 →
      α ≤ (complexLaurentEval (generalFloorProfile q η) w).re := by
    intro w hw
    rw [general_floor_profile_circle q η w hw, Complex.ofReal_re]
    apply (le_div_iff₀ hM).mpr
    have herr := (abs_le.mp (hsquared w hw)).2
    have hpn := hP w hw
    have hp0 := norm_nonneg ((generalFloorInput p).eval w)
    have hpsq : ‖(generalFloorInput p).eval w‖ ^ 2 ≤ 1 := by nlinarith
    have hαM : α * M = ε / 8 := by
      dsimp only [α]
      field_simp [hM.ne']
    rw [hαM]
    dsimp only [η]
    linarith
  have hactual := general_floor_residual_of_circle_gap d k q η α r τ
    hη hη1 hα hα1 hcircle hr hr2 hbudget hk hfit hτ.le hτhalf hkernel
  have hqres := (hactual.2 z hz).1
  have hres : circleResidual (generalFloorInput p) (generalFloorOutput q η k) z ≤ ε := by
    calc
      _ ≤ circleResidual (generalFloorInput q) (generalFloorOutput q η k) z +
          |‖(generalFloorInput q).eval z‖ ^ 2 - ‖(generalFloorInput p).eval z‖ ^ 2| :=
        circle_residual_input_transport _ _ _ z
      _ ≤ (M * Δ * (2 + Δ) + η) + ε / 8 := add_le_add hqres (hsquared z hz)
      _ ≤ ε := by linarith
  exact ⟨hres, (circleCompletion_unitarity_defect_eq_residual _ _ _).trans_le hres⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
