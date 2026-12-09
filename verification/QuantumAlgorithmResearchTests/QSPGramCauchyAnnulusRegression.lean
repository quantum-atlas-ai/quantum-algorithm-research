import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyAnnulus
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
set_option autoImplicit false
namespace Qatlib.Tests.QSPGramCauchyAnnulusRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

-- Independent complete literal G401.
example :
  ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (η : ℝ) (ζ : ℂ), ζ ≠ 0 →
  gramCauchyAnnulusProfile p η ζ =
    ((1 + (η : ℂ)) - gramCauchyLaurent (generalFloorInput p) ζ) / (generalFloorScale p : ℂ) :=
  gram_cauchy_annulus_profile_eq_actual
#print axioms gram_cauchy_annulus_profile_eq_actual

-- Independent complete literal G402.
example :
  ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (η : ℝ) (z : ℂ) (t : ℝ),
  0 < d → 0 < η → η ≤ 1 →
  (∀ u : ℂ, ‖u‖ = 1 → ‖(generalFloorInput p).eval u‖ ≤ 1) → ‖z‖ = 1 →
  |t| ≤ gramCauchyAnnulusWidth d η →
  |(gramCauchyCoordinate (generalFloorInput p) z (t : ℂ)).re -
    (gramCauchyCoordinate (generalFloorInput p) z 0).re| ≤ η / 2 ∧
  η / 2 ≤ ((1 + (η : ℂ)) - gramCauchyCoordinate (generalFloorInput p) z (t : ℂ)).re :=
  gram_cauchy_annulus_radial_budget
#print axioms gram_cauchy_annulus_radial_budget

-- Independent complete literal G403.
example :
  ∀ (d : ℕ) (η : ℝ), 0 < d → 0 < η → η ≤ 1 →
  1 < gramCauchyAnnulusRadius d η ∧ gramCauchyAnnulusRadius d η ≤ 2 ∧
  Real.log (gramCauchyAnnulusRadius d η) = gramCauchyAnnulusWidth d η ∧
  (gramCauchyAnnulusRadius d η - 1)⁻¹ ≤ 4 * (d : ℝ) / Real.sqrt η :=
  gram_cauchy_annulus_radius_certificate
#print axioms gram_cauchy_annulus_radius_certificate

-- Independent complete literal G404.
example :
  ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (η : ℝ),
  0 < d → 0 < η → η ≤ 1 →
  (∀ u : ℂ, ‖u‖ = 1 → ‖(generalFloorInput p).eval u‖ ≤ 1) →
  ∀ ζ ∈ gramCauchyAnnulusDomain d η,
    η / (2 * generalFloorScale p) ≤ (gramCauchyAnnulusProfile p η ζ).re ∧
    ‖gramCauchyAnnulusProfile p η ζ‖ ≤ (η / (2 * generalFloorScale p))⁻¹ :=
  gram_cauchy_annulus_profile_bounds
#print axioms gram_cauchy_annulus_profile_bounds

-- Independent complete literal G405.
example :
  ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (η : ℝ),
  0 < d → 0 < η → η ≤ 1 →
  (∀ u : ℂ, ‖u‖ = 1 → ‖(generalFloorInput p).eval u‖ ≤ 1) →
  AnalyticOnNhd ℂ (fun ζ => Complex.log (gramCauchyAnnulusProfile p η ζ)) (gramCauchyAnnulusDomain d η) ∧
  (∀ ζ ∈ gramCauchyAnnulusDomain d η,
    ‖Complex.log (gramCauchyAnnulusProfile p η ζ)‖ ≤ gramCauchyAnnulusLogBound p η) :=
  gram_cauchy_annulus_log_certificate
#print axioms gram_cauchy_annulus_log_certificate

-- Independent complete literal G406.
example :
  ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (η : ℝ),
  0 < d → 0 < η → η ≤ 1 →
  (∀ u : ℂ, ‖u‖ = 1 → ‖(generalFloorInput p).eval u‖ ≤ 1) →
  (∀ n : ℤ, ‖gramCauchyAnnulusFourier p η n‖ ≤
    gramCauchyAnnulusLogBound p η / gramCauchyAnnulusRadius d η ^ n.natAbs) ∧
  Summable (fun n : ℤ => ‖gramCauchyAnnulusFourier p η n‖) ∧
  (∀ θ : AddCircle (2 * Real.pi),
    HasSum (fun n : ℤ => gramCauchyAnnulusFourier p η n * fourier n θ)
      (Complex.log (gramCauchyAnnulusProfile p η (θ.toCircle : ℂ)))) :=
  gram_cauchy_annulus_fourier_certificate
#print axioms gram_cauchy_annulus_fourier_certificate

-- The total model has no claimed positive width when d=0.
example (η : ℝ) : gramCauchyAnnulusRadius 0 η = 1 := by
  simp [gramCauchyAnnulusRadius, gramCauchyAnnulusWidth]
example (d : ℕ) (η : ℝ) : (0 : ℂ) ∉ gramCauchyAnnulusDomain d η := by
  intro h
  have hr : 0 < gramCauchyAnnulusRadius d η := Real.exp_pos _
  have hl : (gramCauchyAnnulusRadius d η)⁻¹ ≤ 0 := by simpa only [norm_zero] using h.1
  exact (not_le_of_gt (inv_pos.mpr hr)) hl

private theorem upper_boundary_mem (d : ℕ) (η : ℝ) (hd : 0 < d) (hη : 0 < η) (hη1 : η ≤ 1) :
    ((gramCauchyAnnulusRadius d η : ℝ) : ℂ) ∈ gramCauchyAnnulusDomain d η := by
  have hr := (gram_cauchy_annulus_radius_certificate d η hd hη hη1).1
  have hr0 : 0 < gramCauchyAnnulusRadius d η := lt_trans zero_lt_one hr
  change (gramCauchyAnnulusRadius d η)⁻¹ ≤ ‖((gramCauchyAnnulusRadius d η : ℝ) : ℂ)‖ ∧
    ‖((gramCauchyAnnulusRadius d η : ℝ) : ℂ)‖ ≤ gramCauchyAnnulusRadius d η
  rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  exact ⟨(inv_le_one_of_one_le₀ hr.le).trans hr.le, le_rfl⟩
private theorem lower_boundary_mem (d : ℕ) (η : ℝ) (hd : 0 < d) (hη : 0 < η) (hη1 : η ≤ 1) :
    (((gramCauchyAnnulusRadius d η)⁻¹ : ℝ) : ℂ) ∈ gramCauchyAnnulusDomain d η := by
  have hr := (gram_cauchy_annulus_radius_certificate d η hd hη hη1).1
  have hr0 : 0 < gramCauchyAnnulusRadius d η := lt_trans zero_lt_one hr
  change (gramCauchyAnnulusRadius d η)⁻¹ ≤ ‖(((gramCauchyAnnulusRadius d η)⁻¹ : ℝ) : ℂ)‖ ∧
    ‖(((gramCauchyAnnulusRadius d η)⁻¹ : ℝ) : ℂ)‖ ≤ gramCauchyAnnulusRadius d η
  rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]
  exact ⟨le_rfl, (inv_le_one_of_one_le₀ hr.le).trans hr.le⟩

-- Both actual boundary circles have neighborhood principal-log analyticity.
example (d : ℕ) (p : Fin (d + 1) → ℂ) (η : ℝ) (hd : 0 < d) (hη : 0 < η) (hη1 : η ≤ 1)
    (hP : ∀ u : ℂ, ‖u‖ = 1 → ‖(generalFloorInput p).eval u‖ ≤ 1) :
    AnalyticAt ℂ (fun ζ => Complex.log (gramCauchyAnnulusProfile p η ζ))
      ((gramCauchyAnnulusRadius d η : ℝ) : ℂ) :=
  (gram_cauchy_annulus_log_certificate d p η hd hη hη1 hP).1 _ (upper_boundary_mem d η hd hη hη1)
example (d : ℕ) (p : Fin (d + 1) → ℂ) (η : ℝ) (hd : 0 < d) (hη : 0 < η) (hη1 : η ≤ 1)
    (hP : ∀ u : ℂ, ‖u‖ = 1 → ‖(generalFloorInput p).eval u‖ ≤ 1) :
    AnalyticAt ℂ (fun ζ => Complex.log (gramCauchyAnnulusProfile p η ζ))
      (((gramCauchyAnnulusRadius d η)⁻¹ : ℝ) : ℂ) :=
  (gram_cauchy_annulus_log_certificate d p η hd hη hη1 hP).1 _ (lower_boundary_mem d η hd hη hη1)

-- A real monomial makes the missing-zero-domain extension provably false.
private def monomialInput : Fin 2 → ℂ := fun i => if i.val = 1 then 1 else 0
private theorem monomial_at_zero : gramCauchyAnnulusProfile monomialInput 1 0 = (1 / 3 : ℂ) := by
  change complexLaurentEval (generalFloorProfile monomialInput 1) 0 = _
  rw [complex_laurent_pair_eval]
  norm_num [generalFloorProfile, generalFloorScale, monomialInput, genTrace, gramOuter,
    Matrix.of_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
example : gramCauchyAnnulusProfile monomialInput 1 0 ≠
    ((1 + (1 : ℂ)) - gramCauchyLaurent (generalFloorInput monomialInput) 0) /
      (generalFloorScale monomialInput : ℂ) := by
  rw [monomial_at_zero]
  norm_num [gramCauchyLaurent, generalFloorInput, laurentCoefficientPolynomial,
    generalFloorScale, monomialInput, Fin.sum_univ_succ, Fin.sum_univ_zero]

-- The actual off-circle profile is complex, not a substituted real norm-square.
private noncomputable def phaseInput : Fin 2 → ℂ :=
  fun i => if i.val = 0 then (1 / 2 : ℂ) else Complex.I / 2
private theorem phase_at_two :
    gramCauchyAnnulusProfile phaseInput 1 2 = (1 / 2 : ℂ) - Complex.I / 8 := by
  change complexLaurentEval (generalFloorProfile phaseInput 1) 2 = _
  rw [complex_laurent_pair_eval]
  norm_num [generalFloorProfile, generalFloorScale, phaseInput, genTrace, gramOuter,
    Matrix.of_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, map_ofNat, Complex.ext_iff]
example : (gramCauchyAnnulusProfile phaseInput 1 2).im = -(1 / 8 : ℝ) := by
  rw [phase_at_two]
  norm_num
end Qatlib.Tests.QSPGramCauchyAnnulusRegression
