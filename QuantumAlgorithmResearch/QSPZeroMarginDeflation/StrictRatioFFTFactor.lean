module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRatioFFTModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictGramFFTOuter
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

/-! R85: finite coefficients justify the full nonzero-plane factor identity.
No circle-only equality is used as an unproved off-circle rewrite. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators ComplexOrder

private theorem literal_map_star_eval {n : ℕ} (p : Fin n → ℂ) (ζ : ℂ) :
    ((laurentCoefficientPolynomial p).map (starRingEnd ℂ)).eval ζ =
      ∑ i : Fin n, star (p i) * ζ ^ i.val := by
  simp only [laurentCoefficientPolynomial, Polynomial.map_sum, Polynomial.map_monomial,
    Polynomial.eval_finsetSum, Polynomial.eval_monomial, starRingEnd_apply]

private theorem literal_outer_product {n : ℕ} (p : Fin n → ℂ) (ζ : ℂ) (hζ : ζ ≠ 0) :
    matrixLaurent (gramOuter p) ζ = (laurentCoefficientPolynomial p).eval ζ *
      ((laurentCoefficientPolynomial p).map (starRingEnd ℂ)).eval ζ⁻¹ := by
  rw [matrixLaurent_eq_quadratic _ hζ, laurentCoefficientPolynomial_eval, literal_map_star_eval]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [gramOuter, Matrix.of_apply, _root_.zpow_neg, zpow_natCast, ← inv_pow]
  ring

private theorem finite_coefficients (d : ℕ) (R : Polynomial ℂ) (hR : R.natDegree ≤ d) :
    laurentCoefficientPolynomial (fun i : Fin (d + 1) => R.coeff i.val) = R := by
  ext n
  rw [laurentCoefficientPolynomial_coeff]
  split_ifs with hn
  · rfl
  · symm
    exact coeff_eq_zero_of_natDegree_lt (by omega)

private theorem actual_factor_identity (d : ℕ) (p : Fin (d + 1) → ℂ) (R : Polynomial ℂ)
    (hR : R.natDegree ≤ d)
    (hc : ∀ z : ℂ, ‖z‖ = 1 → gramCauchyAnnulusProfile p 0 z = ((‖R.eval z‖ ^ 2 : ℝ) : ℂ))
    (ζ : ℂ) (hζ : ζ ≠ 0) : gramCauchyAnnulusProfile p 0 ζ = gramCauchyLaurent R ζ := by
  let c := generalFloorProfile p 0
  let q : Fin (d + 1) → ℂ := fun i => R.coeff i.val
  have hq : laurentCoefficientPolynomial q = R := finite_coefficients d R hR
  have hqc : ∀ z : ℂ, ‖z‖ = 1 → complexLaurentEval c z =
      ((‖(laurentCoefficientPolynomial q).eval z‖ ^ 2 : ℝ) : ℂ) := by
    intro z hz
    rw [hq]
    exact hc z hz
  have hce : c = (fun i : Fin (d + 1) => genTrace (gramOuter q) (i.val : ℤ)) := by
    funext i
    exact (gramOuter_positive_coeff_of_circle_factor c q hqc i).symm
  change complexLaurentEval c ζ = _
  rw [hce, complexLaurentEval_genTrace _ (gramOuter_posSemidef q).isHermitian,
    literal_outer_product q ζ hζ, hq, gram_cauchy_conjugate_coeff_eval]
  unfold gramCauchyLaurent
  congr 3
  change (starRingEnd ℂ) ζ⁻¹ = ((starRingEnd ℂ) ζ)⁻¹
  exact map_inv₀ (starRingEnd ℂ) ζ

/-- R85/G487: the actual finite profile, globally away from zero. -/
theorem strict_ratio_factor_certificate :
    ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (δ : ℝ) (R : Polynomial ℂ),
  0 < d → 0 < δ → δ ≤ 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - δ) →
  strictRatioOuterSpec p R →
  (∀ ζ : ℂ, ζ ≠ 0 → gramCauchyAnnulusProfile p 0 ζ =
    R.eval ζ * (R.map (starRingEnd ℂ)).eval ζ⁻¹) ∧
  (∀ ζ ∈ gramCauchyAnnulusDomain d δ,
    R.eval ζ ≠ 0 ∧ (R.map (starRingEnd ℂ)).eval ζ⁻¹ ≠ 0) := by
  intro d p δ R hd hδ hδ1 hP hspec
  rcases hspec with ⟨hR, _hre, _him, _hn, hc, _he⟩
  have hf (ζ : ℂ) (hζ : ζ ≠ 0) : gramCauchyAnnulusProfile p 0 ζ =
      R.eval ζ * (R.map (starRingEnd ℂ)).eval ζ⁻¹ := by
    rw [actual_factor_identity d p R hR hc ζ hζ, gram_cauchy_conjugate_coeff_eval]
    unfold gramCauchyLaurent
    congr 3
    change ((starRingEnd ℂ) ζ)⁻¹ = (starRingEnd ℂ) ζ⁻¹
    exact (map_inv₀ (starRingEnd ℂ) ζ).symm
  refine ⟨hf, ?_⟩
  intro ζ hζ
  have hr := (gram_cauchy_annulus_radius_certificate d δ hd hδ hδ1).1
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le
    (inv_pos.mpr (lt_trans zero_lt_one hr)) hζ.1)
  have hM : 0 < generalFloorScale p := lt_of_lt_of_le
    (by norm_num : (0 : ℝ) < 2) (general_floor_scale_two_le p)
  have ha : 0 < δ / (2 * generalFloorScale p) := by positivity
  apply mul_ne_zero_iff.mp
  rw [← hf ζ hζ0]
  intro he
  have hh := (strict_gram_profile_bounds d p δ hd hδ hδ1 hP ζ hζ).1
  rw [he, Complex.zero_re] at hh
  linarith

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
