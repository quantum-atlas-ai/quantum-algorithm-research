import QuantumAlgorithmResearch.LCHSCommutatorScaling.InverseFilterTransport
/-!
# Inverse-Filter Duhamel Conservation Law and Quadratic-Free Linear Transport — Regression Tests

Strict consumer regression suite for `InverseFilterTransportModel.lean` and
`InverseFilterTransport.lean`:
1. Independently restated literal specifications for Proposition
   `prop:inverse-filter-duhamel-conservation-and-linear-transport` of
   `sections/general_graph_normal_form.tex` (exact Dirichlet–Euler moments and first-moment
   exponential tail bounds for `η(t)`, exact inverse-filter conservation law and
   quadratic-free linear Duhamel transport identity, and unconditional single-site Pauli
   influence and Frobenius contraction bounds in the inverse-filter frame).
2. Concrete Dirichlet–Euler moments and conservation-law subtraction consumer
   (`moments_and_conservation_consumer`).
3. Concrete single-site linear transport and full error transport consumer
   (`single_site_transport_consumer`).
4. Axiom audit on all primary theorems and regression consumers.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Tests.LCHSInverseFilterTransport

open QuantumAlgorithmResearch.LCHSCommutatorScaling.InverseFilterTransport

/-! ## 1. Independently Restated Literal Specifications -/

/-- Independently restated specification of the exact Dirichlet–Euler moments and
exponential first-moment tail bounds of the inverse-filter kernel `η(t)`
(`general_graph_normal_form.tex`, Eqs. `eq:inverse-filter-kernel-exact-moments`–`eq:inverse-filter-first-moment-tail-bound`). -/
def InverseFilterMomentsAndTailSpec : Prop :=
  (∀ (r : ℕ) (zetaVal : ℝ), 0 < zetaVal → 0 < inverseFilterMoment r zetaVal) ∧
  (∀ zeta2 : ℝ, zeta2 = Real.pi ^ 2 / 6 → inverseFilterMoment 0 zeta2 = 1) ∧
  (∀ zeta3 : ℝ, inverseFilterMoment 1 zeta3 = 7 * zeta3 / Real.pi ^ 3) ∧
  (∀ zeta4 : ℝ, zeta4 = Real.pi ^ 4 / 90 → inverseFilterMoment 2 zeta4 = 1 / 6) ∧
  (∀ T_star : ℝ, 0 < T_star →
    0 < inverseFilterFirstMomentTailBound T_star ∧
    (Real.exp (-2 * Real.pi * T_star) ≤ 1 / 2 →
      inverseFilterFirstMomentTailBound T_star ≤
        16 * (Real.pi * T_star + 1) / Real.pi ^ 3 * Real.exp (-Real.pi * T_star)))

theorem inverse_filter_moments_and_tail_spec_holds :
    InverseFilterMomentsAndTailSpec :=
  ⟨fun r _ hz => inverseFilterMoment_pos r hz,
   fun _ hz2 => inverseFilterMoment_zero hz2,
   inverseFilterMoment_one,
   fun _ hz4 => inverseFilterMoment_two hz4,
   fun _ hT =>
     ⟨inverseFilterFirstMomentTailBound_pos hT,
      fun hexp => inverseFilterFirstMomentTailBound_le_simplified hT hexp⟩⟩

/-- Independently restated specification of the exact inverse-filter conservation law
and quadratic-free linear Duhamel transport identity
(`general_graph_normal_form.tex`, Eqs. `eq:exact-inverse-filter-conservation-law`–`eq:inverse-filter-linear-duhamel-transport`). -/
def InverseFilterConservationTransportSpec : Prop :=
  (∀ invFilter_tildeH_V_tilde invFilter_Hm_Vm invFilter_tildeH_Vm
     invFilter_tildeH_deltaV invFilter_Hm_defect linearTransport_T_inv C_plus : ℝ,
    invFilter_tildeH_V_tilde = -C_plus →
    invFilter_Hm_Vm = -C_plus + invFilter_Hm_defect →
    invFilter_tildeH_deltaV = invFilter_tildeH_V_tilde - invFilter_tildeH_Vm →
    linearTransport_T_inv = invFilter_tildeH_Vm - invFilter_Hm_Vm →
    invFilter_tildeH_deltaV =
      inverseFilterCovariantErrorRHS invFilter_Hm_defect linearTransport_T_inv) ∧
  (∀ invFilter_tildeH_deltaV invFilter_Hm_defect linearTransport_T_inv
     defectNorm transportNorm : ℝ,
    invFilter_tildeH_deltaV =
      inverseFilterCovariantErrorRHS invFilter_Hm_defect linearTransport_T_inv →
    |invFilter_Hm_defect| ≤ defectNorm →
    |linearTransport_T_inv| ≤ transportNorm →
    |invFilter_tildeH_deltaV| ≤ defectNorm + transportNorm)

theorem inverse_filter_conservation_transport_spec_holds :
    InverseFilterConservationTransportSpec :=
  ⟨fun _ _ _ _ _ _ _ h1 h2 h3 h4 =>
     inverseFilter_quadratic_free_transport_identity h1 h2 h3 h4,
   fun _ _ _ _ _ heq hdef htr =>
     inverseFilter_covariant_error_norm_bound heq hdef htr⟩

/-- Independently restated specification of the unconditional single-site Pauli influence
and Frobenius contraction bounds in the inverse-filter frame
(`general_graph_normal_form.tex`, Eq. `eq:inverse-filter-single-site-and-frobenius-bounds`). -/
def InverseFilterSingleSiteTransportBoundsSpec : Prop :=
  (∀ zeta3 Delta mu2 zCovNorm sigmaSite : ℝ,
    0 ≤ zeta3 → 0 ≤ Delta → 0 ≤ zCovNorm → 0 ≤ sigmaSite →
    0 ≤ truncatedLinearTransportBound zeta3 Delta mu2 zCovNorm sigmaSite) ∧
  (∀ zeta3 Delta mu2 zCovNorm K_cov omega sigmaSite : ℝ,
    0 ≤ zeta3 → 0 ≤ Delta → 0 ≤ sigmaSite → zCovNorm ≤ K_cov * |omega| →
    truncatedLinearTransportBound zeta3 Delta mu2 zCovNorm sigmaSite ≤
      (14 * zeta3 / Real.pi ^ 3) * (Delta + 1) * Real.exp (-mu2) *
        K_cov * |omega| * sigmaSite) ∧
  (∀ errNorm defectNorm truncNorm tailNorm R_inf_norm
     zeta3 Delta mu2 zCovNorm sigmaSite T_star wNorm vNorm : ℝ,
    errNorm ≤ defectNorm + truncNorm + tailNorm →
    defectNorm ≤ R_inf_norm →
    truncNorm ≤ truncatedLinearTransportBound zeta3 Delta mu2 zCovNorm sigmaSite →
    tailNorm ≤ tailLinearTransportBound T_star wNorm vNorm →
    errNorm ≤
      fullInverseFilterTransportBound
        R_inf_norm zeta3 Delta mu2 zCovNorm sigmaSite T_star wNorm vNorm)

theorem inverse_filter_single_site_transport_bounds_spec_holds :
    InverseFilterSingleSiteTransportBoundsSpec :=
  ⟨fun _ _ _ _ _ hz hD hZ hS => truncatedLinearTransportBound_nonneg hz hD hZ hS,
   fun _ _ _ _ _ _ _ hz hD hS hcov =>
     truncatedLinearTransportBound_linear_omega_damping hz hD hS hcov,
   fun _ _ _ _ _ _ _ _ _ _ _ _ _ hsum hdef htr htail =>
     full_inverse_filter_error_transport_bound hsum hdef htr htail⟩

/-! ## 2. Concrete Dirichlet–Euler Moments and Conservation-Law Consumer -/

/-- Concrete instantiation of the exact `r = 0, 1, 2` moments of `η(t)`, first-moment
tail positivity at `T_* = 1`, and conservation-law subtraction at `C_plus = 5`,
`invFilter_Hm_defect = 1 / 4`, `linearTransport_T_inv = 1 / 2`. -/
theorem moments_and_conservation_consumer :
    inverseFilterMoment 0 (Real.pi ^ 2 / 6) = 1 ∧
    inverseFilterMoment 1 (6 / 5) = 42 / (5 * Real.pi ^ 3) ∧
    inverseFilterMoment 2 (Real.pi ^ 4 / 90) = 1 / 6 ∧
    0 < inverseFilterFirstMomentTailBound 1 ∧
    inverseFilterCovariantErrorRHS (1 / 4) (1 / 2) = -3 / 4 ∧
    |inverseFilterCovariantErrorRHS (1 / 4) (1 / 2)| ≤ (1 / 4 : ℝ) + 1 / 2 := by
  have hm0 := inverseFilterMoment_zero (zeta2 := Real.pi ^ 2 / 6) rfl
  have hm1 : inverseFilterMoment 1 (6 / 5) = 42 / (5 * Real.pi ^ 3) := by
    rw [inverseFilterMoment_one]
    ring
  have hm2 := inverseFilterMoment_two (zeta4 := Real.pi ^ 4 / 90) rfl
  have htail := inverseFilterFirstMomentTailBound_pos (T_star := 1) (by norm_num)
  have hrhs : inverseFilterCovariantErrorRHS (1 / 4) (1 / 2) = -3 / 4 := by
    norm_num [inverseFilterCovariantErrorRHS]
  have hnorm := inverseFilter_covariant_error_norm_bound
    (invFilter_tildeH_deltaV := inverseFilterCovariantErrorRHS (1 / 4) (1 / 2))
    (invFilter_Hm_defect := 1 / 4) (linearTransport_T_inv := 1 / 2)
    (defectNorm := 1 / 4) (transportNorm := 1 / 2)
    rfl (by norm_num) (by norm_num)
  exact ⟨hm0, hm1, hm2, htail, hrhs, hnorm⟩

/-! ## 3. Concrete Single-Site Linear Transport Consumer -/

/-- Concrete instantiation of `truncatedLinearTransportBound` and `tailLinearTransportBound`
at `zeta3 = 6 / 5`, `Delta = 3`, `mu2 = 1`, `zCovNorm = 2`, `sigmaSite = 4`, `T_star = 1`,
`wNorm = 3`, `vNorm = 5`. -/
theorem single_site_transport_consumer :
    0 ≤ truncatedLinearTransportBound (6 / 5) 3 1 2 4 ∧
    truncatedLinearTransportBound (6 / 5) 3 1 2 4 ≤
      truncatedLinearTransportBound (6 / 5) 3 1 3 5 ∧
    0 ≤ tailLinearTransportBound 1 3 5 ∧
    tailLinearTransportBound 1 3 5 ≤ tailLinearTransportBound 1 4 6 := by
  have h_tr_nonneg := truncatedLinearTransportBound_nonneg
    (zeta3 := 6 / 5) (Delta := 3) (mu2 := 1) (zCovNorm := 2) (sigmaSite := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_tr_mono := truncatedLinearTransportBound_mono
    (zeta3 := 6 / 5) (Delta := 3) (mu2 := 1)
    (z₁ := 2) (z₂ := 3) (s₁ := 4) (s₂ := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_tail_nonneg := tailLinearTransportBound_nonneg
    (T_star := 1) (wNorm := 3) (vNorm := 5)
    (by norm_num) (by norm_num) (by norm_num)
  have h_tail_mono := tailLinearTransportBound_mono
    (T_star := 1) (w₁ := 3) (w₂ := 4) (v₁ := 5) (v₂ := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_tr_nonneg, h_tr_mono, h_tail_nonneg, h_tail_mono⟩

/-! ## 4. Axiom Audit -/

#print axioms inverseFilterMoment_pos
#print axioms inverseFilterMoment_zero
#print axioms inverseFilterMoment_one
#print axioms inverseFilterMoment_two
#print axioms inverseFilterFirstMomentTailBound_pos
#print axioms inverseFilterFirstMomentTailBound_le_simplified
#print axioms inverseFilter_quadratic_free_transport_identity
#print axioms inverseFilter_covariant_error_norm_bound
#print axioms truncatedLinearTransportBound_nonneg
#print axioms truncatedLinearTransportBound_mono
#print axioms tailLinearTransportBound_nonneg
#print axioms tailLinearTransportBound_mono
#print axioms truncatedLinearTransportBound_linear_omega_damping
#print axioms full_inverse_filter_error_transport_bound
#print axioms inverse_filter_moments_and_tail_spec_holds
#print axioms inverse_filter_conservation_transport_spec_holds
#print axioms inverse_filter_single_site_transport_bounds_spec_holds
#print axioms moments_and_conservation_consumer
#print axioms single_site_transport_consumer

end Qatlib.Tests.LCHSInverseFilterTransport
