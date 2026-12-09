import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyLinearShape
import Mathlib.Algebra.Polynomial.FieldDivision
set_option backward.isDefEq.respectTransparency false
/-! Exact multiplicity in the original rational source, not a canonical factor. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- Full G4: every actually returned coordinate is exactly a double source root. -/
theorem boundary_cayley_linear_contact_multiplicity_certificate :
    ∀ (p : BoundaryCayleyInput) (r : BoundaryCayleyContactResult),
      boundaryCayleyContactRun p = some r →
        (boundaryCayleyRatSourcePolynomial p).rootMultiplicity r.coordinate = 2 := by
  intro p r hrun
  obtain ⟨a,b,_,hC,hb,hg,hr⟩ := boundary_cayley_linear_contact_extract p r hrun
  obtain ⟨_,_,_,hroot,hder,_,_,_⟩ :=
    boundary_cayley_rat_contact_soundness_certificate p r hrun
  have hcoeff : (boundaryCayleyRatSourcePolynomial p).coeff 4 =
      ((boundaryCayleyDefect p).c4 : ℚ) := by
    rw [boundaryCayleyRatSourcePolynomial, boundary_cayley_rat_polynomial_coeff]
    rfl
  have hT : boundaryCayleyRatSourcePolynomial p ≠ 0 := by
    intro hz
    have hc : ((boundaryCayleyDefect p).c4 : ℚ) = 0 := by
      rw [← hcoeff, hz, coeff_zero]
    have hc' : (boundaryCayleyDefect p).c4 = 0 := by exact_mod_cast hc
    omega
  have hlower : 1 < (boundaryCayleyRatSourcePolynomial p).rootMultiplicity r.coordinate :=
    (one_lt_rootMultiplicity_iff_isRoot hT).mpr ⟨hroot,hder⟩
  have hupper : (boundaryCayleyRatSourcePolynomial p).rootMultiplicity r.coordinate < 3 := by
    by_contra hn
    have hcub : (X - C r.coordinate)^3 ∣ boundaryCayleyRatSourcePolynomial p :=
      (le_rootMultiplicity_iff hT).mp (by omega)
    have hsqT : (X - C r.coordinate)^2 ∣ boundaryCayleyRatSourcePolynomial p :=
      dvd_trans (pow_dvd_pow _ (by omega : 2 ≤ 3)) hcub
    have hsqD : (X - C r.coordinate)^2 ∣ (boundaryCayleyRatSourcePolynomial p).derivative := by
      simpa using pow_sub_one_dvd_derivative_of_pow_dvd hcub
    obtain ⟨_,hcommon,_⟩ := boundary_cayley_rat_euclid_soundness_certificate
      (boundaryCayleyRatSource p) (boundaryCayleyRatDerivativeSource p) [a,b] hg
    have hsqG : (X - C r.coordinate)^2 ∣ boundaryCayleyRatPolynomial [a,b] :=
      (hcommon _).mpr ⟨hsqT, by rwa [boundary_cayley_rat_derivative_source]⟩
    have hG : boundaryCayleyRatPolynomial [a,b] = C a + X * C b := by
      simp [boundaryCayleyRatPolynomial]
    have hGne : boundaryCayleyRatPolynomial [a,b] ≠ 0 := by
      intro hz
      have hc := congrArg (fun q : Polynomial ℚ => q.coeff 1) hz
      exact hb (by simpa [hG] using hc)
    have hdegree : (boundaryCayleyRatPolynomial [a,b]).natDegree = 1 := by
      rw [hG, natDegree_C_add, natDegree_X_mul (C_ne_zero.mpr hb), natDegree_C]
    have hle := natDegree_le_of_dvd hsqG hGne
    rw [natDegree_pow, natDegree_X_sub_C, hdegree] at hle
    omega
  omega

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
