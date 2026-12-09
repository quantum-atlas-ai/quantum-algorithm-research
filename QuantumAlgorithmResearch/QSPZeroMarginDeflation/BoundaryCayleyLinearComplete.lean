import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyLinearSourceModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyLinearMultiplicity
set_option backward.isDefEq.respectTransparency false
/-! Completeness from a mathematical ORIGINAL-source gcd-degree promise. The
actual result still comes from the unchanged finite List/Rat Euclid program;
mathematical gcd is used only to prove the source specification implies success. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- Every actual output and the pure specification gcd divide each other,
including zero source; no equality or monic normalization is asserted. -/
theorem boundary_cayley_linear_source_gcd_divisibility (p : BoundaryCayleyInput)
    (g : BoundaryCayleyRatWords)
    (hg : boundaryCayleyRatEuclidRun (boundaryCayleyRatSource p)
      (boundaryCayleyRatDerivativeSource p) = some g) :
    boundaryCayleyRatPolynomial g ∣ boundaryCayleySourceGCD p ∧
      boundaryCayleySourceGCD p ∣ boundaryCayleyRatPolynomial g := by
  classical
  obtain ⟨_,hcommon,_⟩ := boundary_cayley_rat_euclid_soundness_certificate _ _ g hg
  constructor
  · have h := (hcommon (boundaryCayleyRatPolynomial g)).mp dvd_rfl
    unfold boundaryCayleySourceGCD
    apply EuclideanDomain.dvd_gcd
    · exact h.1
    · simpa only [boundary_cayley_rat_derivative_source] using h.2
  · apply (hcommon (boundaryCayleySourceGCD p)).mpr
    constructor
    · change EuclideanDomain.gcd (boundaryCayleyRatSourcePolynomial p)
        (boundaryCayleyRatSourcePolynomial p).derivative ∣ boundaryCayleyRatSourcePolynomial p
      exact EuclideanDomain.gcd_dvd_left _ _
    · rw [boundary_cayley_rat_derivative_source]
      exact EuclideanDomain.gcd_dvd_right _ _

/-- Specification degree agrees with the actual returned polynomial, also for
0/0. Useful for verifying source-class membership without executing the spec gcd. -/
theorem boundary_cayley_linear_source_gcd_degree (p : BoundaryCayleyInput)
    (g : BoundaryCayleyRatWords)
    (hg : boundaryCayleyRatEuclidRun (boundaryCayleyRatSource p)
      (boundaryCayleyRatDerivativeSource p) = some g) :
    (boundaryCayleyRatPolynomial g).natDegree = (boundaryCayleySourceGCD p).natDegree := by
  obtain ⟨hgdiv,hGdiv⟩ := boundary_cayley_linear_source_gcd_divisibility p g hg
  by_cases hzG : boundaryCayleySourceGCD p = 0
  · have hzg : boundaryCayleyRatPolynomial g = 0 := by
      simpa only [hzG,zero_dvd_iff] using hGdiv
    simp only [hzg,hzG]
  · have hgne : boundaryCayleyRatPolynomial g ≠ 0 := by
      intro h
      exact hzG (by simpa only [h,zero_dvd_iff] using hgdiv)
    exact Nat.le_antisymm (Polynomial.natDegree_le_of_dvd hgdiv hzG)
      (Polynomial.natDegree_le_of_dvd hGdiv hgne)

/-- Mutual divisibility compares the ACTUAL output with the specification gcd;
it does not replace execution or impose monicity on the returned words. -/
theorem boundary_cayley_linear_actual_degree (p : BoundaryCayleyInput)
    (g : BoundaryCayleyRatWords)
    (hg : boundaryCayleyRatEuclidRun (boundaryCayleyRatSource p)
      (boundaryCayleyRatDerivativeSource p) = some g)
    (hdeg : (boundaryCayleySourceGCD p).natDegree = 1) :
    boundaryCayleyRatTrim g = g ∧ (boundaryCayleyRatPolynomial g).natDegree = 1 ∧
      g.length = 2 := by
  classical
  obtain ⟨hn,hcommon,_⟩ := boundary_cayley_rat_euclid_soundness_certificate _ _ g hg
  have hGdiv : boundaryCayleySourceGCD p ∣ boundaryCayleyRatPolynomial g := by
    apply (hcommon (boundaryCayleySourceGCD p)).mpr
    constructor
    · change EuclideanDomain.gcd (boundaryCayleyRatSourcePolynomial p)
        (boundaryCayleyRatSourcePolynomial p).derivative ∣ boundaryCayleyRatSourcePolynomial p
      exact EuclideanDomain.gcd_dvd_left _ _
    · rw [boundary_cayley_rat_derivative_source]
      exact EuclideanDomain.gcd_dvd_right _ _
  have hgdiv : boundaryCayleyRatPolynomial g ∣ boundaryCayleySourceGCD p := by
    have h := (hcommon (boundaryCayleyRatPolynomial g)).mp dvd_rfl
    unfold boundaryCayleySourceGCD
    apply EuclideanDomain.dvd_gcd
    · exact h.1
    · simpa only [boundary_cayley_rat_derivative_source] using h.2
  have hGne : boundaryCayleySourceGCD p ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at hdeg
    contradiction
  have hgne : boundaryCayleyRatPolynomial g ≠ 0 := by
    intro h
    exact hGne (by simpa only [h,zero_dvd_iff] using hgdiv)
  have hle : (boundaryCayleyRatPolynomial g).natDegree ≤ 1 := by
    simpa only [hdeg] using Polynomial.natDegree_le_of_dvd hgdiv hGne
  have hge : 1 ≤ (boundaryCayleyRatPolynomial g).natDegree := by
    simpa only [hdeg] using Polynomial.natDegree_le_of_dvd hGdiv hgne
  have hd : (boundaryCayleyRatPolynomial g).natDegree = 1 := Nat.le_antisymm hle hge
  have hgnil : g ≠ [] := by
    intro h
    apply hgne
    rw [h]
    rfl
  have he := natDegree_eq_of_degree_eq_some (boundary_cayley_rat_normalized_degree g hn hgnil)
  have hpos : 0 < g.length := List.length_pos_iff.mpr hgnil
  exact ⟨hn,hd,by omega⟩

/-- Source data alone force the actual finite Euclid result to have two words. -/
theorem boundary_cayley_linear_euclid_shape (p : BoundaryCayleyInput)
    (hdeg : (boundaryCayleySourceGCD p).natDegree = 1) :
    ∃ a b : ℚ, b ≠ 0 ∧ boundaryCayleyRatEuclidRun (boundaryCayleyRatSource p)
      (boundaryCayleyRatDerivativeSource p) = some [a,b] := by
  obtain ⟨_,_,g,hg⟩ := boundary_cayley_rat_source_certificate p
  obtain ⟨hn,_,hlen⟩ := boundary_cayley_linear_actual_degree p g hg hdeg
  cases g with
  | nil => simp at hlen
  | cons a as =>
    cases as with
    | nil => simp at hlen
    | cons b bs =>
      have hbs : bs = [] := by
        have : bs.length = 0 := by simpa using hlen
        exact List.length_eq_zero_iff.mp this
      subst bs
      have hb : b ≠ 0 := by
        simpa using boundary_cayley_rat_normalized_last_ne_zero [a,b] hn (by simp)
      exact ⟨a,b,hb,hg⟩

/-- No assumed return appears in this original-source completeness premise. -/
theorem boundary_cayley_linear_source_has_output (p : BoundaryCayleyInput)
    (hp : boundaryCayleyLinearSourcePromise p) :
    ∃ r : BoundaryCayleyContactResult, boundaryCayleyContactRun p = some r := by
  obtain ⟨hD,hC,hdeg⟩ := hp
  obtain ⟨a,b,hb,hg⟩ := boundary_cayley_linear_euclid_shape p hdeg
  refine ⟨boundaryCayleyContactBuild [a,b] a b,?_⟩
  rw [boundaryCayleyContactRun,if_pos ⟨hD,hC⟩,hg]
  change (if b = 0 then none else some (boundaryCayleyContactBuild [a,b] a b)) =
    some (boundaryCayleyContactBuild [a,b] a b)
  rw [if_neg hb]

/-- Full G1: the ORIGINAL source promise yields an actual finite packet with
its exact unit-circle contact and double source root, not a success certificate input. -/
theorem boundary_cayley_linear_source_complete_certificate :
    ∀ p : BoundaryCayleyInput, boundaryCayleyLinearSourcePromise p →
      ∃ r : BoundaryCayleyContactResult, boundaryCayleyContactRun p = some r ∧
        0 < r.etaDen ∧ boundaryCayleyContactPoint r ≠ 1 ∧
        ‖boundaryCayleyContactPoint r‖ = 1 ∧
        ‖(boundaryCayleyInputPolynomial p).eval (boundaryCayleyContactPoint r)‖ = 1 ∧
        (boundaryCayleyRatSourcePolynomial p).rootMultiplicity r.coordinate = 2 := by
  intro p hp
  obtain ⟨r,hr⟩ := boundary_cayley_linear_source_has_output p hp
  obtain ⟨hden,hpole,_⟩ := boundary_cayley_linear_contact_chart_certificate p r hr
  obtain ⟨_,_,_,_,_,_,hunit,hcontact⟩ := boundary_cayley_rat_contact_soundness_certificate p r hr
  exact ⟨r,hr,hden,hpole,hunit,hcontact,boundary_cayley_linear_contact_multiplicity_certificate p r hr⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
