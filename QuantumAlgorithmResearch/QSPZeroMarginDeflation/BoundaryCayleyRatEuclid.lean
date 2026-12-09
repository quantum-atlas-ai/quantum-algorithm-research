module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRatDivision
public import Mathlib.Tactic.Ring

/-! Actual Euclid success preserves all common divisors and has derived Bezout
coefficients. These proof-side coefficients are not returned by the program;
no monicity, degree-bound premise or runtime polynomial gcd is introduced. -/

@[expose] public section

set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- Soundness at every fuel, including both zero polynomials. -/
theorem boundary_cayley_rat_euclid_aux_sound (fuel : ℕ) (a b g : BoundaryCayleyRatWords)
    (ha : boundaryCayleyRatTrim a = a) (hb : boundaryCayleyRatTrim b = b)
    (hrun : boundaryCayleyRatEuclidAux fuel a b = some g) :
    boundaryCayleyRatTrim g = g ∧
    (∀ h : Polynomial ℚ, h ∣ boundaryCayleyRatPolynomial g ↔
      h ∣ boundaryCayleyRatPolynomial a ∧ h ∣ boundaryCayleyRatPolynomial b) ∧
    (∃ u v : Polynomial ℚ, boundaryCayleyRatPolynomial g =
      u * boundaryCayleyRatPolynomial a + v * boundaryCayleyRatPolynomial b) := by
  induction fuel generalizing a b g with
  | zero =>
    by_cases hz : b = []
    · subst b
      rw [boundaryCayleyRatEuclidAux,if_pos rfl] at hrun
      have hg : a = g := Option.some.inj hrun
      subst g
      refine ⟨ha,?_,1,0,?_⟩
      · intro h
        simp [boundaryCayleyRatPolynomial]
      · simp
    · rw [boundaryCayleyRatEuclidAux,if_neg hz] at hrun
      contradiction
  | succ n ih =>
    by_cases hz : b = []
    · subst b
      rw [boundaryCayleyRatEuclidAux,if_pos rfl] at hrun
      have hg : a = g := Option.some.inj hrun
      subst g
      refine ⟨ha,?_,1,0,?_⟩
      · intro h
        simp [boundaryCayleyRatPolynomial]
      · simp
    · rw [boundaryCayleyRatEuclidAux,if_neg hz] at hrun
      cases hd : boundaryCayleyRatDivRun a b with
      | none => rw [hd] at hrun; contradiction
      | some d =>
        rw [hd] at hrun
        obtain ⟨_,he,hn,_⟩ := boundary_cayley_rat_division_core_certificate a b d hd
        obtain ⟨hgn,hdvd,hbez⟩ := ih b d.remainder g hb hn hrun
        have hr : boundaryCayleyRatPolynomial d.remainder =
            boundaryCayleyRatPolynomial a -
              boundaryCayleyRatPolynomial b * boundaryCayleyRatPolynomial d.quotient := by
          rw [he]
          ring
        refine ⟨hgn,?_,?_⟩
        · intro h
          constructor
          · intro hg
            obtain ⟨hB,hR⟩ := (hdvd h).mp hg
            refine ⟨?_,hB⟩
            rw [he]
            exact dvd_add (dvd_mul_of_dvd_left hB _) hR
          · rintro ⟨hA,hB⟩
            apply (hdvd h).mpr
            refine ⟨hB,?_⟩
            rw [hr]
            exact dvd_sub hA (dvd_mul_of_dvd_left hB _)
        · obtain ⟨u,v,hv⟩ := hbez
          refine ⟨v,u-v*boundaryCayleyRatPolynomial d.quotient,?_⟩
          rw [hv,hr]
          ring

/-- Full Euclid G4: the actual successful output, all common divisors, and
mathematically derived Bezout coefficients, without a monic-output fiction. -/
theorem boundary_cayley_rat_euclid_soundness_certificate :
    ∀ a b g : BoundaryCayleyRatWords,
      boundaryCayleyRatEuclidRun a b = some g →
      boundaryCayleyRatTrim g = g ∧
      (∀ h : Polynomial ℚ, h ∣ boundaryCayleyRatPolynomial g ↔
        h ∣ boundaryCayleyRatPolynomial a ∧ h ∣ boundaryCayleyRatPolynomial b) ∧
      (∃ u v : Polynomial ℚ, boundaryCayleyRatPolynomial g =
        u * boundaryCayleyRatPolynomial a + v * boundaryCayleyRatPolynomial b) := by
  intro a b g hrun
  unfold boundaryCayleyRatEuclidRun at hrun
  have h := boundary_cayley_rat_euclid_aux_sound 5
    (boundaryCayleyRatTrim a) (boundaryCayleyRatTrim b) g
    (boundary_cayley_rat_trim_idempotent a) (boundary_cayley_rat_trim_idempotent b) hrun
  simpa only [boundary_cayley_rat_trim_polynomial] using h

/-- The decreasing remainder length pays for the OUTER fuel. Every inner
actual division starts with at most five words, including both zero branches. -/
theorem boundary_cayley_rat_euclid_aux_complete (fuel : ℕ) (a b : BoundaryCayleyRatWords)
    (ha : boundaryCayleyRatTrim a = a) (hb : boundaryCayleyRatTrim b = b)
    (halen : a.length ≤ 5) (hblen : b.length ≤ 5) (hbfuel : b.length ≤ fuel) :
    ∃ g : BoundaryCayleyRatWords, boundaryCayleyRatEuclidAux fuel a b = some g := by
  induction fuel generalizing a b with
  | zero =>
    have hz : b = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hbfuel)
    exact ⟨a,by rw [boundaryCayleyRatEuclidAux,if_pos hz]⟩
  | succ n ih =>
    by_cases hz : b = []
    · exact ⟨a,by rw [boundaryCayleyRatEuclidAux,if_pos hz]⟩
    · have hp : boundaryCayleyRatPolynomial b ≠ 0 :=
        boundary_cayley_rat_normalized_polynomial_ne_zero b hb hz
      have ha5 : (boundaryCayleyRatTrim a).length ≤ 5 := by simpa only [ha] using halen
      obtain ⟨d,hd⟩ := boundary_cayley_rat_division_complete_certificate a b ha5 hp
      obtain ⟨_,_,hn,hl,_⟩ := boundary_cayley_rat_division_soundness_certificate a b d hd
      rw [hb] at hl
      have hr5 : d.remainder.length ≤ 5 := by omega
      have hrn : d.remainder.length ≤ n := by omega
      obtain ⟨g,hg⟩ := ih b d.remainder hb hn hblen hr5 hrn
      refine ⟨g,?_⟩
      rw [boundaryCayleyRatEuclidAux,if_neg hz,hd]
      exact hg

/-- Full G5: actual fixed-fuel Euclid is total for both normalized word
bounds ≤5. Nonmonic, zero and 0/0 inputs are included, without a gcd oracle. -/
theorem boundary_cayley_rat_euclid_complete_certificate :
    ∀ a b : BoundaryCayleyRatWords,
      (boundaryCayleyRatTrim a).length ≤ 5 → (boundaryCayleyRatTrim b).length ≤ 5 →
      ∃ g : BoundaryCayleyRatWords, boundaryCayleyRatEuclidRun a b = some g := by
  intro a b ha hb
  exact boundary_cayley_rat_euclid_aux_complete 5
    (boundaryCayleyRatTrim a) (boundaryCayleyRatTrim b)
    (boundary_cayley_rat_trim_idempotent a) (boundary_cayley_rat_trim_idempotent b) ha hb hb

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
