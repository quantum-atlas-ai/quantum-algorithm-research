module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyFiniteEndpoint
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyPoleModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyPoleSource
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyPoleFinite
public import Qatlib.Concepts.LaurentPolys.BoundaryCanon.DeflatedSchwarzAndFilterComp
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Reference identification with the existing mathematical canonical
specification and uniqueness theorem. The actual finite arrays remain
approximate complements; only their entire root multisets agree exactly
with the canonical comparison. No canonical-selection oracle executes. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- The old exact comparison preserves the recovered whole root multiset. -/
theorem boundary_cayley_complement_roots (p : BoundaryCayleyInput)
    (b : BoundaryCayleyBlock) (hs : boundaryCayleyRecognize p = some b) :
    (boundaryCayleyComplement p b).roots = (boundaryCayleyReverse b).roots := by
  obtain ⟨_, hb, ht⟩ := boundary_cayley_recognize_success p b hs
  have hS : 0 < boundaryCayleyOriginSq b := by
    rw [hb]
    exact boundary_cayley_candidate_originSq_pos _ ht
  have hsqrt : (Real.sqrt (boundaryCayleyScaleSq p b) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (boundary_cayley_scale_pos p b hs))
  rw [boundaryCayleyComplement, roots_C_mul _ hsqrt, boundaryCayleyNormalized,
    roots_C_mul _ (inv_ne_zero (boundary_cayley_origin_ne_zero b hS))]

/-- Complete reference G1: the constructed exact comparison is the unique
existing BoundaryCanonical object, not an executable choice of one. -/
theorem boundary_cayley_canonical_certificate :
    ∀ (p : BoundaryCayleyInput) (b : BoundaryCayleyBlock),
      boundaryCayleyRecognize p = some b →
        BoundaryCanonical (boundaryCayleyInputPolynomial p) (boundaryCayleyComplement p b) 2 ∧
        ∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 →
          S = boundaryCayleyComplement p b := by
  intro p b hs
  obtain ⟨_, hd, hi, hr, hc, hn⟩ := boundary_cayley_complement_certificate p b hs
  have hQ : BoundaryCanonical (boundaryCayleyInputPolynomial p) (boundaryCayleyComplement p b) 2 := by
    refine ⟨hd, hc, Or.inr ⟨hr, hi, ?_⟩⟩
    intro z hz he
    have hnorm := hn z he
    linarith
  exact ⟨hQ, fun S hS =>
    Qatlib.Concepts.LaurentPolys.BoundaryCanon.boundaryCanonical_unique
      (boundaryCayleyInputPolynomial p) (boundaryCayleyComplement p b) S 2 hQ hS⟩

/-- Complete reference G2: the new positive pole comparison satisfies the
same existing canonical specification and its uniqueness theorem. -/
theorem boundary_cayley_pole_canonical_certificate :
    ∀ (p : BoundaryCayleyInput) (a : BoundaryCayleyPolePacket),
      boundaryCayleyPoleRecognize p = some a →
        BoundaryCanonical (boundaryCayleyInputPolynomial p) (boundaryCayleyPoleComplement a) 2 ∧
        ∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 →
          S = boundaryCayleyPoleComplement a := by
  intro p a hs
  obtain ⟨hd, hi, hr, _, hc, hn⟩ := boundary_cayley_pole_complement_certificate p a hs
  have hQ : BoundaryCanonical (boundaryCayleyInputPolynomial p) (boundaryCayleyPoleComplement a) 2 := by
    refine ⟨hd, hc, Or.inr ⟨hr, hi, ?_⟩⟩
    intro z hz he
    have hnorm := hn z he
    linarith
  exact ⟨hQ, fun S hS =>
    Qatlib.Concepts.LaurentPolys.BoundaryCanon.boundaryCanonical_unique
      (boundaryCayleyInputPolynomial p) (boundaryCayleyPoleComplement a) S 2 hQ hS⟩

/-- Complete reference G3: successful actual dyadic arrays preserve the whole
root multiset of any mathematical canonical comparison. -/
theorem boundary_cayley_finite_canonical_roots :
    ∀ (p : BoundaryCayleyInput) (s : ℕ) (r : BoundaryCayleyFiniteResult),
      boundaryCayleyFiniteRun p s = some r →
        ∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 →
          (boundaryCayleyArrayPolynomial r.output).roots = S.roots := by
  intro p s r hr S hS
  obtain ⟨hrec, _, _, _, _, _, _, hroots, _, _⟩ := boundary_cayley_finite_certificate p s r hr
  rw [(boundary_cayley_canonical_certificate p r.block hrec).2 S hS]
  exact hroots.trans (boundary_cayley_complement_roots p r.block hrec).symm

/-- Complete reference G4: the new finite pole producer keeps the exact
canonical root multiset without claiming exact complementarity of its array. -/
theorem boundary_cayley_pole_finite_canonical_roots :
    ∀ (p : BoundaryCayleyInput) (s : ℕ) (r : BoundaryCayleyPoleFiniteResult),
      boundaryCayleyPoleFiniteRun p s = some r →
        ∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 →
          (boundaryCayleyArrayPolynomial r.output).roots = S.roots := by
  intro p s r hr S hS
  obtain ⟨hrec, _, _, _, _, _, _, hroots, _, _⟩ := boundary_cayley_pole_finite_certificate p s r hr
  obtain ⟨_, _, _, hQroots, _, _⟩ := boundary_cayley_pole_complement_certificate p r.packet hrec
  rw [(boundary_cayley_pole_canonical_certificate p r.packet hrec).2 S hS]
  exact hroots.trans hQroots.symm

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
