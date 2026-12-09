import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyGeneralExtract
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyKnownPoleSaturation
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRotationSigned
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyFiniteSigned
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyCanonical
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Full actual-success semantics for the source-only general selector. Every
common field and each actual route trace is retained literally. Success is the
only input premise: no bound, contact, source promise or canonical oracle. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped Classical

private theorem general_signed_of_absolute (P W : Polynomial ℂ) (s : ℕ)
    (habs : ∀ z : ℂ, ‖z‖ = 1 → circleResidual P W z ≤ 1/(2:ℝ)^s)
    (hlower : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ 1-‖P.eval z‖^2-‖W.eval z‖^2) :
    ∀ z : ℂ, ‖z‖ = 1 →
      0 ≤ 1-‖P.eval z‖^2-‖W.eval z‖^2 ∧
      1-‖P.eval z‖^2-‖W.eval z‖^2 ≤ 1/(2:ℝ)^s := by
  intro z hz
  have ha := habs z hz
  simp only [circleResidual] at ha
  exact ⟨hlower z hz,by linarith [(abs_le.mp ha).1]⟩

private theorem general_saturation_iff (P Q W : Polynomial ℂ)
    (hcanon : BoundaryCanonical P Q 2) (hzero : W = 0 ↔ Q = 0) :
    W = 0 ↔ ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ = 1 :=
  hzero.trans (Qatlib.Concepts.LaurentPolys.BoundaryCanon.boundaryCanonical_zero_iff P Q 2 hcanon)

private theorem general_ne_zero_of_origin_pos (W : Polynomial ℂ)
    (hpos : 0 < (W.eval 0).re) : W ≠ 0 := by
  intro he
  simp [he] at hpos

/-- The entire frozen general G3, including all common and branch-specific
fields. No old contract alias or projected error-only consumer is used. -/
theorem boundary_cayley_general_soundness_certificate :
  ∀ (p : BoundaryCayleyInput) (s : ℕ) (r : BoundaryCayleyGeneralResult),
    boundaryCayleyGeneralRun p s = some r →
    let W := boundaryCayleyArrayPolynomial (boundaryCayleyGeneralOutput r)
    BoundaryCanonical (boundaryCayleyInputPolynomial p) (boundaryCayleyGeneralReference p) 2 ∧
    W.natDegree ≤ 2 ∧
    (W = 0 ∨ (W.eval 0).im = 0 ∧ 0 < (W.eval 0).re ∧
      (∀ z : ℂ, ‖z‖ < 1 → W.eval z ≠ 0)) ∧
    (W = 0 ↔ boundaryCayleyGeneralReference p = 0) ∧
    W.roots.filter (fun z => ‖z‖ = 1) =
      (boundaryCayleyGeneralReference p).roots.filter (fun z => ‖z‖ = 1) ∧
    (∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 →
      S = boundaryCayleyGeneralReference p) ∧
    (∀ z : ℂ, ‖z‖ = 1 → circleResidual (boundaryCayleyInputPolynomial p) W z ≤ 1/(2:ℝ)^s) ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      0 ≤ 1-‖(boundaryCayleyInputPolynomial p).eval z‖^2-‖W.eval z‖^2 ∧
      1-‖(boundaryCayleyInputPolynomial p).eval z‖^2-‖W.eval z‖^2 ≤ 1/(2:ℝ)^s) ∧
    (W = 0 ↔ ∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ = 1) ∧
    (match r with
    | .known k =>
      (boundaryCayleyDefect p).c4 = 0 ∧
      boundaryCayleyKnownPoleRun p s = some k ∧
      boundaryCayleyGeneralReference p = boundaryCayleyKnownPoleReference p ∧
      ((boundaryCayleySaturatedTest p ∧ k = .zero boundaryCayleyZeroArray) ∨
       (¬boundaryCayleySaturatedTest p ∧ ∃ w : BoundaryCayleyPoleFiniteResult,
         boundaryCayleyPoleFiniteRun p s = some w ∧ k = .whole w) ∨
       (¬boundaryCayleySaturatedTest p ∧ boundaryCayleyPoleFiniteRun p s = none ∧
         ∃ t : BoundaryCayleyTailResult, boundaryCayleyTailRun p s = some t ∧ k = .tail t)) ∧
      W.eval 1 = 0 ∧ circleResidual (boundaryCayleyInputPolynomial p) W 1 = 0
    | .whole w =>
      (boundaryCayleyDefect p).c4 ≠ 0 ∧
      boundaryCayleyRecognize p = some w.block ∧
      boundaryCayleyFiniteRun p s = some w ∧ w = boundaryCayleyFiniteBuild p w.block s ∧
      boundaryCayleyGeneralReference p = boundaryCayleyComplement p w.block ∧
      w.root = boundaryCayleySqrtRun (boundaryCayleySqrtNumerator p)
        (boundaryCayleySqrtDenominator p w.block) s ∧
      w.output.precision = s+(boundaryCayleySqrtDenominator p w.block).size+4 ∧
      0 < w.root.word ∧ (W.eval 0).im = 0 ∧ 0 < (W.eval 0).re ∧
      (∀ z : ℂ, ‖z‖ < 1 → W.eval z ≠ 0) ∧
      W.roots = (boundaryCayleyReverse w.block).roots ∧
      W.roots = (boundaryCayleyGeneralReference p).roots ∧
      (∀ z : ℂ, W.eval z = 0 → ‖z‖ = 1)
    | .linear t =>
      (boundaryCayleyDefect p).c4 ≠ 0 ∧ boundaryCayleyRecognize p = none ∧
      boundaryCayleyRotationRun p s = some t ∧
      boundaryCayleyGeneralReference p = boundaryCayleyRotationReference p ∧
      boundaryCayleyContactRun p = some t.contact ∧
      boundaryCayleyKnownPoleRun (boundaryCayleyRotateInput p t.contact) (s+2) = some t.rotated ∧
      t.shift = boundaryCayleyRotationShift t.contact s ∧
      t.quotient = boundaryCayleyRotationQuotient t.contact s ∧
      t.output = boundaryCayleyClearRotate t.contact (boundaryCayleyKnownPoleOutput t.rotated) s ∧
      (W.eval 0).im = 0 ∧ 0 < (W.eval 0).re ∧
      (∀ z : ℂ, ‖z‖ < 1 → W.eval z ≠ 0) ∧
      0 < t.contact.etaDen ∧ boundaryCayleyContactPoint t.contact ≠ 1 ∧
      ‖boundaryCayleyContactPoint t.contact‖ = 1 ∧
      ‖(boundaryCayleyInputPolynomial p).eval (boundaryCayleyContactPoint t.contact)‖ = 1 ∧
      W.eval (boundaryCayleyContactPoint t.contact) = 0 ∧
      circleResidual (boundaryCayleyInputPolynomial p) W (boundaryCayleyContactPoint t.contact) = 0) := by
  intro p s r hr
  have hex := boundary_cayley_general_run_extract p s r hr
  cases r with
  | known k =>
    obtain ⟨hc,hk,href⟩ := hex
    obtain ⟨hcanon,hdeg,hnorm,hzero,hroots,hunique,habs,hWone,hRone⟩ :=
      boundary_cayley_known_pole_soundness_certificate p s k hk
    have hsigned := general_signed_of_absolute _ _ s habs
      (boundary_cayley_known_pole_underfit_certificate p s k hk)
    have hsat := general_saturation_iff _ _ _ hcanon hzero
    have hroute := boundary_cayley_known_pole_run_success p s k hk
    dsimp only [boundaryCayleyGeneralOutput]
    rw [href]
    exact ⟨hcanon,hdeg,hnorm,hzero,hroots,hunique,habs,hsigned,hsat,
      hc,hk,rfl,hroute,hWone,hRone⟩
  | whole w =>
    obtain ⟨hc,hrec,hw,heq,href⟩ := hex
    obtain ⟨_,hroot,hprecision,hword,hdeg,him,hpos,hreverse,hall,habs⟩ :=
      boundary_cayley_finite_certificate p s w hw
    obtain ⟨hcanon,hunique⟩ := boundary_cayley_canonical_certificate p w.block hrec
    have hfull := boundary_cayley_finite_canonical_roots p s w hw _ hcanon
    have hopen (z : ℂ) (hz : ‖z‖ < 1) :
        (boundaryCayleyArrayPolynomial w.output).eval z ≠ 0 := by
      intro he
      have hn := hall z he
      linarith only [hz,hn]
    have hWne := general_ne_zero_of_origin_pos _ hpos
    have hQpos := (boundary_cayley_complement_certificate p w.block hrec).2.2.2.1
    have hQne := general_ne_zero_of_origin_pos _ hQpos
    have hzero : boundaryCayleyArrayPolynomial w.output = 0 ↔
        boundaryCayleyComplement p w.block = 0 := iff_of_false hWne hQne
    have hfilter : (boundaryCayleyArrayPolynomial w.output).roots.filter (fun z => ‖z‖ = 1) =
        (boundaryCayleyComplement p w.block).roots.filter (fun z => ‖z‖ = 1) := by rw [hfull]
    have hsigned := general_signed_of_absolute _ _ s habs
      (boundary_cayley_finite_underfit p s w hw)
    have hsat := general_saturation_iff _ _ _ hcanon hzero
    dsimp only [boundaryCayleyGeneralOutput]
    rw [href]
    exact ⟨hcanon,hdeg,Or.inr ⟨him,hpos,hopen⟩,hzero,hfilter,hunique,habs,hsigned,hsat,
      hc,hrec,hw,heq,rfl,hroot,hprecision,hword,him,hpos,hopen,hreverse,hfull,hall⟩
  | linear t =>
    obtain ⟨hc,hnone,ht,href⟩ := hex
    obtain ⟨hcontactRun,hknownRun,hshift,hquot,hout,hcanon,hdeg,him,hpos,hdisk,hzero,
      hroots,hunique,habs,hE,hnonpole,hunit,hcontact,hroot,hres,hsigned⟩ :=
      boundary_cayley_rotation_signed_certificate p s t ht
    have hsat := general_saturation_iff _ _ _ hcanon hzero
    dsimp only [boundaryCayleyGeneralOutput]
    rw [href]
    exact ⟨hcanon,hdeg,Or.inr ⟨him,hpos,hdisk⟩,hzero,hroots,hunique,habs,hsigned,hsat,
      hc,hnone,ht,rfl,hcontactRun,hknownRun,hshift,hquot,hout,him,hpos,hdisk,
      hE,hnonpole,hunit,hcontact,hroot,hres⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
end
