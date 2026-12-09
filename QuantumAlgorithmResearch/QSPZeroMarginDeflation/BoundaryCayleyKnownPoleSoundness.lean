import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyKnownPoleModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyKnownPoleZero
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyCanonical
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyTailEndpoint
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Actual three-route known-pole soundness. Each stored payload is consumed
as returned; the exact reference is fixed by the original source alone.
The whole-block route contributes only its certified absolute residual. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped Classical

/-- The dispatcher exposes its actual payload, with source-only route guards. -/
theorem boundary_cayley_known_pole_run_success (p : BoundaryCayleyInput) (s : ℕ)
    (r : BoundaryCayleyKnownPoleResult) (hr : boundaryCayleyKnownPoleRun p s = some r) :
    (boundaryCayleySaturatedTest p ∧ r = .zero boundaryCayleyZeroArray) ∨
    (¬boundaryCayleySaturatedTest p ∧ ∃ w : BoundaryCayleyPoleFiniteResult,
      boundaryCayleyPoleFiniteRun p s = some w ∧ r = .whole w) ∨
    (¬boundaryCayleySaturatedTest p ∧ boundaryCayleyPoleFiniteRun p s = none ∧
      ∃ t : BoundaryCayleyTailResult, boundaryCayleyTailRun p s = some t ∧ r = .tail t) := by
  by_cases hs : boundaryCayleySaturatedTest p
  · have he : BoundaryCayleyKnownPoleResult.zero boundaryCayleyZeroArray = r := by
      simpa only [boundaryCayleyKnownPoleRun, if_pos hs, Option.some.injEq] using hr
    exact Or.inl ⟨hs, he.symm⟩
  · cases hw : boundaryCayleyPoleFiniteRun p s with
    | some w =>
      have he : BoundaryCayleyKnownPoleResult.whole w = r := by
        simpa only [boundaryCayleyKnownPoleRun, if_neg hs, hw, Option.some.injEq] using hr
      exact Or.inr (Or.inl ⟨hs,w,rfl,he.symm⟩)
    | none =>
      cases ht : boundaryCayleyTailRun p s with
      | none => simp only [boundaryCayleyKnownPoleRun, if_neg hs, hw, ht, Option.map_none] at hr; cases hr
      | some t =>
        have he : BoundaryCayleyKnownPoleResult.tail t = r := by
          simpa only [boundaryCayleyKnownPoleRun, if_neg hs, hw, ht,
            Option.map_some, Option.some.injEq] using hr
        exact Or.inr (Or.inr ⟨hs,rfl,t,rfl,he.symm⟩)

/-- A failed whole finite run has no whole source packet, independently of s. -/
theorem boundary_cayley_known_pole_whole_none (p : BoundaryCayleyInput) (s : ℕ)
    (h : boundaryCayleyPoleFiniteRun p s = none) : boundaryCayleyPoleRecognize p = none := by
  cases hp : boundaryCayleyPoleRecognize p with
  | none => rfl
  | some a => simp only [boundaryCayleyPoleFiniteRun, hp] at h; cases h

private def KnownSound (p : BoundaryCayleyInput) (s : ℕ)
    (r : BoundaryCayleyKnownPoleResult) : Prop :=
  let W := boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput r)
  BoundaryCanonical (boundaryCayleyInputPolynomial p) (boundaryCayleyKnownPoleReference p) 2 ∧
  W.natDegree ≤ 2 ∧
  (W = 0 ∨ (W.eval 0).im = 0 ∧ 0 < (W.eval 0).re ∧
    (∀ z : ℂ, ‖z‖ < 1 → W.eval z ≠ 0)) ∧
  (W = 0 ↔ boundaryCayleyKnownPoleReference p = 0) ∧
  W.roots.filter (fun z => ‖z‖ = 1) =
    (boundaryCayleyKnownPoleReference p).roots.filter (fun z => ‖z‖ = 1) ∧
  (∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 →
    S = boundaryCayleyKnownPoleReference p) ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual (boundaryCayleyInputPolynomial p) W z ≤ 1/(2:ℝ)^s) ∧
  W.eval 1 = 0 ∧ circleResidual (boundaryCayleyInputPolynomial p) W 1 = 0

private theorem ne_zero_of_origin_pos (W : Polynomial ℂ) (h : 0 < (W.eval 0).re) : W ≠ 0 := by
  intro he
  simp [he] at h

private theorem known_whole_sound (p : BoundaryCayleyInput) (s : ℕ)
    (r : BoundaryCayleyPoleFiniteResult) (hs : ¬boundaryCayleySaturatedTest p)
    (hr : boundaryCayleyPoleFiniteRun p s = some r) : KnownSound p s (.whole r) := by
  obtain ⟨hrec, _, _, _, hdeg, him, hpos, hroots, hall, hres⟩ :=
    boundary_cayley_pole_finite_certificate p s r hr
  have href : boundaryCayleyKnownPoleReference p = boundaryCayleyPoleComplement r.packet := by
    simp only [boundaryCayleyKnownPoleReference, if_neg hs, hrec]
  obtain ⟨hcanon,hunique⟩ := boundary_cayley_pole_canonical_certificate p r.packet hrec
  obtain ⟨_, _, hQpos, hQroots, hQcircle, _⟩ :=
    boundary_cayley_pole_complement_certificate p r.packet hrec
  obtain ⟨_, _, _, _, hu, hS, _, _⟩ := boundary_cayley_pole_recognize_certificate p r.packet hrec
  obtain ⟨_, _, _, hgeom, _⟩ := boundary_cayley_pole_geometry_certificate r.packet.block hu hS
  have hrootEq : (boundaryCayleyArrayPolynomial r.output).roots =
      (boundaryCayleyPoleComplement r.packet).roots := hroots.trans hQroots.symm
  have hmem : (1:ℂ) ∈ (boundaryCayleyArrayPolynomial r.output).roots := by
    rw [hroots, hgeom]
    simp
  have hWone : (boundaryCayleyArrayPolynomial r.output).eval 1 = 0 := isRoot_of_mem_roots hmem
  have hQone : (boundaryCayleyPoleComplement r.packet).eval 1 = 0 := by
    apply isRoot_of_mem_roots
    rw [← hrootEq]
    exact hmem
  have hPone : ‖(boundaryCayleyInputPolynomial p).eval 1‖^2 = 1 := by
    simpa [hQone] using hQcircle 1 (by simp)
  have hopen (z : ℂ) (hz : ‖z‖ < 1) : (boundaryCayleyArrayPolynomial r.output).eval z ≠ 0 := by
    intro he
    have hn := hall z he
    linarith only [hz, hn]
  have hWne := ne_zero_of_origin_pos _ hpos
  have hQne := ne_zero_of_origin_pos _ hQpos
  dsimp only [KnownSound, boundaryCayleyKnownPoleOutput]
  rw [href]
  refine ⟨hcanon,hdeg,Or.inr ⟨him,hpos,hopen⟩,iff_of_false hWne hQne,?_,hunique,hres,hWone,?_⟩
  · rw [hrootEq]
  · simp [circleResidual,hWone,hPone]

private theorem known_tail_sound (p : BoundaryCayleyInput) (s : ℕ)
    (r : BoundaryCayleyTailResult) (hs : ¬boundaryCayleySaturatedTest p)
    (hwhole : boundaryCayleyPoleFiniteRun p s = none)
    (hr : boundaryCayleyTailRun p s = some r) : KnownSound p s (.tail r) := by
  obtain ⟨hrec, _, _, _, hdeg, him, hpos, hopen, _, hcanonRoots, hres, hWone, hresOne⟩ :=
    boundary_cayley_tail_finite_certificate p s r hr
  have hnone := boundary_cayley_known_pole_whole_none p s hwhole
  have href : boundaryCayleyKnownPoleReference p = boundaryCayleyTailComplement r.packet := by
    simp only [boundaryCayleyKnownPoleReference, if_neg hs, hnone, hrec]
  obtain ⟨hcanon,hunique⟩ := boundary_cayley_tail_source_certificate p r.packet hrec
  have hv := (boundary_cayley_tail_recognize_certificate p r.packet hrec).2.2.2.2.1
  have hAlpha := boundary_cayley_tail_alpha_pos r.packet hv
  have hQpos : 0 < ((boundaryCayleyTailComplement r.packet).eval 0).re := by
    simpa [boundaryCayleyTailComplement,boundaryCayleyStrictTail] using hAlpha
  have hWne := ne_zero_of_origin_pos _ hpos
  have hQne := ne_zero_of_origin_pos _ hQpos
  dsimp only [KnownSound, boundaryCayleyKnownPoleOutput]
  rw [href]
  exact ⟨hcanon,hdeg,Or.inr ⟨him,hpos,hopen⟩,iff_of_false hWne hQne,
    hcanonRoots _ hcanon,hunique,fun z hz => (hres z hz).2,hWone,hresOne⟩

private theorem known_zero_sound (p : BoundaryCayleyInput) (s : ℕ)
    (hs : boundaryCayleySaturatedTest p) : KnownSound p s (.zero boundaryCayleyZeroArray) := by
  obtain ⟨hzero,hcanon,hres,hunique⟩ := boundary_cayley_saturated_certificate p hs
  have href : boundaryCayleyKnownPoleReference p = 0 := by
    simp only [boundaryCayleyKnownPoleReference, if_pos hs]
  have hres0 : ∀ z : ℂ, ‖z‖ = 1 → circleResidual (boundaryCayleyInputPolynomial p) 0 z = 0 := by
    simpa only [hzero] using hres
  dsimp only [KnownSound, boundaryCayleyKnownPoleOutput]
  rw [href,hzero]
  refine ⟨hcanon,by simp,Or.inl rfl,by simp,by simp,hunique,?_,by simp,?_⟩
  · intro z hz
    rw [hres0 z hz]
    positivity
  · exact hres0 1 (by simp)

/-- Complete known-pole G4. The fixed reference is source-only, the output is
an actual stored payload projection, and the residual is the certified ABS bound. -/
theorem boundary_cayley_known_pole_soundness_certificate :
    ∀ (p : BoundaryCayleyInput) (s : ℕ) (r : BoundaryCayleyKnownPoleResult),
      boundaryCayleyKnownPoleRun p s = some r →
      let W := boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput r)
      BoundaryCanonical (boundaryCayleyInputPolynomial p) (boundaryCayleyKnownPoleReference p) 2 ∧
      W.natDegree ≤ 2 ∧
      (W = 0 ∨ (W.eval 0).im = 0 ∧ 0 < (W.eval 0).re ∧
        (∀ z : ℂ, ‖z‖ < 1 → W.eval z ≠ 0)) ∧
      (W = 0 ↔ boundaryCayleyKnownPoleReference p = 0) ∧
      W.roots.filter (fun z => ‖z‖ = 1) =
        (boundaryCayleyKnownPoleReference p).roots.filter (fun z => ‖z‖ = 1) ∧
      (∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 →
        S = boundaryCayleyKnownPoleReference p) ∧
      (∀ z : ℂ, ‖z‖ = 1 → circleResidual (boundaryCayleyInputPolynomial p) W z ≤ 1/(2:ℝ)^s) ∧
      W.eval 1 = 0 ∧ circleResidual (boundaryCayleyInputPolynomial p) W 1 = 0 := by
  intro p s r hr
  change KnownSound p s r
  rcases boundary_cayley_known_pole_run_success p s r hr with
    ⟨hs,rfl⟩ | ⟨hs,w,hw,rfl⟩ | ⟨hs,hw,t,ht,rfl⟩
  · exact known_zero_sound p s hs
  · exact known_whole_sound p s w hs hw
  · exact known_tail_sound p s t hs hw ht

/-- The same exact canonical comparison is fixed by p before every target s. -/
theorem boundary_cayley_known_pole_reference_canonical (p : BoundaryCayleyInput) (s : ℕ)
    (r : BoundaryCayleyKnownPoleResult) (hr : boundaryCayleyKnownPoleRun p s = some r) :
    BoundaryCanonical (boundaryCayleyInputPolynomial p) (boundaryCayleyKnownPoleReference p) 2 :=
  (boundary_cayley_known_pole_soundness_certificate p s r hr).1

/-- Any mathematical canonical comparison equals that same source-only reference. -/
theorem boundary_cayley_known_pole_reference_unique (p : BoundaryCayleyInput) (s : ℕ)
    (r : BoundaryCayleyKnownPoleResult) (hr : boundaryCayleyKnownPoleRun p s = some r) :
    ∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 →
      S = boundaryCayleyKnownPoleReference p :=
  (boundary_cayley_known_pole_soundness_certificate p s r hr).2.2.2.2.2.1

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
