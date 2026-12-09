module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyKnownPoleModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyKnownPoleClassify
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Completeness is a source theorem for the entire known-pole input class,
not a completeness claim about unknown boundary locations. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem known_pole_quartic_zero (q : BoundaryCayleyQuartic)
    (h0 : q.c0 = 0) (h1 : q.c1 = 0) (h2 : q.c2 = 0) (h3 : q.c3 = 0) (h4 : q.c4 = 0) :
    q = ⟨0,0,0,0,0⟩ := by
  cases q
  simp_all

/-- Classified facts are proved from the original promise before this integer
case split. No unknown factor, root or numerical gap is required. -/
theorem boundary_cayley_known_pole_complete_classified (p : BoundaryCayleyInput) (s : ℕ)
    (hD : 0 < p.denominator)
    (h4 : (boundaryCayleyDefect p).c4 = 0) (h3 : (boundaryCayleyDefect p).c3 = 0)
    (hK : 0 ≤ (boundaryCayleyDefect p).c2) (hC : 0 ≤ (boundaryCayleyDefect p).c0)
    (hL : (boundaryCayleyDefect p).c2 = 0 → (boundaryCayleyDefect p).c1 = 0)
    (hdelta : 0 < (boundaryCayleyDefect p).c2 →
      0 ≤ 4*(boundaryCayleyDefect p).c2*(boundaryCayleyDefect p).c0-
        (boundaryCayleyDefect p).c1^2) :
    ∃ r : BoundaryCayleyKnownPoleResult, boundaryCayleyKnownPoleRun p s = some r := by
  by_cases hs : boundaryCayleySaturatedTest p
  · exact ⟨.zero boundaryCayleyZeroArray, by simp [boundaryCayleyKnownPoleRun,hs]⟩
  by_cases hK0 : (boundaryCayleyDefect p).c2 = 0
  · have hL0 := hL hK0
    by_cases hC0 : (boundaryCayleyDefect p).c0 = 0
    · exact False.elim (hs ⟨hD,known_pole_quartic_zero _ hC0 hL0 hK0 h3 h4⟩)
    have hCp : 0 < (boundaryCayleyDefect p).c0 := by omega
    have hr : boundaryCayleyPoleRecognize p = some (boundaryCayleyPoleConstantPacket p) := by
      simp [boundaryCayleyPoleRecognize,hD,h4,h3,hK0,hL0,hCp]
    exact ⟨.whole (boundaryCayleyPoleFiniteBuild (boundaryCayleyPoleConstantPacket p) s),
      by simp [boundaryCayleyKnownPoleRun,hs,boundaryCayleyPoleFiniteRun,hr]⟩
  have hKp : 0 < (boundaryCayleyDefect p).c2 := by omega
  have hd := hdelta hKp
  by_cases he : 4*(boundaryCayleyDefect p).c2*(boundaryCayleyDefect p).c0-
      (boundaryCayleyDefect p).c1^2 = 0
  · have hsq : (boundaryCayleyDefect p).c1^2 =
        4*(boundaryCayleyDefect p).c2*(boundaryCayleyDefect p).c0 := by linarith only [he]
    have hr : boundaryCayleyPoleRecognize p = some (boundaryCayleyPoleQuadraticPacket p) := by
      simp [boundaryCayleyPoleRecognize,hD,h4,h3,hKp,hsq]
    exact ⟨.whole (boundaryCayleyPoleFiniteBuild (boundaryCayleyPoleQuadraticPacket p) s),
      by simp [boundaryCayleyKnownPoleRun,hs,boundaryCayleyPoleFiniteRun,hr]⟩
  have hdp : 0 < 4*(boundaryCayleyDefect p).c2*(boundaryCayleyDefect p).c0-
      (boundaryCayleyDefect p).c1^2 := by omega
  have hnsq : ¬ (boundaryCayleyDefect p).c1^2 =
      4*(boundaryCayleyDefect p).c2*(boundaryCayleyDefect p).c0 := by omega
  have hr : boundaryCayleyPoleRecognize p = none := by
    simp [boundaryCayleyPoleRecognize,hD,h4,h3,hKp,hnsq,ne_of_gt hKp]
  have hlt : (boundaryCayleyDefect p).c1^2 <
      4*(boundaryCayleyDefect p).c2*(boundaryCayleyDefect p).c0 := by omega
  have ht : boundaryCayleyTailRecognize p = some (boundaryCayleyTailPacketOf p) := by
    simp [boundaryCayleyTailRecognize,hD,h4,h3,hKp,hlt]
  exact ⟨.tail (boundaryCayleyTailBuild (boundaryCayleyTailPacketOf p) s),
    by simp [boundaryCayleyKnownPoleRun,hs,boundaryCayleyPoleFiniteRun,hr,boundaryCayleyTailRun,ht]⟩

/-- Complete KnownPole G5: every original bounded input saturated at the known
point has a genuine output for every target, including the zero and degree-loss cases. -/
theorem boundary_cayley_known_pole_complete_certificate :
    ∀ p : BoundaryCayleyInput, boundaryCayleyKnownPoleAdmissible p →
      ∀ s : ℕ, ∃ r : BoundaryCayleyKnownPoleResult, boundaryCayleyKnownPoleRun p s = some r := by
  intro p hp s
  obtain ⟨h4,h3,hK,hC,hL,hd⟩ := boundary_cayley_known_pole_classified_source p hp
  exact boundary_cayley_known_pole_complete_classified p s hp.1 h4 h3 hK hC hL hd

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
