module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintActiveObstructionCompiler
import all QuantumAlgorithmResearch.Concepts.BitWordCompiler.NativeRotationSearch
public import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Mathlib.Tactic.NormNum

/-! # Strict consumers of the paired-block obstruction -/

public section

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.G14SprintActiveObstructionRegression

open QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintActiveObstruction
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription (FiniteGateCode)
open QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup (doubledCayleyCos doubledCayleySin
  doubledCayleyDen bisectHalfTangent boundedRotation pairedWord searchWordCore)
open QuantumAlgorithmResearch.LCHSNormalizedPreparation (findCertifiedRotation nativeRotationCertificateTests
  rotationCertificate searchActiveBlock)

/-- The dyadic bound holds for the paired block of every word. -/
example (w : List (Fin 3)) :
    1 / (6 * ((256 ^ w.length : ℕ) : ℝ))
      ≤ |(Complex.normSq (searchActiveBlock w 1 0) : ℝ) - 1 / 3| :=
  active_probability_lower_bound w

/-- The Boolean certificate pins the label-one probability of the paired block to the sine
coordinate of the certified rotation. -/
example (c s d ε : ℚ) (w : List (Fin 3)) (hd : (0 : ℝ) < d)
    (hcs : (c : ℝ) ^ 2 + (s : ℝ) ^ 2 = (d : ℝ) ^ 2)
    (hε : (0 : ℝ) ≤ ε)
    (h : rotationCertificate c s d ε w = true) :
    |(Complex.normSq (searchActiveBlock w 1 0) : ℝ) - ((s : ℝ) / d) ^ 2| ≤ 2 * ε + ε ^ 2 :=
  rotationCertificate_active_probability c s d ε w hd hcs hε h

/-- The critical search is obstructed without any hypothesis on the returned word. -/
example (bound b : ℕ) (w : List (Fin 3))
    (h : findCertifiedRotation (doubledCayleyCos ((bisectHalfTangent (1 / 3 : ℚ) b).1))
      (doubledCayleySin ((bisectHalfTangent (1 / 3 : ℚ) b).1))
      (doubledCayleyDen ((bisectHalfTangent (1 / 3 : ℚ) b).1)) (1 / (2 : ℚ) ^ b) bound = some w) :
    b < 6 + 8 * w.length :=
  (critical_findCertifiedRotation_obstruction bound b w h).1

/-- The first word that the exact certificate of the critical root probability accepts at three
bits is `HTHDHTHTHTHD`, found by a probe script in exact integer arithmetic.  Its
acceptance is recorded there; a kernel decision of the twelve-letter certificate gets stuck in the
rational comparison of `qnonneg` and is left to a later session.  The obstruction below is what
the compiler pays for that word whenever the search returns it. -/
example (bound : ℕ)
    (h : findCertifiedRotation (doubledCayleyCos ((bisectHalfTangent (1 / 3 : ℚ) 3).1))
      (doubledCayleySin ((bisectHalfTangent (1 / 3 : ℚ) 3).1))
      (doubledCayleyDen ((bisectHalfTangent (1 / 3 : ℚ) 3).1)) (1 / (2 : ℚ) ^ 3) bound =
        some [0, 1, 2, 0, 1, 2, 1, 2, 1, 2, 1, 2]) :
    3 < 6 + 8 * 12 :=
  (critical_findCertifiedRotation_obstruction bound 3 _ h).1

/-- The word emitted for the critical node is an obstructed first hit of the search. -/
example (depth : ℕ) (ws : List FiniteGateCode)
    (h : boundedRotation (1 / 3 : ℚ) 3 depth 0 1 = some ws) :
    ∃ v : List (Fin 3), ws = pairedWord 0 1 (searchWordCore v) ∧ 3 < 6 + 8 * v.length ∧
      3 ^ v.length + 1 ≤ 2 * nativeRotationCertificateTests
        (doubledCayleyCos ((bisectHalfTangent (1 / 3 : ℚ) 3).1))
        (doubledCayleySin ((bisectHalfTangent (1 / 3 : ℚ) 3).1))
        (doubledCayleyDen ((bisectHalfTangent (1 / 3 : ℚ) 3).1)) (1 / (2 : ℚ) ^ 3) depth := by
  obtain ⟨v, _, hw, hlen, hcount⟩ := critical_boundedRotation_obstruction 3 depth 0 1 ws h
  exact ⟨v, hw, hlen, hcount⟩

end QuantumAlgorithmResearchTests.G14SprintActiveObstructionRegression
