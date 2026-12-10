module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintObstructionBridge
public import QuantumAlgorithmResearch.Concepts.BitWordCompiler.NativeRotationSearch
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-! # Strict consumers of the dyadic length lower bound for the Public Clifford+T alphabet -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.G14SprintObstructionRegression

open QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintObstruction
open QuantumAlgorithmResearch.LCHSNormalizedPreparation (findCertifiedRotation nativeRotationCertificateTests
  nativeRotationCertificateTests_of_some)
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo.SU2 (ctEval)

/-- The lower bound instantiates on a concrete three-letter word of the Public alphabet. -/
example : 1 / (6 * (((4 ^ 3 : ℕ) : ℝ)) ^ 2)
    ≤ |(Complex.normSq (ctEval [0, 1, 2] 0 0) : ℝ) - 1 / 3| :=
  ctEval_probability_lower_bound [0, 1, 2]

/-- The empty word has first-column probability one. It cannot meet the certified error at
fourteen precision bits, because that would force `2 ^ 14 ≤ 36`. -/
example : ¬ |(Complex.normSq (ctEval [] 0 0) : ℝ) - 1 / 3| ≤ 6 / ((2 ^ 14 : ℕ) : ℝ) := by
  intro h
  have hlen := ctEval_certified_length_lower_bound [] 14 h
  norm_num [List.length_nil] at hlen

/-- A single Hadamard has first-column probability one half. It cannot meet the certified error
at fifteen precision bits, because that would force `2 ^ 15 ≤ 36 * 2 ^ 4`. -/
example : ¬ |(Complex.normSq (ctEval [0] 0 0) : ℝ) - 1 / 3| ≤ 6 / ((2 ^ 15 : ℕ) : ℝ) := by
  intro h
  have hlen := ctEval_certified_length_lower_bound [0] 15 h
  norm_num [List.length_cons, List.length_nil] at hlen

/-- The two bounds compose on an actual search result.  A word that `findCertifiedRotation`
returns and that meets the certified probability error at `b` bits has length at least
`(b - 5) / 4`, and the search tested at least `(3 ^ ℓ + 1) / 2` candidates before finding it. -/
example (c s d ε : ℚ) (bound b : ℕ) (w : List (Fin 3))
    (h : findCertifiedRotation c s d ε bound = some w)
    (hb : |(Complex.normSq (ctEval w 0 0) : ℝ) - 1 / 3| ≤ 6 / ((2 ^ b : ℕ) : ℝ)) :
    b < 6 + 4 * w.length ∧
      3 ^ w.length + 1 ≤ 2 * nativeRotationCertificateTests c s d ε bound :=
  ⟨ctEval_certified_length_lower_bound' w b hb,
    nativeRotationCertificateTests_of_some c s d ε bound w h⟩

end QuantumAlgorithmResearchTests.G14SprintObstructionRegression
