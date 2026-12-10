module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintActiveObstruction
public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetupCompile
import all QuantumAlgorithmResearch.Concepts.BitWordCompiler.NativeRotationSearch
public import Qatlib.Concepts.GateVocabulary.FiniteGateDescription

/-!
# The critical word that the compiler emits is an obstructed first hit
-/

@[expose] public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintActiveObstruction

open Qatlib.Concepts.GateVocabulary.FiniteGateDescription (FiniteGateCode)
open QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup (boundedRotation pairedWord searchWordCore
  doubledCayleyCos doubledCayleySin doubledCayleyDen bisectHalfTangent)

/-- The word that `boundedRotation` emits for the critical root probability `1 / 3` at `b` bits
comes from the first hit of the obstructed search: its core `v` has `b < 6 + 8 |v|`, and the search
ran at least `(3 ^ |v| + 1) / 2` exact certificate tests. -/
theorem critical_boundedRotation_obstruction (b depth c t : ℕ) (ws : List FiniteGateCode)
    (h : boundedRotation (1 / 3 : ℚ) b depth c t = some ws) :
    ∃ v : List (Fin 3),
      findCertifiedRotation (doubledCayleyCos ((bisectHalfTangent (1 / 3 : ℚ) b).1))
        (doubledCayleySin ((bisectHalfTangent (1 / 3 : ℚ) b).1))
        (doubledCayleyDen ((bisectHalfTangent (1 / 3 : ℚ) b).1)) (1 / (2 : ℚ) ^ b) depth = some v ∧
      ws = pairedWord c t (searchWordCore v) ∧
      b < 6 + 8 * v.length ∧
      3 ^ v.length + 1 ≤ 2 * nativeRotationCertificateTests
        (doubledCayleyCos ((bisectHalfTangent (1 / 3 : ℚ) b).1))
        (doubledCayleySin ((bisectHalfTangent (1 / 3 : ℚ) b).1))
        (doubledCayleyDen ((bisectHalfTangent (1 / 3 : ℚ) b).1)) (1 / (2 : ℚ) ^ b) depth := by
  unfold boundedRotation at h
  split at h
  · rename_i hzero
    exact absurd hzero (by norm_num)
  · change (findCertifiedRotation (doubledCayleyCos ((bisectHalfTangent (1 / 3 : ℚ) b).1))
      (doubledCayleySin ((bisectHalfTangent (1 / 3 : ℚ) b).1))
      (doubledCayleyDen ((bisectHalfTangent (1 / 3 : ℚ) b).1)) (1 / (2 : ℚ) ^ b) depth).map
        (fun v => pairedWord c t (searchWordCore v)) = some ws at h
    cases he : findCertifiedRotation (doubledCayleyCos ((bisectHalfTangent (1 / 3 : ℚ) b).1))
      (doubledCayleySin ((bisectHalfTangent (1 / 3 : ℚ) b).1))
      (doubledCayleyDen ((bisectHalfTangent (1 / 3 : ℚ) b).1)) (1 / (2 : ℚ) ^ b) depth with
    | none =>
        rw [he] at h
        simp at h
    | some v =>
        rw [he] at h
        simp only [Option.map_some, Option.some.injEq] at h
        obtain ⟨hlen, hcount⟩ := critical_findCertifiedRotation_obstruction depth b v he
        exact ⟨v, rfl, h.symm, hlen, hcount⟩

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintActiveObstruction
