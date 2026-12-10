module

import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncoding
import QuantumAlgorithmResearch.TrotterDissipation.Consumers
import QuantumAlgorithmResearch.TrotterDissipation.RationalHardFamily

/-! Check theorem visibility and definition unfolding from an ordinary module. -/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.MatrixAccess.RitzPipeline
open QuantumAlgorithmResearch.TrotterDissipation
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open scoped BigOperators

/-- Consume the fixed-time rational hard-family theorem through its public interface. -/
private theorem rational_family : RationalHardFamilySpecification := rational_hard_family

/-- Unfold ray preservation reached through the success-consumer import. -/
private theorem preserves_target_rays_unfold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : E ≃L[ℂ] E) (K : E →L[ℂ] E) :
    PreservesTargetRays M K ↔ ∀ x, ∃ c : ℂ, K x = c • M x := Iff.rfl

/-- Consume the unsigned word encoding law at arbitrary width. -/
private theorem ritz_word_encoding (w n : ℕ) : booleanWordLSBValue w (booleanWordEncode w n) = n % 2 ^ w :=
  boolean_word_encode_value w n
