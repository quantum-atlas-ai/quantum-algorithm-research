import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanControlBits
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! The serialized controller state does not
contain the static word configuration. One fixed pure bits-to-bits function
therefore cannot implement the repeat transition for every static word.
This is not a claim about a configurable machine or a paid config packet. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanConfigurationGap
set_option autoImplicit false
open RegisteredScanController


def before : State 1 := initial 1

def after (W : List FiniteGateCode) : State 1 :=
  .running [.word W, .erase [], .word [], .repeat 0]

def hadamardWord : List FiniteGateCode := [.h 0]
def bitFlipWord : List FiniteGateCode := [.x 0]

/-- The stored state and its bit representation are identical in the two
configurations; the actual repeat transition inserts the supplied word. -/
theorem advance_repeat (W : List FiniteGateCode) :
    advance W ([] : List (Fin 1)) [] before none = .ok (.silent, after W) := rfl

/-- A closed finite calculation distinguishes the successor bit strings.
No general state-codec injectivity or raw-machine uniqueness is assumed. -/
theorem successor_bits_differ :
    RegisteredScanControlBits.state (after hadamardWord) ≠
      RegisteredScanControlBits.state (after bitFlipWord) := by
  decide

/-- The very same repeat-state input has two different correctly computed
successor encodings when the omitted static configuration changes. -/
theorem repeat_step_counterexample :
    ∃ sH sX : State 1,
      RegisteredScanControlBits.state sH = RegisteredScanControlBits.state sX ∧
      advance hadamardWord ([] : List (Fin 1)) [] sH none =
        .ok (.silent, after hadamardWord) ∧
      advance bitFlipWord ([] : List (Fin 1)) [] sX none =
        .ok (.silent, after bitFlipWord) ∧
      RegisteredScanControlBits.state (after hadamardWord) ≠
        RegisteredScanControlBits.state (after bitFlipWord) := by
  exact ⟨before, before, rfl, advance_repeat hadamardWord,
    advance_repeat bitFlipWord, successor_bits_differ⟩

/-- The function is quantified before the static configuration. Its required
outputs are computed by the actual repeat successor, not supplied as an
external correctness certificate. Width one already gives the obstruction. -/
theorem no_state_only_repeat_function :
    ¬ ∃ F : Bits → Bits, ∀ W : List FiniteGateCode,
      F (RegisteredScanControlBits.state before) =
        RegisteredScanControlBits.state (after W) := by
  rintro ⟨F, hF⟩
  have hH := hF hadamardWord
  have hX := hF bitFlipWord
  exact successor_bits_differ (hH.symm.trans hX)

/-- Reversing the request protocol cannot restore the missing configuration. -/
theorem no_reversed_state_only_repeat_function :
    ¬ ∃ F : Bits → Bits, ∀ W : List FiniteGateCode,
      F (RegisteredScanControlBits.state before).reverse =
        RegisteredScanControlBits.state (after W) := by
  rintro ⟨F, hF⟩
  exact successor_bits_differ ((hF hadamardWord).symm.trans (hF bitFlipWord))

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanConfigurationGap
