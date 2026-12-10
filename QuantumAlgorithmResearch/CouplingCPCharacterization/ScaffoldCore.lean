import QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWordSemantics
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Actual Clifford/T scaffold primitives used by the frozen contextual program

These are exactly the finite instruction recipes emitted by the existing
contextual_step_check.py, not new unit-cost gates or synthesis assumptions.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
set_option autoImplicit false

/-- The standard fifteen fixed instructions used for each Boolean AND update. -/
def toffoliCode (a b t : ℕ) : List FiniteGateCode :=
  [.h t, .cx b t, .tdg t, .cx a t, .t t, .cx b t, .tdg t,
   .cx a t, .t b, .t t, .h t, .cx a b, .t a, .tdg b, .cx a b]

/-- B=S H T H S† is projective Ry(π/4), in head-first order. -/
def quarterWord (t : ℕ) : List FiniteGateCode :=
  [.tdg t, .tdg t, .h t, .t t, .h t, .t t, .t t]

/-- Exact controlled H via B Z B†, with the SAME paid adjoint word. -/
def controlledHCode (c t : ℕ) : List FiniteGateCode :=
  finiteWordAdjoint (quarterWord t) ++ [.h t, .cx c t, .h t] ++ quarterWord t

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
