import Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteGatePhaseBoundary
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath

/-!
# Frozen fixed-word backend checkpoint

Only fixed H/T letters are stored, in head-first execution order. This is a
single trine-rotation backend test for the already specified contextual Gibbs
step, not a new coupling family or a uniform finite-precision compiler.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord

set_option autoImplicit false

/-- `false` is H; `true` is T. No real-valued matrix is part of the syntax. -/
def code (wire : ℕ) (letter : Bool) : FiniteGateCode :=
  if letter then .t wire else .h wire

/-- The literal proposed 92-letter word, executing from left to right. -/
def trineWord : List Bool :=
  [false, true, false, true, false, true, false, true,
   false, true, true, true, false, true, false, true, true, true,
   false, true, true, true, false, true, false, true, true, true,
   false, true, true, true, false, true, false, true, false, true,
   false, true, false, true, false, true, true, true, false, true,
   false, true, false, true, false, true, false, true, false, true,
   false, true, true, true, false, true, true, true, false, true,
   false, true, false, true, false, true, true, true, false, true,
   false, true, false, true, false, true, false, true, true, true,
   false, true, false, true]

/-- Fixed single-qubit interpretation; H and T have their library matrices. -/
noncomputable def letterMatrix (letter : Bool) : Matrix Bool Bool ℂ :=
  if letter then tGate else Hadamard

/-- Actual head-first product of the literal one-qubit letters. -/
noncomputable def wordMatrix (word : List Bool) : Matrix Bool Bool ℂ :=
  word.foldl (fun A letter => letterMatrix letter * A) 1

/-- The exact textbook Ry(2π/3), written algebraically for reliable certification. -/
noncomputable def trineTarget : Matrix Bool Bool ℂ := fun i j =>
  if i = j then 1 / 2
  else if i then (Real.sqrt 3 : ℂ) / 2 else -(Real.sqrt 3 : ℂ) / 2

/-- Finite two-wire gadget: CNOT, paid adjoint word, CNOT, word. -/
def controlledWord (word : List Bool) : List FiniteGateCode :=
  [.cx 0 1] ++ finiteWordAdjoint (word.map (code 1)) ++
    [.cx 0 1] ++ word.map (code 1)

/-- Genuine controlled matrix, keeping all control coherences. -/
noncomputable def controlledMatrix (A : Matrix Bool Bool ℂ) :
    Matrix (Reg 2) (Reg 2) ℂ := fun x y =>
  if x 0 = y 0 then
    if x 0 then A (x 1) (y 1) else if x 1 = y 1 then 1 else 0
  else 0

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
