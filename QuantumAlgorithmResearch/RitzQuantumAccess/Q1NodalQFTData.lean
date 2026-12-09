import QuantumAlgorithmResearch.RitzQuantumAccess.Q1LSBQFTData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectRitzData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContext
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# Actual two-axis nodal Fourier data

Two copies of the actual G102 word are moved to disjoint coordinates. No
tensor-product matrix is installed as a gate. The reverse adjoint is a
second actual word with its own full charge.

Node ports are literal LSB basis words. Alias ports put each n-bit coarse
frequency in the low wires and its alias bit in wire n. The latter is a
Fourier alias, not the nodal fine-parity bit. All circuit words depend only
on n and static injective wire placements; spectator contexts occur only
in the mathematical success ports and do not select instructions.

This is the existing exact derived-dyadic U(2)+CNOT model, with no fixed
finite universal synthesis, arbitrary-unitary oracle, or machine-clock claim.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
set_option autoImplicit false

/-- Addition form matches the actual two-coordinate physical split. -/
def q1NodalQFTWidth (n : ℕ) : ℕ := (n+1)+(n+1)

def q1NodalQFTSplit (n : ℕ) : Reg (q1NodalQFTWidth n) ≃ Reg (n+1) × Reg (n+1) :=
  regAppendEquiv (n+1) (n+1)

noncomputable def q1NodalQFTFirstWires (n : ℕ) : Fin (n+1) ↪ Fin (q1NodalQFTWidth n) :=
  knownPrefixWires (n+1) (n+1)

def q1NodalQFTSecondWires (n : ℕ) : Fin (n+1) ↪ Fin (q1NodalQFTWidth n) :=
  ⟨Fin.natAdd (n+1), by
    intro i j h
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val h)⟩

/-- First coordinate's actual mapped word, then the second coordinate's word. -/
noncomputable def q1NodalQFTSteps (n : ℕ) : List (ReflectionGate (q1NodalQFTWidth n)) :=
  (q1LSBQFTSteps (n+1)).map (knownWireGateMap (q1NodalQFTFirstWires n)) ++
    (q1LSBQFTSteps (n+1)).map (knownWireGateMap (q1NodalQFTSecondWires n))

noncomputable def q1NodalQFTAdjointSteps (n : ℕ) :
    List (ReflectionGate (q1NodalQFTWidth n)) :=
  reflectionAdjoint (q1NodalQFTSteps n)

/-- Literal existing fine-node labels; this definition does not load a state. -/
noncomputable def q1NodalQFTNodeWord (n : ℕ)
    (i : Fin (2*2^n) × Fin (2*2^n)) : Reg (q1NodalQFTWidth n) :=
  (q1NodalQFTSplit n).symm
    (booleanWordLSBFromNat (n+1) i.1.val, booleanWordLSBFromNat (n+1) i.2.val)

/-- Each axis stores k on its low n wires and e on its highest wire n. -/
noncomputable def q1NodalQFTAliasWord (n : ℕ) (a : Q1AliasCoords (2^n)) :
    Reg (q1NodalQFTWidth n) :=
  (q1NodalQFTSplit n).symm
    (Fin.snoc (booleanWordLSBFromNat n a.2.1.val) (decide (a.1.1.val=1)),
      Fin.snoc (booleanWordLSBFromNat n a.2.2.val) (decide (a.1.2.val=1)))

noncomputable def q1NodalQFTNodeFrame (n : ℕ) :
    Matrix (Reg (q1NodalQFTWidth n)) (Fin (2*2^n) × Fin (2*2^n)) ℂ :=
  fun x i => Qatlib.Foundations.PureStateMath.Ket (q1NodalQFTNodeWord n i) x

noncomputable def q1NodalQFTAliasFrame (n : ℕ) :
    Matrix (Reg (q1NodalQFTWidth n)) (Q1AliasCoords (2^n)) ℂ :=
  fun x a => Qatlib.Foundations.PureStateMath.Ket (q1NodalQFTAliasWord n a) x

/-- Move the same actual word to the eventual family's designated data wires. -/
noncomputable def q1NodalQFTLiftSteps (n : ℕ) {L : ℕ}
    (e : Fin (q1NodalQFTWidth n) ↪ Fin L) : List (ReflectionGate L) :=
  (q1NodalQFTSteps n).map (knownWireGateMap e)

noncomputable def q1NodalQFTLiftAdjointSteps (n : ℕ) {L : ℕ}
    (e : Fin (q1NodalQFTWidth n) ↪ Fin L) : List (ReflectionGate L) :=
  reflectionAdjoint (q1NodalQFTLiftSteps n e)

/-- Node success columns in any fixed outside context. -/
noncomputable def q1NodalQFTLiftNodeFrame (n : ℕ) {L : ℕ}
    (e : Fin (q1NodalQFTWidth n) ↪ Fin L) (s : Reg L) :
    Matrix (Reg L) (Fin (2*2^n) × Fin (2*2^n)) ℂ :=
  fun x i => Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e s (q1NodalQFTNodeWord n i)) x

/-- Alias success columns in that same literal outside context. -/
noncomputable def q1NodalQFTLiftAliasFrame (n : ℕ) {L : ℕ}
    (e : Fin (q1NodalQFTWidth n) ↪ Fin L) (s : Reg L) :
    Matrix (Reg L) (Q1AliasCoords (2^n)) ℂ :=
  fun x a => Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e s (q1NodalQFTAliasWord n a)) x

end QuantumAlgorithmResearch.RitzQuantumAccess
