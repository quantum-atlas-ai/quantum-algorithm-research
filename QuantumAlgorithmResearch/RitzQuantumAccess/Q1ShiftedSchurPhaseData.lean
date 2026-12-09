import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodePhase
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

/-! Actual internal phase word, separate from a complete column factory.

Physical placement: first n wires are the original LSB k; second n are
explicit clean copy scratch; old parity0 is logical tag low bit b0 and old
parity1 is logical tag high bit b1. Thus 01 is endpoint z, 10 difference.
The actual CNOT b0->b1 gives p=(b0,b1 xor b0), not (b0 xor b1,b0).
Copied k0=k1 makes its phase correct: 01 -> p11 -> exp(2*pi*i*k/N),
10 -> p01 -> exp(pi*i*k/N). After toggles/copies are uncomputed, the final
Rz(pi/2) is on original b1, giving i on the difference row only.
Tag 11 receives phase i*halfz as a total unitary extension. The intended
three-row target assigns it zero amplitude; no PREP word is defined here.

All scratch is physical in this word; no free scalar/phase oracle occurs.
The clean-input action is proved in Q1ShiftedSchurPhaseClean using the existing
full raw matrix of the original phase word and its actual adjoint. Arbitrary
dirty copy scratch is not claimed to have the clean-column phase semantics.
External controls and wire-context transport require their own actual tables
and charges; the ledger below is for this exact internal phase word.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false

/-- Physical copies; the second frequency bank must begin at zero. -/
def q1ShiftedSchurPhaseCopySteps (n : ℕ) :
    List (ReflectionGate (q1NodalNewNodePhaseWidth n)) :=
  (List.finRange n).map (fun j => .inr
    (q1NodalNewNodePhaseFrequencyWire n 0 j,q1NodalNewNodePhaseFrequencyWire n 1 j))

/-- Actual low-tag-controlled XOR on the high tag, charged in both directions. -/
def q1ShiftedSchurPhaseTagSteps (n : ℕ) :
    List (ReflectionGate (q1NodalNewNodePhaseWidth n)) :=
  [.inr (q1NodalNewNodePhaseParityWire n 0,q1NodalNewNodePhaseParityWire n 1)]

noncomputable def q1ShiftedSchurPhaseSteps (n : ℕ) :
    List (ReflectionGate (q1NodalNewNodePhaseWidth n)) :=
  q1ShiftedSchurPhaseCopySteps n ++ q1ShiftedSchurPhaseTagSteps n ++
    reflectionAdjoint (q1NodalNewNodePhaseSteps n) ++ q1ShiftedSchurPhaseTagSteps n ++
    reflectionAdjoint (q1ShiftedSchurPhaseCopySteps n) ++
    [.inl (q1NodalNewNodePhaseParityWire n 1,Rz (Real.pi/2))]

/-- k is LSB-first, tag 0 is b0 (endpoint), tag 1 is b1 (difference).
This encoder includes the actual clean copy bank; no implicit preparation. -/
def q1ShiftedSchurPhaseInput (n : ℕ) (k : Reg n) (tag : Reg 2) :
    Reg (q1NodalNewNodePhaseWidth n) := fun j =>
  if h : j.val < n then k ⟨j.val,h⟩
  else if j.val < 2*n then false
  else if j.val = 2*n then tag 0 else tag 1

theorem q1_shifted_schur_phase_length (n : ℕ) :
    (q1ShiftedSchurPhaseSteps n).length = 12*n+3 := by
  have ho := (q1_nodal_new_node_phase_resources.1 n).2.2.2.2.1
  simp only [q1ShiftedSchurPhaseSteps,List.length_append,
    reflectionAdjoint_length,q1ShiftedSchurPhaseCopySteps,List.length_map,
    List.length_finRange,q1ShiftedSchurPhaseTagSteps,List.length_singleton]
  rw [ho]
  omega

-- Next exact semantic obligation, intentionally not supplied as an input:
-- Run 1 (reflectionCompile (q1ShiftedSchurPhaseSteps n))
--   (Ket (q1ShiftedSchurPhaseInput n k tag)) =
-- phase(k,tag) • Ket (q1ShiftedSchurPhaseInput n k tag),
-- where phase on tag00/01/10 is 1/z/(i*halfz). It must also prove all copy
-- scratch restored, preserve any actual external controls/spectators, and
-- bind legality/unitarity/QueryCount=0/GateCount=12n+3 to this same word.

end QuantumAlgorithmResearch.RitzQuantumAccess
