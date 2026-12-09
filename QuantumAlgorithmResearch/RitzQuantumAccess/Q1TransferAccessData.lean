import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TransferShiftData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1BooleanDAGThresholdShiftData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath

/-!
# Actual one-dimensional periodic Q1 transfer word and coordinate frames

These are the execution objects and coordinate embeddings for G100. Their
isometry, actual corner and full basis semantics are separate proof obligations.
No semantic or resource proposition is stored in a data structure.

The time-ordered word is H_p, H_a, controlled cyclic decrement, H_a. The two
rectangular frames use the physical data wires directly: the right frame fixes
both controls to false, and the left frame fixes only a to false while retaining
p as the fine-node parity. Thus the fine node is `2*j+p`, not `p*N+j`.

`booleanWordLSBFromNat` labels logical basis columns mathematically. It is not
an arbitrary-data loader, a new state-preparation oracle, or an implemented
permutation between the physical and alias layouts. Width and the original
borrow workspace are exactly those of the controlled-decrement word.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false

/-- The coarse grid has exactly one node per `n`-bit word, including `n=0`. -/
def q1TransferAccessNodes (n : ℕ) : ℕ := 2^n

/-- Logical basis labels for the already designated LSB-first physical data wires. -/
noncomputable def q1TransferAccessWord (n : ℕ) (j : Fin (q1TransferAccessNodes n)) :
    Reg n := booleanWordLSBFromNat n j.val

/-- The same clean-borrow basis layout certified by the actual shift program. -/
noncomputable def q1TransferAccessNode (n : ℕ) (a p : Bool)
    (j : Fin (q1TransferAccessNodes n)) : Reg (q1TransferShiftWidth n) :=
  q1TransferShiftInput n a p (q1TransferAccessWord n j)

/-- The cyclic predecessor used by the explicit full-state certificate. -/
def q1TransferAccessPred (n : ℕ) (j : Fin (q1TransferAccessNodes n)) :
    Fin (q1TransferAccessNodes n) :=
  ⟨(j.val+2^n-1) % 2^n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩

/-- The actual physical fine-node order: coarse `j`, then parity `p`. -/
def q1TransferAccessFineIndex (n : ℕ) (p : Bool)
    (j : Fin (q1TransferAccessNodes n)) : Fin (2*q1TransferAccessNodes n) :=
  ⟨2*j.val+(if p then 1 else 0), by
    have hj := j.isLt
    cases p <;> dsimp <;> omega⟩

/-- The coarse node at the left endpoint of a physical fine-grid interval. -/
def q1TransferAccessCoarseFloor (n : ℕ) (i : Fin (2*q1TransferAccessNodes n)) :
    Fin (q1TransferAccessNodes n) :=
  ⟨i.val/2, by have := i.isLt; omega⟩

/-- Left success columns retain the physical parity bit and require clean borrow. -/
noncomputable def q1TransferAccessLeftNode (n : ℕ)
    (i : Fin (2*q1TransferAccessNodes n)) : Reg (q1TransferShiftWidth n) :=
  q1TransferAccessNode n false (decide (i.val % 2 = 1))
    (q1TransferAccessCoarseFloor n i)

/-- The coarse input frame fixes a=p=false and the original borrow word to zero. -/
noncomputable def q1TransferAccessRightFrame (n : ℕ) :
    Matrix (Reg (q1TransferShiftWidth n)) (Fin (q1TransferAccessNodes n)) ℂ :=
  fun y j => Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessNode n false false j) y

/-- The fine output frame fixes a=false, retaining data and parity as physical nodes. -/
noncomputable def q1TransferAccessLeftFrame (n : ℕ) :
    Matrix (Reg (q1TransferShiftWidth n)) (Fin (2*q1TransferAccessNodes n)) ℂ :=
  fun y i => Qatlib.Foundations.PureStateMath.Ket (q1TransferAccessLeftNode n i) y

/-- The actual local word, in execution order. No additional loader or permutation. -/
noncomputable def q1TransferAccessSteps (n : ℕ) :
    List (ReflectionGate (q1TransferShiftWidth n)) :=
  [Sum.inl (q1TransferShiftPWire n, Hadamard),
    Sum.inl (q1TransferShiftAWire n, Hadamard)] ++
  q1TransferShiftSteps n ++ [Sum.inl (q1TransferShiftAWire n, Hadamard)]

/-- The computable finite-tag word for exactly the same four chronological blocks. -/
def q1TransferAccessCodes (n : ℕ) : List FiniteGateCode :=
  [.h 1, .h 0] ++ q1TransferShiftCodes n ++ [.h 0]

end QuantumAlgorithmResearch.RitzQuantumAccess
