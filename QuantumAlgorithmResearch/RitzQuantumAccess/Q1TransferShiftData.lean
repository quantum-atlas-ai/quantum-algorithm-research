import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath

/-!
# Finite local word for the periodic Q1 controlled cyclic decrement

The gate and finite-tag lists below are the execution objects frozen for
G98/G99. Correctness and resource bounds are separate proof obligations.

Register layout: arbitrary controls `a,p`, an `n`-bit LSB-first data word,
then `n` initially false borrow bits. The intended action is decrement modulo `2^n` when both controls are true,
with every borrow bit restored; G99 separately certifies that action.
At `n=0` its actual word is empty, on the two-control register.

This first consumer is the periodic reduced Q1 transfer circuit. Gate length is separate from a machine clock or the bit cost of generating
the word description.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators
set_option autoImplicit false

/-- Two controls, `n` data bits, and `n` reusable initially clean borrow bits. -/
def q1TransferShiftWidth (n : ℕ) : ℕ := 2 + 2*n

abbrev q1TransferShiftAWire (n : ℕ) : Fin (q1TransferShiftWidth n) :=
  ⟨0, by unfold q1TransferShiftWidth; omega⟩

abbrev q1TransferShiftPWire (n : ℕ) : Fin (q1TransferShiftWidth n) :=
  ⟨1, by unfold q1TransferShiftWidth; omega⟩

abbrev q1TransferShiftDataWire (n : ℕ) (i : Fin n) :
    Fin (q1TransferShiftWidth n) :=
  ⟨2+i.val, by unfold q1TransferShiftWidth; have := i.isLt; omega⟩

abbrev q1TransferShiftBorrowWire (n : ℕ) (i : Fin n) :
    Fin (q1TransferShiftWidth n) :=
  ⟨2+n+i.val, by unfold q1TransferShiftWidth; have := i.isLt; omega⟩

/-- A fully specified basis state, with arbitrary contents in every register. -/
def q1TransferShiftBasis (n : ℕ) (a p : Bool) (x c : Reg n) :
    Reg (q1TransferShiftWidth n) := fun k =>
  if ha : k.val = 0 then a else if hp : k.val = 1 then p else
  if h : k.val < 2+n then x ⟨k.val-2, by omega⟩ else
    c ⟨k.val-(2+n), by unfold q1TransferShiftWidth at k; have := k.isLt; omega⟩

/-- Only borrow is initialized; the controls and data are arbitrary. -/
def q1TransferShiftInput (n : ℕ) (a p : Bool) (x : Reg n) :
    Reg (q1TransferShiftWidth n) :=
  q1TransferShiftBasis n a p x (fun _ => false)

/-- The borrow entering bit `i`, computed directly from the original data. -/
def q1TransferShiftBorrow (n : ℕ) (a p : Bool) (x : Reg n) (i : Fin n) : Bool :=
  (a && p) && decide (∀ j : Fin n, j.val < i.val → x j = false)

/-- A computable bit-level specification, rather than a word re-encoding. -/
def q1TransferShiftOutput (n : ℕ) (a p : Bool) (x : Reg n) : Reg n :=
  fun i => x i ^^ q1TransferShiftBorrow n a p x i

/-- Seed `c₀=a AND p`; also used at the end to restore `c₀=false`. -/
noncomputable def q1TransferShiftSeedSteps (n : ℕ) (hn : 0 < n) :
    List (ReflectionGate (q1TransferShiftWidth n)) :=
  toffoliLocalSteps (q1TransferShiftAWire n) (q1TransferShiftPWire n)
    (q1TransferShiftBorrowWire n ⟨0, hn⟩)

/-- Fill the next borrow before modifying this original data bit. -/
noncomputable def q1TransferShiftForwardStage (n : ℕ) (i : Fin (n-1)) :
    List (ReflectionGate (q1TransferShiftWidth n)) :=
  let j : Fin n := ⟨i.val, by have := i.isLt; omega⟩;
  let k : Fin n := ⟨i.val+1, by have := i.isLt; omega⟩;
  [Sum.inl (q1TransferShiftDataWire n j, PauliX)] ++
    toffoliLocalSteps (q1TransferShiftBorrowWire n j)
      (q1TransferShiftDataWire n j) (q1TransferShiftBorrowWire n k) ++
    [Sum.inl (q1TransferShiftDataWire n j, PauliX),
     Sum.inr (q1TransferShiftBorrowWire n j, q1TransferShiftDataWire n j)]

/-- Once the data has changed, `c_(i+1)=c_i AND output_i` cleans the borrow. -/
noncomputable def q1TransferShiftBackwardStage (n : ℕ) (i : Fin (n-1)) :
    List (ReflectionGate (q1TransferShiftWidth n)) :=
  let j : Fin n := ⟨i.val, by have := i.isLt; omega⟩;
  let k : Fin n := ⟨i.val+1, by have := i.isLt; omega⟩
  toffoliLocalSteps (q1TransferShiftBorrowWire n j)
    (q1TransferShiftDataWire n j) (q1TransferShiftBorrowWire n k)

/-- The actual time-ordered elementary list; every Toffoli is fifteen gates. -/
noncomputable def q1TransferShiftSteps (n : ℕ) :
    List (ReflectionGate (q1TransferShiftWidth n)) :=
  if hn : n = 0 then [] else
    q1TransferShiftSeedSteps n (by omega) ++
    (List.finRange (n-1)).flatMap (q1TransferShiftForwardStage n) ++
    [Sum.inr (q1TransferShiftBorrowWire n ⟨n-1, by omega⟩,
      q1TransferShiftDataWire n ⟨n-1, by omega⟩)] ++
    ((List.finRange (n-1)).reverse).flatMap (q1TransferShiftBackwardStage n) ++
    q1TransferShiftSeedSteps n (by omega)

/-- The same exact fifteen elementary tags, with no matrix inside the syntax. -/
def q1TransferShiftToffoliCodes (a b t : ℕ) : List FiniteGateCode :=
  [.h t, .cx b t, .tdg t, .cx a t, .t t, .cx b t, .tdg t,
   .cx a t, .t b, .t t, .h t, .cx a b, .t a, .tdg b, .cx a b]

def q1TransferShiftForwardCodes (n : ℕ) (i : Fin (n-1)) : List FiniteGateCode :=
  [.x (2+i.val)] ++
    q1TransferShiftToffoliCodes (2+n+i.val) (2+i.val) (2+n+(i.val+1)) ++
    [.x (2+i.val), .cx (2+n+i.val) (2+i.val)]

def q1TransferShiftBackwardCodes (n : ℕ) (i : Fin (n-1)) : List FiniteGateCode :=
  q1TransferShiftToffoliCodes (2+n+i.val) (2+i.val) (2+n+(i.val+1))

/-- A computable finite word generated only from `n`; no truth table is used. -/
def q1TransferShiftCodes (n : ℕ) : List FiniteGateCode :=
  if n = 0 then [] else
    q1TransferShiftToffoliCodes 0 1 (2+n) ++
    (List.finRange (n-1)).flatMap (q1TransferShiftForwardCodes n) ++
    [.cx (2+n+(n-1)) (2+(n-1))] ++
    ((List.finRange (n-1)).reverse).flatMap (q1TransferShiftBackwardCodes n) ++
    q1TransferShiftToffoliCodes 0 1 (2+n)

/-- Mathematical linear embedding of arbitrary control/data amplitudes. -/
noncomputable def q1TransferShiftEmbed (n : ℕ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × Bool × Reg n)) : Qatlib.Foundations.PureStateMath.QState (Reg (q1TransferShiftWidth n)) :=
  ∑ z : Bool × Bool × Reg n, ψ z • Qatlib.Foundations.PureStateMath.Ket (q1TransferShiftInput n z.1 z.2.1 z.2.2)

end QuantumAlgorithmResearch.RitzQuantumAccess
