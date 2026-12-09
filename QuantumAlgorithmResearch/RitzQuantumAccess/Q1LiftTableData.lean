import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGBilinearQuotientData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerRitzLiftData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedDivisionData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedMultiplicationData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath

/-!
# Actual assembly of the twelve Ritz lift words and shared denominator

Only the original four scalar words are supplied. A full signed sum and two
full products feed all output selectors, including static low-zero shifts.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
set_option autoImplicit false

def q1LiftTableWidth (w q : ℕ) : ℕ := 2*w+q+1

def q1LiftRaw (w n : ℕ) (s : Fin 4) : Fin (w+1) → Fin (4*(w+1)+n) :=
  fun j => ⟨s.val*(w+1)+j.val,by have := s.isLt; have := j.isLt; nlinarith⟩

def q1LiftSum (w : ℕ) : BooleanDAGWord (4*(w+1)) (w+2) :=
  booleanDAGAppendWord (.nil : BooleanDAG (4*(w+1)) 0)
    (booleanSignedPairSelect w (q1LiftRaw w 0 0) (q1LiftRaw w 0 1)) (booleanWordSignedAddProgram w)

def q1LiftProduct0 (w : ℕ) : BooleanDAGWord (4*(w+1)) (2*w+1) :=
  let p := q1LiftSum w
  booleanDAGAppendWord p.graph
    (booleanSignedPairSelect w (q1LiftRaw w p.nodes 1) (q1LiftRaw w p.nodes 3)) (booleanWordSignedMulProgram w)

def q1LiftProduct1 (w : ℕ) : BooleanDAGWord (4*(w+1)) (2*w+1) :=
  let p := q1LiftProduct0 w
  booleanDAGAppendWord p.graph
    (booleanSignedPairSelect w (q1LiftRaw w p.nodes 0) (q1LiftRaw w p.nodes 2)) (booleanWordSignedMulProgram w)

def q1LiftTableProgram (w q : ℕ) : BooleanDAGWord (4*(w+1)) (13*(q1LiftTableWidth w q+1)) :=
  let M := 4*(w+1)
  let p := q1LiftSum w
  let c₀ := q1LiftProduct0 w
  let c₁ := q1LiftProduct1 w
  let c0 : Fin (2*w+1) → Fin (M+c₁.nodes) := fun j =>
    Fin.castLE (by change M+c₀.nodes ≤ M+(c₀.nodes+(booleanWordSignedMulProgram w).nodes); omega) (c₀.output j)
  let g₀ := c₁.graph.snoc (.neg (c0 (Fin.last (2*w))))
  let g := g₀.snoc (.neg (Fin.castLE (by omega : M+c₁.nodes ≤ M+(c₁.nodes+1)) (c₁.output (Fin.last (2*w)))))
  let Z : Fin (M+(c₁.nodes+1+1)) :=
    Fin.castLE (by change M+p.nodes ≤ M+(p.nodes+(booleanWordSignedMulProgram w).nodes+
      (booleanWordSignedMulProgram w).nodes+1+1); omega) p.zero
  let S : Fin (w+2) → Fin (M+(c₁.nodes+1+1)) := fun j =>
    Fin.castLE (by change M+p.nodes ≤ M+(p.nodes+(booleanWordSignedMulProgram w).nodes+
      (booleanWordSignedMulProgram w).nodes+1+1); omega) (p.output j)
  let U := q1LiftTableWidth w q
  let K := booleanSignedWordPadTo (w+1+q) U (by dsimp [U,q1LiftTableWidth]; omega) Z
    (booleanSignedWordShift (w+1) q Z S)
  let A : Fin (2*w+1) → Fin (M+(c₁.nodes+1+1)) := fun j =>
    if hj : j.val < 2*w then Fin.castLE (by omega) (c0 (Fin.castSucc ⟨j.val,hj⟩))
    else ⟨M+c₁.nodes,by omega⟩
  let B : Fin (2*w+1) → Fin (M+(c₁.nodes+1+1)) := fun j =>
    if hj : j.val < 2*w then Fin.castLE (by omega) (c₁.output (Fin.castSucc ⟨j.val,hj⟩))
    else ⟨M+c₁.nodes+1,by omega⟩
  let C₀ := booleanSignedWordPadTo (2*w) U (by dsimp [U,q1LiftTableWidth]; omega) Z A
  let C₁ := booleanSignedWordPadTo (2*w) U (by dsimp [U,q1LiftTableWidth]; omega) Z B
  ⟨c₁.nodes+1+1,g,(fun j =>
    let slot := j.val/(U+1)
    let bit : Fin (U+1) := ⟨j.val%(U+1),Nat.mod_lt _ (by omega)⟩
    if slot=0 then C₀ bit else if slot=1 then C₁ bit
    else if slot=3 ∨ slot=7 ∨ slot=11 ∨ slot=12 then K bit else Z),Z⟩

def q1LiftInputValue (w : ℕ) (x : Reg (4*(w+1))) (s : Fin 4) : ℤ :=
  booleanWordSignedValue w (fun j => x (q1LiftRaw w 0 s j.castSucc)) (x (q1LiftRaw w 0 s (Fin.last w)))

def q1LiftTableResult (w q : ℕ) (x : Reg (4*(w+1))) : Reg (13*(q1LiftTableWidth w q+1)) :=
  fun j => booleanDAGValue (q1LiftTableProgram w q).graph x ((q1LiftTableProgram w q).output j)

def q1LiftTableValue (w q : ℕ) (x : Reg (4*(w+1))) (s : Fin 13) : ℤ :=
  let U := q1LiftTableWidth w q
  let a : Reg (U+1) := fun j => q1LiftTableResult w q x
    ⟨s.val*(U+1)+j.val,by have := s.isLt; have := j.isLt; nlinarith⟩
  booleanWordSignedValue U (fun j => a j.castSucc) (a (Fin.last U))

def q1LiftEntrySlot (i : Fin 2 × Fin 2) (k : Fin 3) : Fin 13 :=
  ⟨3*(2*i.1.val+i.2.val)+k.val,by have := i.1.isLt; have := i.2.isLt; have := k.isLt; omega⟩

end QuantumAlgorithmResearch.RitzQuantumAccess
