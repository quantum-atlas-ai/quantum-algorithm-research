import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGRootData
import Mathlib.Tactic.Linarith
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Exact node counts for the pinned arithmetic graphs used by registered
rotations. These natural-number recurrences do not construct a graph. Their
equalities to the actual constructors justify using them for layout sizes;
they do not replace, or give a running-time bound for, graph construction. -/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredNodeCounts
set_option autoImplicit false

/-- One constant-zero node, then the actual AND and full-carry adder bills. -/
def mulPrefixNodes (w : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => mulPrefixNodes w i+w+(5*(w+i)+1)

def mulNodes (w : ℕ) : ℕ := mulPrefixNodes w w

theorem mulPrefix_nodes (w i : ℕ) (hi : i≤w) :
    (booleanWordMulPrefix w i hi).nodes=mulPrefixNodes w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (booleanWordMulPrefix w i (by omega)).nodes+w+(5*(w+i)+1)=
      mulPrefixNodes w i+w+(5*(w+i)+1)
    exact congrArg (fun n => n+w+(5*(w+i)+1)) (ih (by omega))

theorem mulProgram_nodes (w : ℕ) :
    (booleanWordMulProgram w).nodes=mulNodes w :=
  mulPrefix_nodes w w (Nat.le_refl w)

/-- A division-free polynomial identity, including the width-zero graph. -/
theorem mulPrefixNodes_double (w i : ℕ) :
    2*mulPrefixNodes w i+3*i=2+12*w*i+5*i^2 := by
  induction i with
  | zero => simp [mulPrefixNodes]
  | succ i ih =>
    simp only [mulPrefixNodes]
    nlinarith only [ih]

theorem mulNodes_double (w : ℕ) : 2*mulNodes w+3*w=17*w^2+2 := by
  have h := mulPrefixNodes_double w w
  dsimp only [mulNodes]
  nlinarith only [h]

/-- Both padded product inputs fit the twice-product-width comparator. -/
theorem compareWidth_eq (w i : ℕ) :
    booleanRootCompareWidth w i=2*booleanRootProductWidth w i := by
  unfold booleanRootCompareWidth
  apply max_eq_left
  have ha : 2*(i+1)≤booleanRootProductWidth w i := Nat.le_max_left _ _
  have hw : w≤booleanRootProductWidth w i := Nat.le_max_right _ _
  omega

/-- The two actual multiplier calls and the full conditional-subtraction DAG
are charged at every bisection round; no subgraph is silently shared. -/
def rootNodes (w : ℕ) : ℕ → ℕ
  | 0 => 2
  | i+1 => rootNodes w i+mulNodes (i+1)+mulNodes (booleanRootProductWidth w i)+
      (7*booleanRootCompareWidth w i+1+3*booleanRootCompareWidth w i+1)

theorem rootPrefix_nodes (w b : ℕ) :
    (booleanRootPrefix w b).nodes=rootNodes w b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change (booleanRootPrefix w b).nodes+(booleanWordMulProgram (b+1)).nodes+
      (booleanWordMulProgram (booleanRootProductWidth w b)).nodes+
      (7*booleanRootCompareWidth w b+1+3*booleanRootCompareWidth w b+1)=
      rootNodes w b+mulNodes (b+1)+mulNodes (booleanRootProductWidth w b)+
      (7*booleanRootCompareWidth w b+1+3*booleanRootCompareWidth w b+1)
    rw [ih,mulProgram_nodes,mulProgram_nodes]

theorem rootProgram_nodes (w b : ℕ) :
    (booleanRootProgram w b).nodes=rootNodes w b :=
  rootPrefix_nodes w b

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredNodeCounts
