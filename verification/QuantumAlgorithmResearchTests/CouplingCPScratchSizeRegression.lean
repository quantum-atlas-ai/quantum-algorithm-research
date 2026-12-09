import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredFrame
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Exact layout sizes are consumed through the original graph constructors.
The large fixture reduces only the proved Nat recurrence, not the full graph;
it is not a graph/word-generation or host-clock receipt. -/
namespace Tests.CouplingCPScratchSize
set_option autoImplicit false
set_option warningAsError true
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open RegisteredNodeCounts RegisteredFrame

-- Full constructor types, including width zero and the empty root prefix.
-- The multiplier's single false node and root's two constants are retained.
example (w i : ℕ) (hi : i≤w) :
    (booleanWordMulPrefix w i hi).nodes=mulPrefixNodes w i :=
  mulPrefix_nodes w i hi

example (w : ℕ) :
    2*(booleanWordMulProgram w).nodes+3*w=17*w^2+2 := by
  rw [mulProgram_nodes]
  exact mulNodes_double w

example (w b : ℕ) : (booleanRootProgram w b).nodes=rootNodes w b :=
  rootProgram_nodes w b

example : (booleanWordMulProgram 0).nodes=1 := rfl
example : (booleanWordMulProgram 3).nodes=73 := rfl
example (w : ℕ) : (booleanRootProgram w 0).nodes=2 := rfl

-- Before, at, and after the max-width transition. In every round the
-- conditional subtractor uses twice the actual product width.
example : booleanRootProductWidth 6 1=6 ∧ booleanRootCompareWidth 6 1=12 := by decide
example : booleanRootProductWidth 6 2=6 ∧ booleanRootCompareWidth 6 2=12 := by decide
example : booleanRootProductWidth 6 3=8 ∧ booleanRootCompareWidth 6 3=16 := by decide

example : (booleanRootProgram 6 2).nodes=882 := by
  rw [rootProgram_nodes]
  decide

example : (booleanRootProgram 6 3).nodes=1375 := by
  rw [rootProgram_nodes]
  decide

example : (booleanRootProgram 6 4).nodes=2201 := by
  rw [rootProgram_nodes]
  decide

-- The original arithmetic is the consumer: its two root calls and all
-- remaining field computations determine both scratch and physical width.
example (w b : ℕ) (hb : 0<b) :
    (RegisteredArithmetic.arithmetic w b hb).nodes=scratchNodes w b ∧
      width w b hb=
        2*w+scratchNodes w b+RegisteredArithmetic.outputWidth b+
          ((b+1)+RegisteredCompare.nodes (b+1)+2) := by
  constructor
  · exact scratch_eq_nodes w b hb
  · simp only [width,sourceSize,scratch_eq_nodes,tailSize]

example : scratch 0 1 (by decide)=294 := by
  rw [scratch_eq_nodes]
  decide

example : width 0 1 (by decide)=329 := by
  simp only [width,sourceSize,scratch_eq_nodes,tailSize]
  decide

example : (RegisteredArithmetic.arithmetic 3 3 (by decide)).nodes=2588 := by
  change scratch 3 3 (by decide)=2588
  rw [scratch_eq_nodes]
  decide

example : width 3 3 (by decide)=2661 := by
  simp only [width,sourceSize,scratch_eq_nodes,tailSize]
  decide

-- Unchanged full-n1-K1 dimensions: mass width 20 and rotation precision 12.
-- The arithmetic feeds both roots at width 22, not width 20.
example : (booleanRootProgram 22 12).nodes=60529 := by
  rw [rootProgram_nodes]
  decide

example : (RegisteredArithmetic.arithmetic 20 12 (by decide)).nodes=122099 := by
  change scratch 20 12 (by decide)=122099
  rw [scratch_eq_nodes]
  decide

example : scratch 20 12 (by decide)=122099 := by
  rw [scratch_eq_nodes]
  decide

example : width 20 12 (by decide)=122350 := by
  simp only [width,sourceSize,scratch_eq_nodes,tailSize]
  decide

-- The final comparator flag is still inside the same physical layout;
-- no new graph or alternate output-selector is used to obtain its address.
example :
    ((compareEmbedding 20 12 (by decide))
      (Fin.last (dataWidth 12+RegisteredCompare.nodes 13))).val=122348 := by
  change 2*20+scratch 20 12 (by decide)+(dataWidth 12+RegisteredCompare.nodes 13)=122348
  rw [scratch_eq_nodes]
  decide

end Tests.CouplingCPScratchSize
