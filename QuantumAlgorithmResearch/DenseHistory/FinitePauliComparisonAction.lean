import QuantumAlgorithmResearch.DenseHistory.FinitePauliSourceWord
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ReferenceError.MixturePaths
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
Actual clean comparison action for the Pauli-source register. The original
raw LSB label is retained; every comparison-capacity node starts and ends at
zero. All suffix wires, including PREPARE spare and the entire original n
data register, have arbitrary basis contents and are retained. Finite coherent
sums permit different labels and entangled suffix backgrounds.

Only the actual fixed equality word and its actual placement are consumed.
Inverse correctness follows from legality/unitarity of that same word. No
predicate-success law, source matrix or comparator output law is an input.
No central Pauli, complete SELECT or source-corner result is asserted here.

-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.FinitePauliComparisonAction

open Matrix
open TaylorFiniteInstructions TaylorInstructionEmbedding TaylorLengthFlags TaylorConstantCompare
open scoped Classical BigOperators

def prefixWidth (q : ℕ) : ℕ := q+(20*q+10)+1

def prefixBits (q : ℕ) (x : Reg q) (b : Bool) : Reg (prefixWidth q) :=
  booleanDAGInput q (20*q+10) 1 x (fun _ => b)

def equalityValue (q j : ℕ) (x : Reg q) : Bool := decide (booleanWordLSBValue q x=j)

/-- The context overwrites only the actual comparison prefix. Its background
still supplies every PREPARE spare wire and every original data wire. -/
noncomputable def filledInput (q n : ℕ) (s : Reg (FinitePauliSourceWord.wireCount q n))
    (x : Reg q) (b : Bool) : Reg (FinitePauliSourceWord.wireCount q n) :=
  wireContextExtend (FinitePauliSourceWord.comparisonPlacement q n) s (prefixBits q x b)

noncomputable def cleanInput (q n : ℕ) (s : Reg (FinitePauliSourceWord.wireCount q n))
    (x : Reg q) : Reg (FinitePauliSourceWord.wireCount q n) := filledInput q n s x false

/-- General filled-flag version of the fixed-capacity clean embedding. The
unused capacity is zero; the selected output bit itself may be either value. -/
private theorem flagEmbedding_filled (q nodes capacity : ℕ) (hn : nodes≤capacity)
    (x : Reg q) (b : Bool) :
    wireContextExtend (flagEmbedding q nodes capacity hn) (ZeroStr (q+capacity+1))
      (booleanDAGInput q nodes 1 x (fun _ => b))=
      booleanDAGInput q capacity 1 x (fun _ => b) := by
  funext w
  by_cases hw : ∃ i, flagEmbedding q nodes capacity hn i=w
  · obtain ⟨i,rfl⟩ := hw
    rw [(wire_context_extend (q+nodes+1) (q+capacity+1)
      (flagEmbedding q nodes capacity hn) (ZeroStr (q+capacity+1))).1]
    by_cases hi : i.val<q
    · have hb : i.val<q+nodes := by omega
      simp [booleanDAGInput,flagEmbedding,hi,hb]
    · by_cases hb : i.val<q+nodes
      · have hcapacity : i.val<q+capacity := by omega
        simp [booleanDAGInput,flagEmbedding,hi,hb,hcapacity]
      · have hq : ¬q+capacity<q := by omega
        simp [booleanDAGInput,flagEmbedding,hi,hb,hq]
  · rw [(wire_context_extend (q+nodes+1) (q+capacity+1)
      (flagEmbedding q nodes capacity hn) (ZeroStr (q+capacity+1))).2.1 _ w hw]
    have hq : ¬w.val<q := by
      intro hlt
      apply hw
      refine ⟨⟨w.val,by omega⟩,?_⟩
      apply Fin.ext
      simp only [flagEmbedding,Function.Embedding.coeFn_mk,
        dif_pos (show w.val<q+nodes by omega)]
    have hflag : w.val≠q+capacity := by
      intro he
      apply hw
      refine ⟨Fin.last (q+nodes),?_⟩
      rw [flagEmbedding_flag]
      apply Fin.ext
      simpa only [Fin.val_last] using he.symm
    have hnode : w.val<q+capacity := by have hwlt := w.isLt; omega
    simp [ZeroStr,booleanDAGInput,hq,hnode]

private theorem fixed_equality_legal (q j : ℕ) :
    reflectionLegal ((fixedEqualityInstructions q j).map interpret) :=
  renameWord_legal (equalityEmbedding q j) _ (equality_resources q j).1

/-- The actual local word computes equality for the raw, unreduced integer. -/
private theorem prefix_basis (q j : ℕ) (x : Reg q) :
    Run 1 (reflectionCompile ((fixedEqualityInstructions q j).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket (prefixBits q x false))=Qatlib.Foundations.PureStateMath.Ket (prefixBits q x (equalityValue q j x)) := by
  have hc := fixed_equality_basis q j (ZeroStr (prefixWidth q)) x (fun _ => false)
  have hbefore := flagEmbedding_filled q (eqProgram q j).nodes (20*q+10)
    (eqProgram_nodes_le q j) x false
  have hafter := flagEmbedding_filled q (eqProgram q j).nodes (20*q+10)
    (eqProgram_nodes_le q j) x (equalityValue q j x)
  dsimp only [prefixWidth] at hc
  simp only [equalityEmbedding,Bool.false_xor] at hc
  dsimp only [equalityValue] at hafter
  rw [hbefore,hafter] at hc
  exact hc

/-- The emitted Pauli-source comparator changes only the actual comparison
flag, for arbitrary post-prefix basis contents. No j<2^q premise is needed. -/
theorem comparator_basis (q n j : ℕ) (s : Reg (FinitePauliSourceWord.wireCount q n))
    (x : Reg q) :
    Run 1 (reflectionCompile ((FinitePauliSourceWord.comparator q n j).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket (cleanInput q n s x))=Qatlib.Foundations.PureStateMath.Ket (filledInput q n s x (equalityValue q j x)) := by
  have hc := context_basis (FinitePauliSourceWord.comparisonPlacement q n) s
    (fixedEqualityInstructions q j) (fixed_equality_legal q j)
    (prefixBits q x false) (prefixBits q x (equalityValue q j x)) (prefix_basis q j x)
  exact hc

theorem comparisonPlacement_flag (q n : ℕ) :
    FinitePauliSourceWord.comparisonPlacement q n (Fin.last (q+(20*q+10)))=
      FinitePauliSourceWord.flagWire q n := by
  apply Fin.ext
  rfl

theorem filledInput_prefix (q n : ℕ) (s : Reg (FinitePauliSourceWord.wireCount q n))
    (x : Reg q) (b : Bool) (i : Fin (prefixWidth q)) :
    filledInput q n s x b (FinitePauliSourceWord.comparisonPlacement q n i)=prefixBits q x b i :=
  (wire_context_extend (prefixWidth q) (FinitePauliSourceWord.wireCount q n)
    (FinitePauliSourceWord.comparisonPlacement q n) s).1 _ _

theorem filledInput_flag (q n : ℕ) (s : Reg (FinitePauliSourceWord.wireCount q n))
    (x : Reg q) (b : Bool) : filledInput q n s x b (FinitePauliSourceWord.flagWire q n)=b := by
  rw [← comparisonPlacement_flag,filledInput_prefix]
  simp [prefixBits,booleanDAGInput,show ¬q+(20*q+10)<q by omega]

theorem filledInput_label (q n : ℕ) (s : Reg (FinitePauliSourceWord.wireCount q n))
    (x : Reg q) (b : Bool) (i : Fin q) :
    filledInput q n s x b
      (FinitePauliSourceWord.comparisonPlacement q n ⟨i.val,by have hi:=i.isLt; omega⟩)=x i := by
  rw [filledInput_prefix]
  simp [prefixBits,booleanDAGInput,i.isLt]

theorem filledInput_node (q n : ℕ) (s : Reg (FinitePauliSourceWord.wireCount q n))
    (x : Reg q) (b : Bool) (i : Fin (20*q+10)) :
    filledInput q n s x b
      (FinitePauliSourceWord.comparisonPlacement q n ⟨q+i.val,by have hi:=i.isLt; omega⟩)=false := by
  rw [filledInput_prefix]
  have hq : ¬q+i.val<q := by omega
  have hn : q+i.val<q+(20*q+10) := by have hi:=i.isLt; omega
  simp [prefixBits,booleanDAGInput,hq,hn]

/-- Every suffix coordinate is untouched, not just data initialized to zero. -/
theorem filledInput_tail (q n : ℕ) (s : Reg (FinitePauliSourceWord.wireCount q n))
    (x : Reg q) (b : Bool) (w : Fin (FinitePauliSourceWord.wireCount q n))
    (hw : prefixWidth q≤w.val) : filledInput q n s x b w=s w := by
  apply (wire_context_extend (prefixWidth q) (FinitePauliSourceWord.wireCount q n)
    (FinitePauliSourceWord.comparisonPlacement q n) s).2.1
  rintro ⟨i,hi⟩
  have hv := congrArg Fin.val hi
  change i.val=w.val at hv
  have hib := i.isLt
  omega

private theorem prefix_update_flag (q : ℕ) (x : Reg q) (b : Bool) :
    Function.update (prefixBits q x false) (Fin.last (q+(20*q+10))) b=prefixBits q x b := by
  funext w
  by_cases hw : w=Fin.last (q+(20*q+10))
  · subst w
    simp [prefixBits,booleanDAGInput,show ¬q+(20*q+10)<q by omega]
  · rw [Function.update_of_ne hw]
    have hn : w.val<q+(20*q+10) := by
      have hwb := w.isLt
      have hne : w.val≠q+(20*q+10) := by
        intro he
        apply hw
        apply Fin.ext
        simpa only [Fin.val_last] using he
      dsimp only [prefixWidth] at hwb
      omega
    by_cases hq : w.val<q <;> simp [prefixBits,booleanDAGInput,hq,hn]

/-- Full physical-coordinate equality: changing the flag parameter changes
only SourceWord.flagWire and preserves every other coordinate. -/
theorem filledInput_only_flag (q n : ℕ) (s : Reg (FinitePauliSourceWord.wireCount q n))
    (x : Reg q) (b : Bool) :
    filledInput q n s x b=Function.update (cleanInput q n s x) (FinitePauliSourceWord.flagWire q n) b := by
  have hc := wire_context_update (prefixWidth q) (FinitePauliSourceWord.wireCount q n)
    (FinitePauliSourceWord.comparisonPlacement q n) s (prefixBits q x false)
    (Fin.last (q+(20*q+10))) b
  erw [comparisonPlacement_flag q n,prefix_update_flag q x b] at hc
  exact hc.symm

theorem comparator_unitary (q n j : ℕ) :
    reflectionProgramMatrix ((FinitePauliSourceWord.comparator q n j).map interpret) ∈
      Matrix.unitaryGroup (Reg (FinitePauliSourceWord.wireCount q n)) ℂ :=
  reflectionProgramMatrix_unitary _ (FinitePauliSourceWord.comparator_legal q n j)

/-- Literal inverse of the same actual word, derived from its unitary matrix. -/
theorem comparator_inverse_basis (q n j : ℕ) (s : Reg (FinitePauliSourceWord.wireCount q n))
    (x : Reg q) :
    Run 1 (reflectionCompile ((wordAdjoint (FinitePauliSourceWord.comparator q n j)).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket (filledInput q n s x (equalityValue q j x)))=Qatlib.Foundations.PureStateMath.Ket (cleanInput q n s x) := by
  have hc := comparator_basis q n j s x
  rw [interpret_wordAdjoint,← hc,run_reflectionCompile,run_reflectionCompile,
    reflectionAdjoint_matrix _ (FinitePauliSourceWord.comparator_legal q n j),← applyGate_mul]
  have hu := Matrix.mem_unitaryGroup_iff'.mp (comparator_unitary q n j)
  simp only [Matrix.star_eq_conjTranspose] at hu
  rw [hu,applyGate_one]

/-- Different labels/backgrounds may appear coherently, with arbitrary
complex amplitudes and no normalization or independence premise. -/
theorem comparator_coherent (q n j : ℕ) (S : Type) [Fintype S]
    (s : S → Reg (FinitePauliSourceWord.wireCount q n)) (x : S → Reg q) (c : S → ℂ) :
    Run 1 (reflectionCompile ((FinitePauliSourceWord.comparator q n j).map interpret))
      (∑ t, c t • Qatlib.Foundations.PureStateMath.Ket (cleanInput q n (s t) (x t)))=
      ∑ t, c t • Qatlib.Foundations.PureStateMath.Ket (filledInput q n (s t) (x t) (equalityValue q j (x t))) := by
  rw [run_reflectionCompile_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [run_reflectionCompile_smul,comparator_basis]

theorem equalityValue_out_of_range (q j : ℕ) (x : Reg q) (hj : 2^q≤j) :
    equalityValue q j x=false := by
  have hv : booleanWordLSBValue q x<2^q :=
    (bitVecEquiv q (fun k => x (Fin.rev k))).isLt
  have hne : booleanWordLSBValue q x≠j := by omega
  simp [equalityValue,hne]

theorem comparator_out_of_range (q n j : ℕ) (s : Reg (FinitePauliSourceWord.wireCount q n))
    (x : Reg q) (hj : 2^q≤j) :
    Run 1 (reflectionCompile ((FinitePauliSourceWord.comparator q n j).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket (cleanInput q n s x))=Qatlib.Foundations.PureStateMath.Ket (cleanInput q n s x) := by
  rw [comparator_basis,equalityValue_out_of_range q j x hj]
  rfl

theorem zero_width_value (j : ℕ) (x : Reg 0) : equalityValue 0 j x=decide (0=j) := by
  have hv : booleanWordLSBValue 0 x<2^0 :=
    (bitVecEquiv 0 (fun k => x (Fin.rev k))).isLt
  have hz : booleanWordLSBValue 0 x=0 := by
    simp only [pow_zero] at hv
    omega
  simp only [equalityValue,hz]

end QuantumAlgorithmResearch.DenseHistory.FinitePauliComparisonAction
