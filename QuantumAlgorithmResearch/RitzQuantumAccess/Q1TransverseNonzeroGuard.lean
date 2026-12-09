import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalGreenEntryData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicFrequencies
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1BooleanDAGThresholdShift
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGDivider
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncoding
import Mathlib.Tactic.FinCases
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! standalone transverse guard. Only the actual l bank
and transverse alias bit e are read; the longitudinal k/alias bank is ignored.
A real false node and the complete nonzero kernel are charged. The graph can
later be spliced by its actual selectors. No root masking/mux is asserted.
The compact input's integer value is NOT asserted equal to the fine alias.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurTransverseNonzeroGuard
open Qatlib Matrix
open scoped Classical
set_option autoImplicit false

def selectedWire (ns : ℕ) (j : Fin (ns+1)) : Fin (q1NodalGreenInputWidth ns) :=
  if hj : j.val<ns then ⟨ns+j.val,by dsimp only [q1NodalGreenInputWidth]; omega⟩
  else ⟨2*ns+1,by dsimp only [q1NodalGreenInputWidth]; omega⟩

def selected (ns : ℕ) (x : Reg (q1NodalGreenInputWidth ns)) : Reg (ns+1) :=
  fun j => x (selectedWire ns j)

def base (ns : ℕ) : BooleanDAG (q1NodalGreenInputWidth ns) 1 := .snoc .nil (.constant false)

def source (ns : ℕ) : Fin (2*(ns+1))→Fin (q1NodalGreenInputWidth ns+1) :=
  booleanRootPair (ns+1) (fun _ => Fin.last (q1NodalGreenInputWidth ns))
    (fun j => (selectedWire ns j).castSucc)

def program (ns : ℕ) : BooleanDAGWord (q1NodalGreenInputWidth ns) 1 :=
  booleanDAGAppendWord (base ns) (source ns) (q1CosWordNonzeroKernel (ns+1))

def result (ns : ℕ) (x : Reg (q1NodalGreenInputWidth ns)) : Bool :=
  booleanDAGValue (program ns).graph x ((program ns).output 0)

private theorem source_value (ns : ℕ) (x : Reg (q1NodalGreenInputWidth ns)) :
    (fun j => booleanDAGValue (base ns) x (source ns j))=
      booleanWordAdderInput (ns+1) (fun _ => false) (selected ns x) := by
  funext j
  dsimp only [source,booleanRootPair,booleanWordAdderInput]
  split_ifs
  · change Fin.lastCases false x (Fin.last (q1NodalGreenInputWidth ns))=false
    exact Fin.lastCases_last (n:=q1NodalGreenInputWidth ns) (motive:=fun _ => Bool)
      (last:=false) (cast:=x)
  · simp only [base,booleanDAGValue,Fin.lastCases_castSucc,selected]

private theorem kernel_value (s : ℕ) (x : Reg (2*s)) :
    booleanDAGValue (q1CosWordNonzeroKernel s).graph x (q1CosWordNonzeroKernel s).zero=false ∧
      booleanDAGValue (q1CosWordNonzeroKernel s).graph x ((q1CosWordNonzeroKernel s).output 0)=
        decide (0<booleanWordLSBValue s (booleanWordAdderRight s x)) := by
  have h := boolean_word_div_prefix s 0 (by omega) x
  exact ⟨h.1,h.2.1⟩

theorem zero_value (ns : ℕ) (x : Reg (q1NodalGreenInputWidth ns)) :
    booleanDAGValue (program ns).graph x (program ns).zero=false := by
  unfold program
  exact (Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_dag_splice_value (base ns) (source ns)
    (q1CosWordNonzeroKernel (ns+1)).graph x (q1CosWordNonzeroKernel (ns+1)).zero).trans
      (kernel_value _ _).1

/-- Raw total semantics: all ns l-bits and e are tested, without reading k. -/
theorem value (ns : ℕ) (x : Reg (q1NodalGreenInputWidth ns)) :
    result ns x=decide (0<booleanWordLSBValue (ns+1) (selected ns x)) := by
  have hr : booleanWordAdderRight (ns+1)
      (booleanWordAdderInput (ns+1) (fun _ => false) (selected ns x))=selected ns x := by
    funext j
    simp only [booleanWordAdderRight,booleanWordAdderInput]
    rw [dif_neg (by omega)]
    simp only [Nat.add_sub_cancel_left]
  unfold result program
  dsimp only [booleanDAGAppendWord]
  rw [Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_dag_splice_value (base ns) (source ns)
    (q1CosWordNonzeroKernel (ns+1)).graph x ((q1CosWordNonzeroKernel (ns+1)).output 0),
    source_value,(kernel_value _ _).2,hr]

theorem value_eq_of_selected_eq (ns : ℕ) (x y : Reg (q1NodalGreenInputWidth ns))
    (h : selected ns x=selected ns y) : result ns x=result ns y := by rw [value,value,h]

private theorem selected_literal (N : ℕ) (k l : Fin N) (e : Fin 2) :
    selected N.size (q1NodalGreenInput N k l (0,e))=
      Fin.snoc (booleanWordEncode N.size l.val) (decide (e=1)) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · have h0 : ¬2*N.size+1<N.size := by omega
    have h1 : ¬2*N.size+1<2*N.size := by omega
    have h2 : 2*N.size+1≠2*N.size := by omega
    simp only [selected,selectedWire,Fin.val_last,dif_neg (Nat.lt_irrefl _),Fin.snoc_last]
    simp only [q1NodalGreenInput,dif_neg h0,dif_neg h1,if_neg h2]
  · have h0 : ¬N.size+i.val<N.size := by omega
    have h1 : N.size+i.val<2*N.size := by have := i.isLt; omega
    simp only [selected,selectedWire,Fin.val_castSucc,dif_pos i.isLt,Fin.snoc_castSucc]
    simp only [q1NodalGreenInput,dif_neg h0,dif_pos h1,Nat.add_sub_cancel_left]

/-- This compact label uses 2^ns for e, rather than the physical N. Only its
nonzero predicate is subsequently identified with the physical fine alias. -/
theorem compact_value (N : ℕ) (k l : Fin N) (e : Fin 2) :
    booleanWordLSBValue (N.size+1) (selected N.size (q1NodalGreenInput N k l (0,e)))=
      l.val+(if e=1 then 1 else 0)*2^N.size := by
  rw [selected_literal]
  have h := (boolean_word_lsb_from_nat_and_castSucc N.size 0
    (Fin.snoc (booleanWordEncode N.size l.val) (decide (e=1)))).2.1
  have hN : N<2^N.size := Nat.size_le.mp (le_refl N.size)
  have hl : l.val<2^N.size := l.isLt.trans hN
  simpa [Fin.snoc_castSucc,Fin.snoc_last,boolean_word_encode_value,
    Nat.mod_eq_of_lt hl] using h

/-- Actual original source labels, including k0 and nonzero k, produce the
literal transverse fine-frequency nonzero flag. No correct flag is supplied. -/
theorem literal_value (N : ℕ) [NeZero N] (k l : Fin N) (e : Fin 2) :
    result N.size (q1NodalGreenInput N k l (0,e))=decide (q1AliasIndex N e l≠0) := by
  rw [value,compact_value]
  apply Bool.decide_congr
  have hN : 0<N := NeZero.pos N
  have hp : 0<2^N.size := Nat.two_pow_pos N.size
  have hz : q1AliasIndex N e l=0 ↔ l.val+N*e.val=0 := by
    rw [Fin.ext_iff,q1_alias_index_val]
    rfl
  rw [ne_eq,hz]
  fin_cases e
  · change (0<l.val+0*2^N.size) ↔ ¬(l.val+N*0=0)
    omega
  · change (0<l.val+1*2^N.size) ↔ ¬(l.val+N*1=0)
    omega

theorem literal_k_independent (N : ℕ) [NeZero N] (k k' l : Fin N) (e : Fin 2) :
    result N.size (q1NodalGreenInput N k l (0,e))=
      result N.size (q1NodalGreenInput N k' l (0,e)) :=
  (literal_value N k l e).trans (literal_value N k' l e).symm

/-- The actual power-of-two source uses ns=(2^n).size, including its leading
padding bit; no silent replacement by n or omission of e occurs. -/
theorem dyadic_literal_value (n : ℕ) (k l : Fin (2^n)) (e : Fin 2) :
    result (2^n).size (q1NodalGreenInput (2^n) k l (0,e))=
      decide (q1AliasIndex (2^n) e l≠0) := literal_value (2^n) k l e

theorem nodes (ns : ℕ) : (program ns).nodes=3*(ns+1)+2 := by
  simp only [program,booleanDAGAppendWord,q1CosWordNonzeroKernel]
  omega

/-- Complete standalone cost includes the initial real false node, kernel,
all graph uncomputation, and the one final output copy. -/
theorem resources (ns : ℕ) :
    let p := program ns
    let gs := booleanDAGSteps p.graph p.output
    reflectionLegal gs ∧ gs.length≤30*(3*(ns+1)+2)+1 ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1NodalGreenInputWidth ns+p.nodes+1)) ℂ ∧
      q1NodalGreenInputWidth ns+p.nodes+1=q1NodalGreenInputWidth ns+3*(ns+1)+3 := by
  have h := boolean_dag_resources (program ns).graph (program ns).output
  refine ⟨h.1,?_,h.2.2.1,h.2.2.2,reflectionProgramMatrix_unitary _ h.1,?_⟩
  · simpa only [nodes] using h.2.1
  · rw [nodes]; omega

/-- Clean total XOR action; semantic alias accuracy above applies to the
literal original source labels. Arbitrary dirty graph work is not assumed. -/
theorem basis (ns : ℕ) (x : Reg (q1NodalGreenInputWidth ns)) (y : Reg 1) :
    let p := program ns
    Run (1 : Matrix (Reg (q1NodalGreenInputWidth ns+p.nodes+1)) _ ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (q1NodalGreenInputWidth ns) p.nodes 1 x y))=
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (q1NodalGreenInputWidth ns) p.nodes 1 x
        (booleanDAGOutput p.graph p.output x y)) := boolean_dag_basis _ _ _ _

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurTransverseNonzeroGuard
