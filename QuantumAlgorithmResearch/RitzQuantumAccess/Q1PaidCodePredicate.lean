import QuantumAlgorithmResearch.RitzQuantumAccess.Q1CosWordData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGDivider
import Mathlib.Data.Bool.Basic
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSplice
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! linear-size raw-code predicate. There is no assumption
about membership in a supplied frame and no enumeration of Reg W. The explicit
layout equality ns=n+1 must later be proved for any actual size expression.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurPaidCodePredicate
open Qatlib Matrix
open scoped Classical
set_option autoImplicit false

def active (ns n : ℕ) (i : ℕ) : Prop :=
  i < n ∨ (ns ≤ i ∧ i < ns + n) ∨ i = 2 * ns + 1
instance active_decidable (ns n i : ℕ) : Decidable (active ns n i) :=
  inferInstanceAs (Decidable (i < n ∨ (ns ≤ i ∧ i < ns + n) ∨ i = 2 * ns + 1))
def transverseWire (ns n W : ℕ) (hs : ns=n+1) (hW : 2*ns+2≤W)
    (j : Fin (n+1)) : Fin W :=
  if hj : j.val<n then ⟨ns+j.val,by omega⟩ else ⟨2*ns+1,by omega⟩
def base (W : ℕ) : BooleanDAG W 1 := .snoc .nil (.constant false)
def outsideSource (ns n W : ℕ) (j : Fin W) : Fin (W+1) :=
  if active ns n j.val then Fin.last W else j.castSucc
def first (ns n W : ℕ) : BooleanDAGWord W 1 :=
  booleanDAGAppendWord (base W)
    (booleanRootPair W (fun _ => Fin.last W) (outsideSource ns n W))
    (q1CosWordNonzeroKernel W)
def transverseSource (ns n W : ℕ) (hs : ns=n+1) (hW : 2*ns+2≤W)
    (j : Fin (n+1)) : Fin (W+(first ns n W).nodes) :=
  Fin.castLE (by omega) (transverseWire ns n W hs hW j)
def second (ns n W : ℕ) (hs : ns=n+1) (hW : 2*ns+2≤W) : BooleanDAGWord W 1 :=
  booleanDAGAppendWord (first ns n W).graph
    (booleanRootPair (n+1) (fun _ => (first ns n W).zero) (transverseSource ns n W hs hW))
    (q1CosWordNonzeroKernel (n+1))
def outsideFlag (ns n W : ℕ) (hs : ns=n+1) (hW : 2*ns+2≤W) :
    Fin (W+(second ns n W hs hW).nodes) :=
  Fin.castLE (by change W+(first ns n W).nodes≤
    W+((first ns n W).nodes+(q1CosWordNonzeroKernel (n+1)).nodes); omega)
    ((first ns n W).output 0)
def program (ns n W : ℕ) (hs : ns=n+1) (hW : 2*ns+2≤W) : BooleanDAGWord W 1 :=
  let p := second ns n W hs hW
  let g1 := p.graph.snoc (.neg (outsideFlag ns n W hs hW))
  let g2 := g1.snoc (.conj (Fin.last (W+p.nodes)) (p.output 0).castSucc)
  let g3 := g2.snoc (.neg (Fin.last (W+(p.nodes+1))))
  ⟨p.nodes+3,g3,(fun _ => Fin.last (W+(p.nodes+2))),p.zero.castSucc.castSucc.castSucc⟩
def result (ns n W : ℕ) (hs : ns=n+1) (hW : 2*ns+2≤W) (x : Reg W) : Bool :=
  booleanDAGValue (program ns n W hs hW).graph x ((program ns n W hs hW).output 0)
noncomputable def invalid (ns n W : ℕ) (hs : ns=n+1) (hW : 2*ns+2≤W) (x : Reg W) : Bool :=
  decide (∃ i : Fin W, ¬active ns n i.val ∧ x i=true) ||
    !(decide (∃ j : Fin (n+1), x (transverseWire ns n W hs hW j)=true))

private theorem snoc_last {M C : ℕ} (g : BooleanDAG M C) (v : BooleanNode (M+C)) (x : Reg M) :
    booleanDAGValue (g.snoc v) x (Fin.last (M+C))=booleanNodeValue v (booleanDAGValue g x) := by
  change Fin.lastCases (booleanNodeValue v (booleanDAGValue g x))
    (booleanDAGValue g x) (Fin.last (M+C))=booleanNodeValue v (booleanDAGValue g x)
  exact Fin.lastCases_last (n:=M+C) (motive:=fun _ => Bool)
    (last:=booleanNodeValue v (booleanDAGValue g x)) (cast:=booleanDAGValue g x)
private theorem snoc_old {M C : ℕ} (g : BooleanDAG M C) (v : BooleanNode (M+C))
    (x : Reg M) (j : Fin (M+C)) :
    booleanDAGValue (g.snoc v) x j.castSucc=booleanDAGValue g x j := by
  simp only [booleanDAGValue,Fin.lastCases_castSucc]
private theorem input_value {M C : ℕ} (g : BooleanDAG M C) (x : Reg M) (j : Fin M) :
    booleanDAGValue g x (Fin.castLE (by omega) j)=x j := by
  induction g with
  | nil => rfl
  | @snoc C g v ih =>
    change booleanDAGValue (g.snoc v) x (Fin.castLE (by omega) j : Fin (M+C)).castSucc=_
    rw [snoc_old,ih]
private theorem lsb_positive (s : ℕ) (a : Reg s) :
    0<booleanWordLSBValue s a ↔ ∃ j, a j=true := by
  rw [boolean_word_lsb_value]
  constructor
  · intro h
    by_contra hn
    have hf : ∀ j, a j=false := by
      intro j
      cases he : a j
      · rfl
      · exact False.elim (hn ⟨j,he⟩)
    simp only [hf,Bool.false_eq_true,ite_false,zero_mul,Finset.sum_const_zero] at h
    omega
  · rintro ⟨j,hj⟩
    have h := Finset.single_le_sum (fun i (_ : i∈Finset.univ) =>
      Nat.zero_le ((if a i then 1 else 0)*2^i.val)) (Finset.mem_univ j)
    rw [hj] at h
    simp only [ite_true,one_mul] at h
    exact (Nat.two_pow_pos j.val).trans_le h

private theorem append_kernel {M C s : ℕ} (g : BooleanDAG M C)
    (z : Fin (M+C)) (r : Fin s→Fin (M+C)) (x : Reg M)
    (_hz : booleanDAGValue g x z=false) :
    let p := booleanDAGAppendWord g (booleanRootPair s (fun _ => z) r) (q1CosWordNonzeroKernel s)
    booleanDAGValue p.graph x p.zero=false ∧
      booleanDAGValue p.graph x (p.output 0)=decide (∃ j, booleanDAGValue g x (r j)=true) := by
  let inp := fun i => booleanDAGValue g x (booleanRootPair s (fun _ => z) r i)
  have hr : booleanWordAdderRight s inp=(fun j => booleanDAGValue g x (r j)) := by
    funext j
    simp only [inp,booleanWordAdderRight,booleanRootPair]
    rw [dif_neg (by omega)]
    simp only [Nat.add_sub_cancel_left]
  have h := boolean_word_div_prefix s 0 (by omega) inp
  have hzero := boolean_dag_splice_value g (booleanRootPair s (fun _ => z) r)
    (q1CosWordNonzeroKernel s).graph x (q1CosWordNonzeroKernel s).zero
  have hout := boolean_dag_splice_value g (booleanRootPair s (fun _ => z) r)
    (q1CosWordNonzeroKernel s).graph x ((q1CosWordNonzeroKernel s).output 0)
  refine ⟨hzero.trans h.1,?_⟩
  have hv := hout.trans h.2.1
  rw [hr] at hv
  exact hv.trans (Bool.decide_congr (lsb_positive s _))

private theorem first_values (ns n W : ℕ) (x : Reg W) :
    booleanDAGValue (first ns n W).graph x (first ns n W).zero=false ∧
      booleanDAGValue (first ns n W).graph x ((first ns n W).output 0)=
        decide (∃ i : Fin W, ¬active ns n i.val ∧ x i=true) := by
  have hz : booleanDAGValue (base W) x (Fin.last W)=false := snoc_last _ _ _
  have h := append_kernel (base W) (Fin.last W) (outsideSource ns n W) x hz
  refine ⟨h.1,h.2.trans (Bool.decide_congr ?_)⟩
  apply exists_congr
  intro i
  by_cases hi : active ns n i.val
  · unfold outsideSource
    rw [if_pos hi,hz]
    simp only [hi,not_true_eq_false,false_and,Bool.false_eq_true]
  · unfold outsideSource
    rw [if_neg hi]
    have hin : booleanDAGValue (base W) x i.castSucc=x i := input_value _ _ _
    rw [hin]
    simp only [hi,not_false_eq_true,true_and]

private theorem second_values (ns n W : ℕ) (hs : ns=n+1) (hW : 2*ns+2≤W) (x : Reg W) :
    booleanDAGValue (second ns n W hs hW).graph x (outsideFlag ns n W hs hW)=
        decide (∃ i : Fin W, ¬active ns n i.val ∧ x i=true) ∧
      booleanDAGValue (second ns n W hs hW).graph x ((second ns n W hs hW).output 0)=
        decide (∃ j : Fin (n+1), x (transverseWire ns n W hs hW j)=true) := by
  constructor
  · unfold outsideFlag second
    dsimp only [booleanDAGAppendWord]
    rw [Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_dag_splice_prefix]
    exact (first_values ns n W x).2
  · have h := append_kernel (first ns n W).graph (first ns n W).zero
      (transverseSource ns n W hs hW) x (first_values ns n W x).1
    have hr : (fun j => booleanDAGValue (first ns n W).graph x
        (transverseSource ns n W hs hW j))=(fun j => x (transverseWire ns n W hs hW j)) := by
      funext j
      exact input_value _ _ _
    exact h.2.trans (Bool.decide_congr (exists_congr (fun j => by rw [congrFun hr j])))

theorem zero_value (ns n W : ℕ) (hs : ns=n+1) (hW : 2*ns+2≤W) (x : Reg W) :
    booleanDAGValue (program ns n W hs hW).graph x (program ns n W hs hW).zero=false := by
  dsimp only [program]
  rw [snoc_old,snoc_old,snoc_old]
  exact (append_kernel (first ns n W).graph (first ns n W).zero
    (transverseSource ns n W hs hW) x (first_values ns n W x).1).1

/-- Exact total raw predicate. The finite quantifiers range only over wires,
never over Boolean codes or ValidLabel. -/
theorem value (ns n W : ℕ) (hs : ns=n+1) (hW : 2*ns+2≤W) (x : Reg W) :
    result ns n W hs hW x=invalid ns n W hs hW x := by
  have h := second_values ns n W hs hW x
  dsimp only [result,program]
  rw [snoc_last]
  dsimp only [booleanNodeValue]
  rw [snoc_last]
  dsimp only [booleanNodeValue]
  rw [snoc_last,snoc_old]
  dsimp only [booleanNodeValue]
  rw [h.1,h.2]
  change (!(!decide _ && decide _))=(decide _ || !decide _)
  cases decide (∃ i : Fin W, ¬active ns n i.val ∧ x i=true) <;>
    cases decide (∃ j : Fin (n+1), x (transverseWire ns n W hs hW j)=true) <;> rfl

/-- The second disjunct means ALL low-n transverse l bits and e are false. -/
theorem transverse_empty (ns n W : ℕ) (hs : ns=n+1) (hW : 2*ns+2≤W) (x : Reg W) :
    ¬(∃ j : Fin (n+1), x (transverseWire ns n W hs hW j)=true) ↔
      (∀ i : Fin n, x ⟨ns+i.val,by have := i.isLt; omega⟩=false) ∧
        x ⟨2*ns+1,by omega⟩=false := by
  simp only [not_exists,Bool.eq_false_eq_not_eq_true]
  constructor
  · intro h
    constructor
    · intro i
      simpa only [transverseWire,Fin.val_castSucc,dif_pos i.isLt] using h i.castSucc
    · simpa only [transverseWire,Fin.val_last,dif_neg (Nat.lt_irrefl _)] using h (Fin.last n)
  · rintro ⟨hl,he⟩ j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [transverseWire,Fin.val_last,dif_neg (Nat.lt_irrefl _)] using he
    · simpa only [transverseWire,Fin.val_castSucc,dif_pos i.isLt] using hl i

theorem nodes (ns n W : ℕ) (hs : ns=n+1) (hW : 2*ns+2≤W) :
    (program ns n W hs hW).nodes=3*W+3*n+9 := by
  simp only [program,second,first,booleanDAGAppendWord,q1CosWordNonzeroKernel]
  omega
theorem width_exact (ns n W : ℕ) (hs : ns=n+1) (hW : 2*ns+2≤W) :
    W+(program ns n W hs hW).nodes+1=4*W+3*n+10 := by rw [nodes]; omega
theorem resources (ns n W : ℕ) (hs : ns=n+1) (hW : 2*ns+2≤W) :
    let p := program ns n W hs hW
    let gs := booleanDAGSteps p.graph p.output
    reflectionLegal gs ∧ gs.length≤30*(3*W+3*n+9)+1 ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      reflectionProgramMatrix gs∈Matrix.unitaryGroup (Reg (W+p.nodes+1)) ℂ := by
  have h := boolean_dag_resources (program ns n W hs hW).graph (program ns n W hs hW).output
  exact ⟨h.1,by simpa only [nodes] using h.2.1,h.2.2.1,h.2.2.2,reflectionProgramMatrix_unitary _ h.1⟩
theorem basis (ns n W : ℕ) (hs : ns=n+1) (hW : 2*ns+2≤W) (x : Reg W) (y : Reg 1) :
    let p := program ns n W hs hW
    Run (1 : Matrix (Reg (W+p.nodes+1)) _ ℂ) (reflectionCompile (booleanDAGSteps p.graph p.output))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput W p.nodes 1 x y))=
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput W p.nodes 1 x (booleanDAGOutput p.graph p.output x y)) :=
  boolean_dag_basis _ _ _ _
end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurPaidCodePredicate
