/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

module

public import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGSignedExpressionData
public import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGBilinearQuotient

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath

open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

namespace QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Matrix
open scoped Classical BigOperators
set_option warningAsError false
set_option autoImplicit false

private def sxDecode (w : ℕ) (a : Reg (w+1)) : ℤ :=
  booleanWordSignedValue w (fun j => a j.castSucc) (a (Fin.last w))

/-- Appending a Boolean DAG word evaluates its outputs on the selected original graph values. -/
private theorem sx_append_value {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin o) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x ((booleanDAGAppendWord g r h).output j) =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) (h.output j) :=
  boolean_dag_splice_value _ _ _ _ _

/-- Appending a Boolean DAG word preserves all original vertex values. -/
private theorem sx_append_old {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin (M+K)) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x
      (Fin.castLE (by dsimp [booleanDAGAppendWord]; omega) j) = booleanDAGValue g x j :=
  boolean_dag_splice_prefix _ _ _ _ _

/-- Appending a single Boolean node preserves all earlier vertex values. -/
private theorem sx_snoc_old {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) (j : Fin (M+n)) :
    booleanDAGValue (g.snoc node) x (Fin.castLE (by omega) j) = booleanDAGValue g x j := by
  change booleanDAGValue (g.snoc node) x j.castSucc = _
  simp only [booleanDAGValue,Fin.lastCases_castSucc]

/-- The last vertex of an extended Boolean DAG evaluates to the appended node applied to the old
vertex values. -/
private theorem sx_snoc_last {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) :
    booleanDAGValue (g.snoc node) x (Fin.last (M+n)) = booleanNodeValue node (booleanDAGValue g x) := by
  simp only [booleanDAGValue]
  exact Fin.lastCases_last (n := M+n) (motive := fun _ => Bool)
    (last := booleanNodeValue node (booleanDAGValue g x)) (cast := booleanDAGValue g x)

/-- Mapping a Boolean valuation over signed pair selection produces the corresponding signed
multiplication input. -/
private theorem sx_pair_map {α : Type*} (w : ℕ) (a b : Fin (w+1) → α) (f : α → Bool) :
    (fun j => f (booleanSignedPairSelect w a b j)) =
      booleanWordSignedMulInput w (fun j => f (a j.castSucc)) (fun j => f (b j.castSucc))
        (f (a (Fin.last w))) (f (b (Fin.last w))) := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · have hn : ¬2*w+1 < w := by omega
    simp [booleanSignedPairSelect,booleanWordSignedMulInput,hn]
  · rw [booleanWordSignedMulInput,Fin.snoc_castSucc]
    refine Fin.lastCases ?_ (fun t => ?_) k
    · have hn : ¬2*w < w := by omega
      simp [booleanSignedPairSelect,hn]
    · rw [Fin.snoc_castSucc]
      by_cases ht : t.val < w
      · simp [booleanSignedPairSelect,booleanWordAdderInput,ht]
      · simp [booleanSignedPairSelect,booleanWordAdderInput,ht,t.isLt]

/-- Evaluating an input vertex returns its input bit. -/
private theorem sx_input {M n : ℕ} (g : BooleanDAG M n) (x : Reg M) (j : Fin M) :
    booleanDAGValue g x (Fin.castLE (by omega) j) = x j := by
  induction g with
  | nil => rfl
  | @snoc n g node ih =>
    change booleanDAGValue (g.snoc node) x
        (Fin.castSucc (Fin.castLE (Nat.le_add_right M n) j)) = x j
    simpa only [booleanDAGValue,Fin.lastCases_castSucc] using! ih

/-- The binary signed program retains a false zero vertex when the first operand has a false
zero vertex. -/
private theorem sx_binary_zero {M a b o : ℕ} (p : BooleanDAGWord M (a+1))
    (q : BooleanDAGWord M (b+1)) (h : BooleanDAGWord (2*max a b+2) (o+1)) (x : Reg M)
    (hp : booleanDAGValue p.graph x p.zero=false) :
    booleanDAGValue (booleanSignedProgramBinary p q h).graph x (booleanSignedProgramBinary p q h).zero=false := by
  dsimp only [booleanSignedProgramBinary]
  exact (sx_append_old _ _ _ x (Fin.castLE (by dsimp [booleanDAGAppendWord]; omega) p.zero)).trans
    ((sx_append_old _ _ _ x p.zero).trans hp)

/-- The zero vertex of every compiled signed expression evaluates to false. -/
theorem boolean_signed_expr_zero {r : ℕ} (w : ℕ) (e : BooleanSignedExpr r) (x : Reg (r*(w+1))) :
    booleanDAGValue (booleanSignedExprProgram w e).graph x (booleanSignedExprProgram w e).zero = false := by
  induction e with
  | input i =>
    change booleanDAGValue ((.nil : BooleanDAG (r*(w+1)) 0).snoc (.constant false)) x
        (Fin.last (r*(w+1)))=false
    exact sx_snoc_last _ _ _
  | pow2 q =>
    change booleanDAGValue (((.nil : BooleanDAG (r*(w+1)) 0).snoc (.constant false)).snoc (.constant true)) x
      (Fin.castSucc (Fin.last (r*(w+1))))=false
    exact (sx_snoc_old _ _ _ _).trans (sx_snoc_last _ _ _)
  | neg a ih =>
    change booleanDAGValue ((booleanSignedExprProgram w a).graph.snoc _) x
        (Fin.castLE (by omega) (booleanSignedExprProgram w a).zero)=false
    rw [sx_snoc_old]
    exact ih
  | shift a q ih => exact ih
  | add a b ihA _ => exact sx_binary_zero _ _ _ _ ihA
  | mul a b ihA _ => exact sx_binary_zero _ _ _ _ ihA
  | ratio a b ihA _ => exact sx_binary_zero _ _ _ _ ihA

/-- The node count of a binary signed program is the sum of the operand and operation node
counts. -/
private theorem sx_binary_nodes {M a b o : ℕ} (p : BooleanDAGWord M (a+1))
    (q : BooleanDAGWord M (b+1)) (h : BooleanDAGWord (2*max a b+2) (o+1)) :
    (booleanSignedProgramBinary p q h).nodes=p.nodes+q.nodes+h.nodes := rfl

/-- The signed ratio program has at most `20*w^2+17*w+11` nodes. -/
private theorem sx_ratio_nodes (w : ℕ) :
    (booleanWordSignedRatioProgram w).nodes ≤ 20*w^2+17*w+11 := by
  have h := (boolean_word_signed_div_resources w).1
  change 1+(booleanWordSignedDivProgram w).nodes ≤ _
  omega

/-- The compiled signed expression node count is bounded by `booleanSignedExprBudget`. -/
private theorem sx_nodes {r : ℕ} (w : ℕ) (e : BooleanSignedExpr r) :
    (booleanSignedExprProgram w e).nodes ≤ booleanSignedExprBudget w e := by
  induction e with
  | input i => exact le_rfl
  | pow2 q => exact le_rfl
  | neg a ih => exact Nat.add_le_add_right ih 1
  | shift a q ih => exact ih
  | add a b ihA ihB =>
    have h :=
        (boolean_word_signed_add_resources (max (booleanSignedExprWidth w a) (booleanSignedExprWidth w b))).1
    simp only [booleanSignedExprProgram,sx_binary_nodes,booleanSignedExprBudget]
    omega
  | mul a b ihA ihB =>
    have h :=
        (boolean_word_signed_mul_resources (max (booleanSignedExprWidth w a) (booleanSignedExprWidth w b))).1
    simp only [booleanSignedExprProgram,sx_binary_nodes,booleanSignedExprBudget]
    omega
  | ratio a b ihA ihB =>
    have h := sx_ratio_nodes (max (booleanSignedExprWidth w a) (booleanSignedExprWidth w b))
    simp only [booleanSignedExprProgram,sx_binary_nodes,booleanSignedExprBudget]
    omega

/-- A bound of the form `64*s*(a+1)^2` remains valid when the width parameter increases. -/
private theorem sx_budget_lift {c s a b : ℕ} (hc : c ≤ 64*s*(a+1)^2) (hab : a ≤ b) :
    c ≤ 64*s*(b+1)^2 :=
  hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) 2))

/-- The signed expression budget is bounded by `64*booleanSignedExprSize
e*(booleanSignedExprWidth w e+1)^2`. -/
private theorem sx_budget {r : ℕ} (w : ℕ) (e : BooleanSignedExpr r) :
    booleanSignedExprBudget w e ≤ 64*booleanSignedExprSize e*(booleanSignedExprWidth w e+1)^2 := by
  induction e with
  | input i =>
    have hp : 0 < (w+1)^2 := by positivity
    simp only [booleanSignedExprBudget,booleanSignedExprSize,booleanSignedExprWidth]
    omega
  | pow2 q =>
    have hp : 0 < (q+1+1)^2 := by positivity
    simp only [booleanSignedExprBudget,booleanSignedExprSize,booleanSignedExprWidth]
    omega
  | neg a ih =>
    have hp : 0 < (booleanSignedExprWidth w a+1)^2 := by positivity
    simp only [booleanSignedExprBudget,booleanSignedExprSize,booleanSignedExprWidth]
    nlinarith
  | shift a q ih =>
    have h := sx_budget_lift ih (Nat.le_add_right (booleanSignedExprWidth w a) q)
    simp only [booleanSignedExprBudget,booleanSignedExprSize,booleanSignedExprWidth]
    nlinarith
  | add a b ihA ihB =>
    let W := max (booleanSignedExprWidth w a) (booleanSignedExprWidth w b)
    have ha : booleanSignedExprWidth w a ≤ W+1 := by
      have := Nat.le_max_left (booleanSignedExprWidth w a) (booleanSignedExprWidth w b); omega
    have hb : booleanSignedExprWidth w b ≤ W+1 := by
      have := Nat.le_max_right (booleanSignedExprWidth w a) (booleanSignedExprWidth w b); omega
    have hA := sx_budget_lift ihA ha
    have hB := sx_budget_lift ihB hb
    change booleanSignedExprBudget w a+booleanSignedExprBudget w b+31*W+12 ≤
      64*(booleanSignedExprSize a+booleanSignedExprSize b+1)*(W+1+1)^2
    nlinarith
  | mul a b ihA ihB =>
    let W := max (booleanSignedExprWidth w a) (booleanSignedExprWidth w b)
    have ha : booleanSignedExprWidth w a ≤ 2*W := by
      have := Nat.le_max_left (booleanSignedExprWidth w a) (booleanSignedExprWidth w b); omega
    have hb : booleanSignedExprWidth w b ≤ 2*W := by
      have := Nat.le_max_right (booleanSignedExprWidth w a) (booleanSignedExprWidth w b); omega
    have hA := sx_budget_lift ihA ha
    have hB := sx_budget_lift ihB hb
    change booleanSignedExprBudget w a+booleanSignedExprBudget w b+11*W^2+W+2 ≤
      64*(booleanSignedExprSize a+booleanSignedExprSize b+1)*(2*W+1)^2
    nlinarith
  | ratio a b ihA ihB =>
    let W := max (booleanSignedExprWidth w a) (booleanSignedExprWidth w b)
    have ha : booleanSignedExprWidth w a ≤ W+2 := by
      have := Nat.le_max_left (booleanSignedExprWidth w a) (booleanSignedExprWidth w b); omega
    have hb : booleanSignedExprWidth w b ≤ W+2 := by
      have := Nat.le_max_right (booleanSignedExprWidth w a) (booleanSignedExprWidth w b); omega
    have hA := sx_budget_lift ihA ha
    have hB := sx_budget_lift ihB hb
    change booleanSignedExprBudget w a+booleanSignedExprBudget w b+20*W^2+17*W+11 ≤
      64*(booleanSignedExprSize a+booleanSignedExprSize b+1)*(W+2+1)^2
    nlinarith

/-- Bounds the compiled signed expression resources and proves reflection legality and zero
oracle queries. -/
theorem boolean_signed_expr_resources {r : ℕ} (w : ℕ) (e : BooleanSignedExpr r) :
    let p := booleanSignedExprProgram w e
    let O := booleanSignedExprWidth w e+1
    let C := booleanSignedExprBudget w e
    let gs := booleanDAGSteps p.graph p.output
    p.nodes ≤ C ∧ C ≤ 64*booleanSignedExprSize e*(booleanSignedExprWidth w e+1)^2 ∧ reflectionLegal gs ∧ gs.length ≤ 30*C+O ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      r*(w+1)+p.nodes+O ≤ r*(w+1)+C+O := by
  have hn := sx_nodes w e
  have h :=
      boolean_dag_resources (booleanSignedExprProgram w e).graph
      (booleanSignedExprProgram w e).output
  exact ⟨hn,sx_budget w e,h.1,by have := h.2.1; omega,h.2.2.1,h.2.2.2,by omega⟩

/-- On basis states, the compiled signed expression XORs its result into the output register. -/
theorem boolean_signed_expr_basis {r : ℕ} (w : ℕ) (e : BooleanSignedExpr r)
    (x : Reg (r*(w+1))) (y : Reg (booleanSignedExprWidth w e+1)) :
    let M := r*(w+1)
    let O := booleanSignedExprWidth w e+1
    let p := booleanSignedExprProgram w e
    Run (1 : Matrix (Reg (M+p.nodes+O)) (Reg (M+p.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (Ket (booleanDAGInput M p.nodes O x y)) =
      Ket (booleanDAGInput M p.nodes O x (fun j => y j ^^ booleanSignedExprResult w e x j)) :=
  boolean_dag_basis _ _ _ _

/-- On arbitrary embedded states, the compiled signed expression coherently XORs its result into
the output register. -/
theorem boolean_signed_expr_coherent {r : ℕ} (w : ℕ) (e : BooleanSignedExpr r)
    (ψ : QState (Reg (r*(w+1)) × Reg (booleanSignedExprWidth w e+1))) :
    let M := r*(w+1)
    let O := booleanSignedExprWidth w e+1
    let p := booleanSignedExprProgram w e
    Run (1 : Matrix (Reg (M+p.nodes+O)) (Reg (M+p.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (booleanDAGEmbed M p.nodes O ψ) =
      ∑ xy, ψ xy • Ket (booleanDAGInput M p.nodes O xy.1
        (fun j => xy.2 j ^^ booleanSignedExprResult w e xy.1 j)) :=
  boolean_dag_coherent _ _ _

private def sxWord {M O : ℕ} (p : BooleanDAGWord M O) (x : Reg M) : Reg O :=
  fun j => booleanDAGValue p.graph x (p.output j)

/-- The zero vertex of an appended word evaluates to that word zero vertex on the selected
original values. -/
private theorem sx_append_zero {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x (booleanDAGAppendWord g r h).zero =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) h.zero :=
  boolean_dag_splice_value _ _ _ _ _

/-- Signed pair selection commutes with mapping a Boolean valuation. -/
private theorem sx_pair_fun {α : Type*} (w : ℕ) (a b : Fin (w+1) → α) (f : α → Bool) :
    (fun j => f (booleanSignedPairSelect w a b j)) =
      booleanSignedPairSelect w (fun j => f (a j)) (fun j => f (b j)) := by
  funext j
  dsimp only [booleanSignedPairSelect]
  split_ifs <;> rfl

/-- Signed word padding commutes with Boolean evaluation when the padding vertex evaluates to
false. -/
private theorem sx_pad_map {α : Type*} (w v : ℕ) (hw : w ≤ v) (z : α)
    (a : Fin (w+1) → α) (f : α → Bool) (hz : f z=false) :
    (fun j => f (booleanSignedWordPadTo w v hw z a j)) =
      booleanSignedWordPadTo w v hw false (fun j => f (a j)) := by
  funext j
  dsimp only [booleanSignedWordPadTo,booleanSignedWordPad]
  split_ifs <;> first | rfl | exact hz

/-- Zero padding a signed word to a larger magnitude width preserves its decoded integer value. -/
private theorem sx_pad_value (w v : ℕ) (hw : w ≤ v) (a : Reg (w+1)) :
    sxDecode v (booleanSignedWordPadTo w v hw false a) = sxDecode w a := by
  rcases Nat.exists_eq_add_of_le hw with ⟨e,rfl⟩
  have he : booleanSignedWordPadTo w (w+e) (by omega) false a = booleanSignedWordPad w e false a := by
    funext j
    dsimp only [booleanSignedWordPadTo,booleanSignedWordPad]
    split_ifs <;> first | rfl | omega
  rw [he]
  exact boolean_signed_word_pad_value w e a

/-- The binary signed program evaluates the operation graph on the padded operand words. -/
private theorem sx_binary_word {M a b o : ℕ} (p : BooleanDAGWord M (a+1))
    (q : BooleanDAGWord M (b+1)) (h : BooleanDAGWord (2*max a b+2) (o+1)) (x : Reg M)
    (hq : booleanDAGValue q.graph x q.zero=false) :
    let W := max a b
    let A := booleanSignedWordPadTo a W (Nat.le_max_left _ _) false (sxWord p x)
    let B := booleanSignedWordPadTo b W (Nat.le_max_right _ _) false (sxWord q x)
    sxWord (booleanSignedProgramBinary p q h) x =
      fun j => booleanDAGValue h.graph (booleanSignedPairSelect W A B) (h.output j) := by
  (try dsimp only)
  let t := booleanDAGAppendWord p.graph (fun j => ⟨j.val,by have := j.isLt; omega⟩) q
  let A : Fin (a+1) → Fin (M+t.nodes) := fun j =>
    Fin.castLE (by change M+p.nodes ≤ M+(p.nodes+q.nodes); omega) (p.output j)
  let A' := booleanSignedWordPadTo a (max a b) (Nat.le_max_left _ _) t.zero A
  let B' := booleanSignedWordPadTo b (max a b) (Nat.le_max_right _ _) t.zero t.output
  have hi : (fun j => booleanDAGValue p.graph x (⟨j.val,by have := j.isLt; omega⟩ : Fin (M+p.nodes))) = x :=
    funext (fun j => sx_input p.graph x j)
  have ht : sxWord t x = sxWord q x := by
    funext j
    change booleanDAGValue (booleanDAGAppendWord p.graph _ q).graph x
        ((booleanDAGAppendWord p.graph _ q).output j)=_
    rw [sx_append_value,hi]
    rfl
  have hz : booleanDAGValue t.graph x t.zero=false := by
    change booleanDAGValue (booleanDAGAppendWord p.graph _ q).graph x
        (booleanDAGAppendWord p.graph _ q).zero=false
    rw [sx_append_zero,hi]
    exact hq
  have hA : (fun j => booleanDAGValue t.graph x (A j))=sxWord p x :=
    funext (fun j => sx_append_old _ _ _ _ (p.output j))
  have hpa : (fun j => booleanDAGValue t.graph x (A' j)) =
      booleanSignedWordPadTo a (max a b) (Nat.le_max_left _ _) false (sxWord p x) := by
    rw [show A'=booleanSignedWordPadTo a (max a b) (Nat.le_max_left _ _) t.zero A from rfl,sx_pad_map _ _ _ _ _ _ hz,hA]
  have hpb : (fun j => booleanDAGValue t.graph x (B' j)) =
      booleanSignedWordPadTo b (max a b) (Nat.le_max_right _ _) false (sxWord q x) := by
    rw [show B'=booleanSignedWordPadTo b (max a b) (Nat.le_max_right _ _) t.zero t.output from rfl,sx_pad_map _ _ _ _ _ _ hz]
    exact congrArg (booleanSignedWordPadTo b (max a b) (Nat.le_max_right _ _) false) ht
  have hr : (fun j => booleanDAGValue t.graph x (booleanSignedPairSelect (max a b) A' B' j)) =
      booleanSignedPairSelect (max a b)
        (booleanSignedWordPadTo a (max a b) (Nat.le_max_left _ _) false (sxWord p x))
        (booleanSignedWordPadTo b (max a b) (Nat.le_max_right _ _) false (sxWord q x)) := by
    rw [sx_pair_fun,hpa,hpb]
  change (fun j => booleanDAGValue (booleanDAGAppendWord t.graph (booleanSignedPairSelect (max a b) A' B') h).graph x
    ((booleanDAGAppendWord t.graph (booleanSignedPairSelect (max a b) A' B') h).output j)) = _
  funext j
  rw [sx_append_value,hr]

/-- The binary signed addition program decodes to the sum of the operand values when the second
zero vertex is false. -/
private theorem sx_add_value {M a b : ℕ} (p : BooleanDAGWord M (a+1))
    (q : BooleanDAGWord M (b+1)) (x : Reg M) (hq : booleanDAGValue q.graph x q.zero=false) :
    sxDecode (max a b+1) (sxWord (booleanSignedProgramBinary p q (booleanWordSignedAddProgram (max a b))) x) =
      sxDecode a (sxWord p x)+sxDecode b (sxWord q x) := by
  rw [sx_binary_word _ _ _ _ hq]
  let W := max a b
  let A := booleanSignedWordPadTo a W (Nat.le_max_left _ _) false (sxWord p x)
  let B := booleanSignedWordPadTo b W (Nat.le_max_right _ _) false (sxWord q x)
  have he := sx_pair_map W A B id
  change booleanSignedPairSelect W A B = booleanWordSignedAddInput W (fun j => A j.castSucc) (fun j => B j.castSucc)
    (A (Fin.last W)) (B (Fin.last W)) at he
  rw [he]
  change booleanWordSignedAddValue W (fun j => A j.castSucc) (fun j => B j.castSucc)
      (A (Fin.last W)) (B (Fin.last W)) = _
  rw [boolean_word_signed_add_value]
  exact congrArg₂ (·+·) (sx_pad_value a W _ _) (sx_pad_value b W _ _)

/-- The binary signed multiplication program decodes to the product of the operand values when
the second zero vertex is false. -/
private theorem sx_mul_value {M a b : ℕ} (p : BooleanDAGWord M (a+1))
    (q : BooleanDAGWord M (b+1)) (x : Reg M) (hq : booleanDAGValue q.graph x q.zero=false) :
    sxDecode (2*max a b) (sxWord (booleanSignedProgramBinary p q (booleanWordSignedMulProgram (max a b))) x) =
      sxDecode a (sxWord p x)*sxDecode b (sxWord q x) := by
  rw [sx_binary_word _ _ _ _ hq]
  let W := max a b
  let A := booleanSignedWordPadTo a W (Nat.le_max_left _ _) false (sxWord p x)
  let B := booleanSignedWordPadTo b W (Nat.le_max_right _ _) false (sxWord q x)
  have he := sx_pair_map W A B id
  change booleanSignedPairSelect W A B = booleanWordSignedMulInput W (fun j => A j.castSucc) (fun j => B j.castSucc)
    (A (Fin.last W)) (B (Fin.last W)) at he
  rw [he]
  change booleanWordSignedMulValue W (fun j => A j.castSucc) (fun j => B j.castSucc)
      (A (Fin.last W)) (B (Fin.last W)) = _
  rw [boolean_word_signed_mul_value]
  exact congrArg₂ (·*·) (sx_pad_value a W _ _) (sx_pad_value b W _ _)

/-- The signed ratio program produces the signed division result with the XOR of the operand
sign bits. -/
private theorem sx_ratio_word (w : ℕ) (a b : Reg w) (sa sb : Bool) :
    sxWord (booleanWordSignedRatioProgram w) (booleanWordSignedMulInput w a b sa sb) =
      booleanWordSignedDivResult w a b (sa ^^ sb) := by
  let x := booleanWordSignedMulInput w a b sa sb
  let g : BooleanDAG (2*w+2) 1 := .snoc .nil (.xor ⟨2*w,by omega⟩ ⟨2*w+1,by omega⟩)
  have hr : (fun j : Fin (2*w+1) => booleanDAGValue g x
      (if hj : j.val < 2*w then ⟨j.val,by omega⟩ else ⟨2*w+2,by omega⟩)) =
      booleanWordSignedDivInput w a b (sa ^^ sb) := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · have hn : ¬2*w < 2*w := by omega
      simp only [Fin.val_last,dif_neg hn]
      change booleanDAGValue g x (Fin.last (2*w+2)) = _
      rw [sx_snoc_last]
      change (x (Fin.castSucc (Fin.last (2*w))) ^^ x (Fin.last (2*w+1))) = _
      simp only [x,booleanWordSignedMulInput,Fin.snoc_castSucc,Fin.snoc_last,booleanWordSignedDivInput]
    · simp only [Fin.val_castSucc,dif_pos k.isLt]
      change booleanDAGValue g x (Fin.castLE (by omega) k.castSucc.castSucc) = _
      rw [sx_input]
      simp only [x,booleanWordSignedMulInput,booleanWordSignedDivInput,Fin.snoc_castSucc]
  change (fun j => booleanDAGValue (booleanDAGAppendWord g _ (booleanWordSignedDivProgram w)).graph x
    ((booleanDAGAppendWord g _ (booleanWordSignedDivProgram w)).output j)) = _
  funext j
  rw [sx_append_value,hr]
  rfl

/-- Dividing the magnitude with the combined sign equals `booleanSignedRatio` of the signed
operand values. -/
private theorem sx_ratio_math (w : ℕ) (a b : Reg w) (sa sb : Bool) :
    booleanWordSignedValue w a (sa ^^ sb)/(booleanWordLSBValue w b:ℤ) =
      booleanSignedRatio (booleanWordSignedValue w a sa) (booleanWordSignedValue w b sb) := by
  by_cases hz : booleanWordLSBValue w b=0
  · cases sa <;> cases sb <;> simp [booleanSignedRatio,booleanWordSignedValue,hz]
  · have hb : 0 < booleanWordLSBValue w b := Nat.pos_of_ne_zero hz
    have hn : ¬(booleanWordLSBValue w b:ℤ)<0 := by omega
    cases sa <;> cases sb <;> simp [booleanSignedRatio,booleanWordSignedValue,hb,hn]

/-- The binary signed ratio program decodes to `booleanSignedRatio` of its operand values when
the second zero vertex is false. -/
private theorem sx_ratio_value {M a b : ℕ} (p : BooleanDAGWord M (a+1))
    (q : BooleanDAGWord M (b+1)) (x : Reg M) (hq : booleanDAGValue q.graph x q.zero=false) :
    sxDecode (max a b+2) (sxWord (booleanSignedProgramBinary p q (booleanWordSignedRatioProgram (max a b))) x) =
      booleanSignedRatio (sxDecode a (sxWord p x)) (sxDecode b (sxWord q x)) := by
  rw [sx_binary_word _ _ _ _ hq]
  let W := max a b
  let A := booleanSignedWordPadTo a W (Nat.le_max_left _ _) false (sxWord p x)
  let B := booleanSignedWordPadTo b W (Nat.le_max_right _ _) false (sxWord q x)
  have he := sx_pair_map W A B id
  change booleanSignedPairSelect W A B = booleanWordSignedMulInput W (fun j => A j.castSucc) (fun j => B j.castSucc)
    (A (Fin.last W)) (B (Fin.last W)) at he
  rw [he]
  change sxDecode (W+2) (sxWord (booleanWordSignedRatioProgram W)
    (booleanWordSignedMulInput W (fun j => A j.castSucc) (fun j => B j.castSucc) (A (Fin.last W)) (B (Fin.last W)))) = _
  rw [sx_ratio_word]
  change booleanWordSignedDivValue W (fun j => A j.castSucc) (fun j => B j.castSucc)
      (A (Fin.last W) ^^ B (Fin.last W)) = _
  rw [boolean_word_signed_div_value,sx_ratio_math]
  exact congrArg₂ booleanSignedRatio (sx_pad_value a W _ _) (sx_pad_value b W _ _)

/-- The signed input expression selects the corresponding contiguous input word. -/
private theorem sx_input_word {r : ℕ} (w : ℕ) (i : Fin r) (x : Reg (r*(w+1))) :
    sxWord (booleanSignedExprProgram w (.input i)) x =
      fun j : Fin (w+1) => x ⟨i.val*(w+1)+j.val,by have := i.isLt; have := j.isLt; nlinarith⟩ := by
  funext j
  exact sx_input _ x ⟨i.val*(w+1)+j.val,by have := i.isLt; have hj : j.val < w+1 := j.isLt; nlinarith⟩

/-- The power of two expression produces the word whose only true bit has index `q`. -/
private theorem sx_pow_word {r : ℕ} (w q : ℕ) (x : Reg (r*(w+1))) :
    sxWord (booleanSignedExprProgram w (.pow2 q)) x = (fun j => decide (j.val=q)) := by
  funext j
  dsimp only [sxWord,booleanSignedExprProgram,booleanSignedExprWidth]
  by_cases hj : j.val=q
  · rw [if_pos hj,show decide (j.val=q)=true by simp [hj]]
    exact sx_snoc_last _ _ _
  · rw [if_neg hj,show decide (j.val=q)=false by simp [hj]]
    exact (sx_snoc_old _ _ _ _).trans (sx_snoc_last _ _ _)

/-- The word with its only true bit at index `q` decodes to the corresponding integer power of
two. -/
private theorem sx_pow_decode (q : ℕ) :
    sxDecode (q+1) (fun j => decide (j.val=q))=(2:ℤ)^q := by
  have hm : booleanWordLSBValue (q+1) (fun j => decide (j.val=q))=2^q := by
    classical
    rw [boolean_word_lsb_value]
    have he (j : Fin (q+1)) : ((if decide (j.val=q) then 1 else 0)*2^j.val : ℕ) =
        if j=(⟨q,by omega⟩ : Fin (q+1)) then 2^q else 0 := by
      by_cases hj : j.val=q
      · have hj' : j=(⟨q,by omega⟩ : Fin (q+1)) := Fin.ext hj
        simp [hj']
      · have hj' : j≠(⟨q,by omega⟩ : Fin (q+1)) := by intro h; exact hj (congrArg Fin.val h)
        simp [hj,hj']
    simp_rw [he]
    simp
  change (if decide (q+1=q) then -(booleanWordLSBValue (q+1) (fun j => decide (j.val=q)):ℤ)
    else (booleanWordLSBValue (q+1) (fun j => decide (j.val=q)):ℤ))=(2:ℤ)^q
  rw [show decide (q+1=q)=false by simp]
  simp only [Bool.false_eq_true,ite_false,hm,Nat.cast_pow,Nat.cast_ofNat]

/-- The negation expression preserves magnitude bits and flips the sign bit. -/
private theorem sx_neg_word {r : ℕ} (w : ℕ) (a : BooleanSignedExpr r) (x : Reg (r*(w+1))) :
    sxWord (booleanSignedExprProgram w (.neg a)) x =
      Fin.snoc (fun j => sxWord (booleanSignedExprProgram w a) x j.castSucc)
        (!(sxWord (booleanSignedExprProgram w a) x (Fin.last (booleanSignedExprWidth w a)))) := by
  change (fun j : Fin (booleanSignedExprWidth w a+1) => sxWord (booleanSignedExprProgram w (.neg a)) x j) = _
  funext j
  dsimp only [sxWord,booleanSignedExprProgram,booleanSignedExprWidth]
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [Fin.val_last,lt_self_iff_false,Fin.snoc_last]
    exact sx_snoc_last _ _ _
  · simp only [Fin.val_castSucc,dif_pos k.isLt,Fin.snoc_castSucc]
    exact sx_snoc_old _ _ _ _

/-- Flipping the sign bit of a signed word negates its decoded integer value. -/
private theorem sx_decode_neg (v : ℕ) (a : Reg (v+1)) :
    sxDecode v (Fin.snoc (fun j => a j.castSucc) (!(a (Fin.last v)))) = -sxDecode v a := by
  simp only [sxDecode,Fin.snoc_castSucc,Fin.snoc_last,booleanWordSignedValue]
  cases a (Fin.last v) <;> simp

/-- Signed word shifting commutes with Boolean evaluation when the inserted zero vertex
evaluates to false. -/
private theorem sx_shift_map {α : Type*} (w q : ℕ) (z : α) (a : Fin (w+1) → α)
    (f : α → Bool) (hz : f z=false) :
    (fun j => f (booleanSignedWordShift w q z a j)) = booleanSignedWordShift w q false (fun j => f (a j)) := by
  funext j
  dsimp only [booleanSignedWordShift]
  split_ifs <;> first | rfl | exact hz

/-- The compiled signed expression value equals its mathematical evaluation on the decoded
inputs. -/
theorem boolean_signed_expr_value {r : ℕ} (w : ℕ) (e : BooleanSignedExpr r) (x : Reg (r*(w+1))) :
    booleanSignedExprValue w e x = booleanSignedExprEval (booleanSignedExprInputValue w x) e := by
  change sxDecode (booleanSignedExprWidth w e) (sxWord (booleanSignedExprProgram w e) x)=_
  induction e with
  | input i =>
    rw [sx_input_word]
    rfl
  | pow2 q =>
    rw [sx_pow_word]
    exact sx_pow_decode q
  | neg a ih =>
    rw [sx_neg_word]
    change sxDecode (booleanSignedExprWidth w a) (Fin.snoc _ _) = -booleanSignedExprEval
        (booleanSignedExprInputValue w x) a
    rw [sx_decode_neg,ih]
  | shift a q ih =>
    change sxDecode (booleanSignedExprWidth w a+q)
      (fun j => booleanDAGValue (booleanSignedExprProgram w a).graph x
        (booleanSignedWordShift (booleanSignedExprWidth w a) q (booleanSignedExprProgram w a).zero
          (booleanSignedExprProgram w a).output j)) = _
    rw [sx_shift_map _ _ _ _ _ (boolean_signed_expr_zero w a x)]
    exact (boolean_signed_word_shift_value _ _ _).trans (congrArg ((2:ℤ)^q*·) ih)
  | add a b ihA ihB =>
    change sxDecode (max (booleanSignedExprWidth w a) (booleanSignedExprWidth w b)+1)
      (sxWord (booleanSignedProgramBinary _ _ _) x) = _
    rw [sx_add_value _ _ _ (boolean_signed_expr_zero w b x),ihA,ihB]
    rfl
  | mul a b ihA ihB =>
    change sxDecode (2*max (booleanSignedExprWidth w a) (booleanSignedExprWidth w b))
      (sxWord (booleanSignedProgramBinary _ _ _) x) = _
    rw [sx_mul_value _ _ _ (boolean_signed_expr_zero w b x),ihA,ihB]
    rfl
  | ratio a b ihA ihB =>
    change sxDecode (max (booleanSignedExprWidth w a) (booleanSignedExprWidth w b)+2)
      (sxWord (booleanSignedProgramBinary _ _ _) x) = _
    rw [sx_ratio_value _ _ _ (boolean_signed_expr_zero w b x),ihA,ihB]
    rfl

end QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
