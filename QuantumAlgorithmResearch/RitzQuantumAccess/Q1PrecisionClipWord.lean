import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PrecisionClipWordData
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGSignedLowWord
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncoding
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedAddition
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGRoot
import Qatlib.Foundations.PureStateMath.Qubit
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

/-! Exact signed floor conversion and actual symmetric clipping. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] q1PrecisionClipWordProgram q1PrecisionClipDivide q1PrecisionClipCompare
  booleanWordSignedDivProgram booleanWordMuxDAG

private def pcDecode (w : ℕ) (a : Reg (w+1)) : ℤ :=
  booleanWordSignedValue w (fun j => a j.castSucc) (a (Fin.last w))

private theorem pc_append_value {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin o) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x ((booleanDAGAppendWord g r h).output j) =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) (h.output j) :=
  boolean_dag_splice_value _ _ _ _ _
private theorem pc_append_old {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin (M+K)) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x
      (Fin.castLE (by dsimp [booleanDAGAppendWord]; omega) j) = booleanDAGValue g x j :=
  boolean_dag_splice_prefix _ _ _ _ _


private theorem pc_snoc_old {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) (j : Fin (M+n)) :
    booleanDAGValue (g.snoc node) x (Fin.castLE (by omega) j) = booleanDAGValue g x j := by
  change booleanDAGValue (g.snoc node) x j.castSucc = _
  simp only [booleanDAGValue,Fin.lastCases_castSucc]


private theorem pc_snoc_last {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) :
    booleanDAGValue (g.snoc node) x (Fin.last (M+n)) = booleanNodeValue node (booleanDAGValue g x) := by
  simp only [booleanDAGValue]
  exact Fin.lastCases_last (n := M+n) (motive := fun _ => Bool)
    (last := booleanNodeValue node (booleanDAGValue g x)) (cast := booleanDAGValue g x)

private theorem pc_pair_map {α : Type*} (w : ℕ) (a b : Fin (w+1) → α) (f : α → Bool) :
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


private theorem pc_input {M n : ℕ} (g : BooleanDAG M n) (x : Reg M) (j : Fin M) :
    booleanDAGValue g x (Fin.castLE (by omega) j) = x j := by
  induction g with
  | nil => rfl
  | @snoc n g node ih =>
    change booleanDAGValue (g.snoc node) x (Fin.castSucc (Fin.castLE (Nat.le_add_right M n) j)) = x j
    simpa only [booleanDAGValue,Fin.lastCases_castSucc] using ih
private def pcWord {M O : ℕ} (p : BooleanDAGWord M O) (x : Reg M) : Reg O :=
  fun j => booleanDAGValue p.graph x (p.output j)
private theorem pc_append_zero {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x (booleanDAGAppendWord g r h).zero =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) h.zero :=
  boolean_dag_splice_value _ _ _ _ _
private theorem pc_pair_fun {α : Type*} (w : ℕ) (a b : Fin (w+1) → α) (f : α → Bool) :
    (fun j => f (booleanSignedPairSelect w a b j)) =
      booleanSignedPairSelect w (fun j => f (a j)) (fun j => f (b j)) := by
  funext j
  dsimp only [booleanSignedPairSelect]
  split_ifs <;> rfl
private theorem pc_pad_map {α : Type*} (w v : ℕ) (hw : w  ≤  v) (z : α)
    (a : Fin (w+1) → α) (f : α → Bool) (hz : f z=false) :
    (fun j => f (booleanSignedWordPadTo w v hw z a j)) =
      booleanSignedWordPadTo w v hw false (fun j => f (a j)) := by
  funext j
  dsimp only [booleanSignedWordPadTo,booleanSignedWordPad]
  split_ifs <;> first | rfl | exact hz
private theorem pc_pad_value (w v : ℕ) (hw : w  ≤  v) (a : Reg (w+1)) :
    pcDecode v (booleanSignedWordPadTo w v hw false a) = pcDecode w a := by
  rcases Nat.exists_eq_add_of_le hw with ⟨e,rfl⟩
  have he : booleanSignedWordPadTo w (w+e) (by omega) false a = booleanSignedWordPad w e false a := by
    funext j
    dsimp only [booleanSignedWordPadTo,booleanSignedWordPad]
    split_ifs <;> first | rfl | omega
  rw [he]
  exact boolean_signed_word_pad_value w e a
private theorem pc_unsigned_pair {α : Type*} (w : ℕ) (a b : Fin w → α) (f : α → Bool) :
    (fun j => f (booleanRootPair w a b j))=booleanWordAdderInput w (fun j => f (a j)) (fun j => f (b j)) := by
  funext j
  dsimp only [booleanRootPair,booleanWordAdderInput]
  split_ifs <;> rfl
private theorem pc_snoc_map {α : Type*} (n : ℕ) (a : Fin n → α) (z : α) (f : α → Bool) :
    (fun j => f ((Fin.snoc a z : Fin (n+1) → α) j))=(Fin.snoc (fun j => f (a j)) (f z) : Reg (n+1)) := by
  funext j
  refine Fin.lastCases ?_ (fun _ => ?_) j
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]

private theorem pc_start_base (w : ℕ) (x : Reg (w+1)) (i : Fin 2) :
    booleanDAGValue (q1PrecisionClipStart w).graph x ⟨w+1+i.val,by change w+1+i.val<w+1+2; have := i.isLt; omega⟩=decide (i.val=1) := by
  fin_cases i
  · change booleanDAGValue (((.nil : BooleanDAG (w+1) 0).snoc (.constant false)).snoc (.constant true)) x
      (Fin.castSucc (Fin.last (w+1)))=false
    exact (pc_snoc_old _ _ _ _).trans (pc_snoc_last _ _ _)
  · change booleanDAGValue (((.nil : BooleanDAG (w+1) 0).snoc (.constant false)).snoc (.constant true)) x
      (Fin.last (w+1+1))=true
    exact pc_snoc_last _ _ _
private theorem pc_div_base (w : ℕ) (x : Reg (w+1)) (i : Fin 2) :
    booleanDAGValue (q1PrecisionClipDivide w).graph x ⟨w+1+i.val,by
      unfold q1PrecisionClipDivide
      change w+1+i.val<w+1+(2+(booleanWordSignedDivProgram (q1PrecisionClipDivWidth w)).nodes)
      have := i.isLt; omega⟩=decide (i.val=1) := by
  unfold q1PrecisionClipDivide
  exact (pc_append_old _ _ _ x (⟨w+1+i.val,by change w+1+i.val<w+1+2; have := i.isLt; omega⟩)).trans (pc_start_base w x i)
private theorem pc_div_zero (w : ℕ) (x : Reg (w+1)) :
    booleanDAGValue (q1PrecisionClipDivide w).graph x (q1PrecisionClipDivide w).zero=false := by
  unfold q1PrecisionClipDivide
  exact (pc_append_old _ _ _ x _).trans (pc_start_base w x ⟨0,by decide⟩)
private theorem pc_div_one (w : ℕ) (x : Reg (w+1)) :
    booleanDAGValue (q1PrecisionClipDivide w).graph x (q1PrecisionClipOne w)=true := by
  exact pc_div_base w x ⟨1,by decide⟩
private theorem pc_literal_map {α : Type*} (W N : ℕ) (z o : α) (f : α → Bool)
    (hz : f z=false) (ho : f o=true) :
    (fun k => f (if booleanWordEncode W N k then o else z))=booleanWordEncode W N := by
  funext k
  cases hb : booleanWordEncode W N k
  · simp only [Bool.false_eq_true,ite_false]
    exact hz
  · simp only [ite_true]
    exact ho
private def pcPaddedInput (w : ℕ) (x : Reg (w+1)) : Reg (q1PrecisionClipDivWidth w+1) :=
  booleanSignedWordPadTo w (q1PrecisionClipDivWidth w) (Nat.le_max_left _ _) false x
private theorem pc_start_pad (w : ℕ) (x : Reg (w+1)) :
    let V := q1PrecisionClipDivWidth w
    let zero : Fin (w+1+2) := ⟨w+1,by omega⟩
    let a := booleanSignedWordPadTo w V (Nat.le_max_left _ _) zero
      (fun k => (⟨k.val,by have := k.isLt; omega⟩ : Fin (w+1+2)))
    (fun k => booleanDAGValue (q1PrecisionClipStart w).graph x (a k))=pcPaddedInput w x := by
  dsimp only
  have hi : (fun k : Fin (w+1) => booleanDAGValue (q1PrecisionClipStart w).graph x (⟨k.val,by have := k.isLt; omega⟩))=x :=
    funext (fun k => pc_input _ _ k)
  exact (pc_pad_map _ _ _ _ _ _ (pc_start_base w x ⟨0,by decide⟩)).trans
    (congrArg (booleanSignedWordPadTo w (q1PrecisionClipDivWidth w) (Nat.le_max_left _ _) false) hi)
private def pcDivideImage (w : ℕ) (x : Reg (w+1)) : Reg (2*q1PrecisionClipDivWidth w+1) :=
  fun k => booleanDAGValue (q1PrecisionClipStart w).graph x (q1PrecisionClipDivSource w k)
private theorem pc_div_source (w : ℕ) (x : Reg (w+1)) :
    pcDivideImage w x=booleanWordSignedDivInput (q1PrecisionClipDivWidth w)
      (fun k => pcPaddedInput w x k.castSucc) (booleanWordEncode (q1PrecisionClipDivWidth w) 8)
      (pcPaddedInput w x (Fin.last (q1PrecisionClipDivWidth w))) := by
  let V := q1PrecisionClipDivWidth w
  let zero : Fin (w+1+2) := ⟨w+1,by omega⟩
  let one : Fin (w+1+2) := ⟨w+2,by omega⟩
  let a := booleanSignedWordPadTo w V (Nat.le_max_left _ _) zero
      (fun k => (⟨k.val,by have := k.isLt; omega⟩ : Fin (w+1+2)))
  let D : Fin V → Fin (w+1+2) := fun k => if booleanWordEncode V 8 k then one else zero
  let f := booleanDAGValue (q1PrecisionClipStart w).graph x
  have ha (k : Fin (V+1)) : f (a k)=pcPaddedInput w x k := congrFun (pc_start_pad w x) k
  have hd (k : Fin V) : f (D k)=booleanWordEncode V 8 k := congrFun
    (pc_literal_map V 8 zero one f (pc_start_base w x ⟨0,by decide⟩) (pc_start_base w x ⟨1,by decide⟩)) k
  change (fun k => f ((Fin.snoc (booleanRootPair V (fun k => a k.castSucc) D) (a (Fin.last V)) :
    Fin (2*V+1) → Fin (w+1+2)) k))=_
  rw [pc_snoc_map,pc_unsigned_pair]
  simp only [ha,hd]
  rfl
private theorem pc_div_word (w : ℕ) (x : Reg (w+1)) :
    pcWord (q1PrecisionClipDivide w) x=booleanWordSignedDivResult (q1PrecisionClipDivWidth w)
      (fun k => pcPaddedInput w x k.castSucc) (booleanWordEncode (q1PrecisionClipDivWidth w) 8)
      (pcPaddedInput w x (Fin.last (q1PrecisionClipDivWidth w))) := by
  funext k
  unfold pcWord q1PrecisionClipDivide
  rw [pc_append_value]
  change booleanDAGValue (booleanWordSignedDivProgram (q1PrecisionClipDivWidth w)).graph (pcDivideImage w x)
    ((booleanWordSignedDivProgram (q1PrecisionClipDivWidth w)).output k)=_
  rw [pc_div_source]
  rfl
private theorem pc_div_value (w : ℕ) (x : Reg (w+1)) :
    pcDecode (q1PrecisionClipDivWidth w+2) (pcWord (q1PrecisionClipDivide w) x)=q1PrecisionClipInputValue w x/8 := by
  rw [pc_div_word]
  have h := boolean_word_signed_div_value (q1PrecisionClipDivWidth w) (fun k => pcPaddedInput w x k.castSucc)
    (booleanWordEncode (q1PrecisionClipDivWidth w) 8) (pcPaddedInput w x (Fin.last (q1PrecisionClipDivWidth w)))
  rw [boolean_word_encode_exact _ 8 (by change 4  ≤  max w 4; omega)] at h
  change pcDecode (q1PrecisionClipDivWidth w+2) _=pcDecode (q1PrecisionClipDivWidth w) (pcPaddedInput w x)/8 at h
  rw [h]
  unfold pcPaddedInput
  rw [pc_pad_value]
  rfl

private theorem pc_compare_zero (w q : ℕ) (x : Reg (w+1)) :
    booleanDAGValue (q1PrecisionClipCompare w q).graph x (q1PrecisionClipCompare w q).zero=false := by
  unfold q1PrecisionClipCompare
  exact (pc_append_old _ _ _ x _).trans (pc_div_zero w x)
private theorem pc_compare_lift (w q : ℕ) (x : Reg (w+1)) (k : Fin (w+1+(q1PrecisionClipDivide w).nodes)) :
    booleanDAGValue (q1PrecisionClipCompare w q).graph x (q1PrecisionClipLift w q k)=
      booleanDAGValue (q1PrecisionClipDivide w).graph x k := by
  unfold q1PrecisionClipLift
  unfold q1PrecisionClipCompare
  exact pc_append_old (q1PrecisionClipDivide w).graph (q1PrecisionClipCompareSource w q)
    (q1PrecisionClipCompareKernel (q1PrecisionClipWorkWidth w q)) x k
private theorem pc_finish_old (w q : ℕ) (x : Reg (w+1)) (k : Fin (w+1+(q1PrecisionClipCompare w q).nodes)) :
    booleanDAGValue (q1PrecisionClipWordProgram w q).graph x
      (Fin.castLE (by unfold q1PrecisionClipWordProgram; change w+1+(q1PrecisionClipCompare w q).nodes ≤
        w+1+((q1PrecisionClipCompare w q).nodes+3*q1PrecisionClipWorkWidth w q); omega) k)=
      booleanDAGValue (q1PrecisionClipCompare w q).graph x k := by
  unfold q1PrecisionClipWordProgram
  exact boolean_dag_splice_prefix _ _ _ _ _

theorem q1_precision_clip_word_zero (w q : ℕ) (x : Reg (w+1)) :
    let P := q1PrecisionClipWordProgram w q
    booleanDAGValue P.graph x P.zero=false := by
  unfold q1PrecisionClipWordProgram
  exact (boolean_dag_splice_prefix _ _ _ x _).trans (pc_compare_zero w q x)

theorem q1_precision_clip_word_resources (w q : ℕ) :
    let C := q1PrecisionClipNodeBound w q
    let P := q1PrecisionClipWordProgram w q
    let gs := booleanDAGSteps P.graph P.output
    P.nodes ≤ C ∧ reflectionLegal gs ∧ gs.length ≤ 30*C+q+2 ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      (w+1)+P.nodes+(q+2) ≤ (w+1)+C+q+2 := by
  let V := q1PrecisionClipDivWidth w
  let A := q1PrecisionClipWorkWidth w q
  have hv : V ≤ w+4 := by dsimp [V,q1PrecisionClipDivWidth]; omega
  have hva : V ≤ A := by
    change V ≤  max (V+2) (q+1)
    omega
  have ha : A ≤ w+q+7 := by
    change max (V+2) (q+1) ≤ w+q+7
    omega
  have hvsq := Nat.pow_le_pow_left hva 2
  have hasq := Nat.pow_le_pow_left (show A+1 ≤ w+q+8 by omega) 2
  have hn : (q1PrecisionClipWordProgram w q).nodes ≤ q1PrecisionClipNodeBound w q := by
    have hd := (boolean_word_signed_div_resources V).1
    have hh : (q1PrecisionClipWordProgram w q).nodes ≤ 20*V^2+17*V+13*A+14 := by
      unfold q1PrecisionClipWordProgram q1PrecisionClipCompare q1PrecisionClipDivide q1PrecisionClipCompareKernel
      change 2+(booleanWordSignedDivProgram V).nodes+(7*A+1+3*A+1)+3*A ≤ _
      omega
    calc
      (q1PrecisionClipWordProgram w q).nodes ≤ 20*V^2+17*V+13*A+14 := hh
      _ ≤ 32*(A+1)^2 := by nlinarith
      _ ≤ q1PrecisionClipNodeBound w q := Nat.mul_le_mul_left 32 hasq
  have h := boolean_dag_resources (q1PrecisionClipWordProgram w q).graph (q1PrecisionClipWordProgram w q).output
  exact ⟨hn,h.1,by have := h.2.1; omega,h.2.2.1,h.2.2.2,by omega⟩

theorem q1_precision_clip_word_basis (w q : ℕ) (x : Reg (w+1)) (y : Reg (q+2)) :
    let M := w+1
    let O := q+2
    let P := q1PrecisionClipWordProgram w q
    Run (1 : Matrix (Reg (M+P.nodes+O)) (Reg (M+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x (fun k => y k ^^ q1PrecisionClipWordResult w q x k)) := boolean_dag_basis _ _ _ _

theorem q1_precision_clip_word_coherent (w q : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (w+1) × Reg (q+2))) :
    let M := w+1
    let O := q+2
    let P := q1PrecisionClipWordProgram w q
    Run (1 : Matrix (Reg (M+P.nodes+O)) (Reg (M+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (booleanDAGEmbed M P.nodes O ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O xy.1 (fun k => xy.2 k ^^ q1PrecisionClipWordResult w q xy.1 k)) := boolean_dag_coherent _ _ _

private def pcPad (w q : ℕ) (x : Reg (w+1)) : Reg (q1PrecisionClipWorkWidth w q+1) :=
  booleanSignedWordPadTo (q1PrecisionClipDivWidth w+2) (q1PrecisionClipWorkWidth w q) (Nat.le_max_left _ _)
    false (pcWord (q1PrecisionClipDivide w) x)
private theorem pc_pad_word (w q : ℕ) (x : Reg (w+1)) :
    (fun k => booleanDAGValue (q1PrecisionClipDivide w).graph x (q1PrecisionClipPad w q k))=pcPad w q x := by
  unfold q1PrecisionClipPad pcPad
  exact pc_pad_map _ _ _ _ _ _ (pc_div_zero w x)
private theorem pc_pad_bit (w q : ℕ) (x : Reg (w+1)) (k : Fin (q1PrecisionClipWorkWidth w q+1)) :
    booleanDAGValue (q1PrecisionClipDivide w).graph x (q1PrecisionClipPad w q k)=pcPad w q x k :=
  congrFun (pc_pad_word w q x) k
private theorem pc_pad_value_raw (w q : ℕ) (x : Reg (w+1)) :
    pcDecode (q1PrecisionClipWorkWidth w q) (pcPad w q x)=q1PrecisionClipInputValue w x/8 := by
  unfold pcPad
  rw [pc_pad_value,pc_div_value]
private theorem pc_cap_word (w q : ℕ) (x : Reg (w+1)) :
    (fun k => booleanDAGValue (q1PrecisionClipDivide w).graph x (q1PrecisionClipCap w q k))=
      booleanWordEncode (q1PrecisionClipWorkWidth w q) (2^q) := by
  unfold q1PrecisionClipCap
  exact pc_literal_map _ _ _ _ _ (pc_div_zero w x) (pc_div_one w x)
private theorem pc_cap_bit (w q : ℕ) (x : Reg (w+1)) (k : Fin (q1PrecisionClipWorkWidth w q)) :
    booleanDAGValue (q1PrecisionClipDivide w).graph x (q1PrecisionClipCap w q k)=
      booleanWordEncode (q1PrecisionClipWorkWidth w q) (2^q) k := congrFun (pc_cap_word w q x) k
private theorem pc_cap_value (w q : ℕ) :
    booleanWordLSBValue (q1PrecisionClipWorkWidth w q) (booleanWordEncode (q1PrecisionClipWorkWidth w q) (2^q))=2^q :=
  boolean_word_encode_exact _ _ (by rw [Nat.size_pow]; exact Nat.le_max_right _ _)
private def pcMag (w q : ℕ) (x : Reg (w+1)) : Reg (q1PrecisionClipWorkWidth w q) :=
  fun k => pcPad w q x k.castSucc
private def pcCmpFlag (w q : ℕ) (x : Reg (w+1)) : Bool :=
  (booleanWordCondSubResult (q1PrecisionClipWorkWidth w q)
    (booleanWordEncode (q1PrecisionClipWorkWidth w q) (2^q)) (pcMag w q x)) (Fin.last (q1PrecisionClipWorkWidth w q))
private theorem pc_compare_source (w q : ℕ) (x : Reg (w+1)) :
    (fun k => booleanDAGValue (q1PrecisionClipDivide w).graph x (q1PrecisionClipCompareSource w q k))=
      booleanWordAdderInput (q1PrecisionClipWorkWidth w q)
        (booleanWordEncode (q1PrecisionClipWorkWidth w q) (2^q)) (pcMag w q x) := by
  unfold q1PrecisionClipCompareSource
  rw [pc_unsigned_pair]
  simp only [pc_cap_bit,pc_pad_bit]
  rfl
private theorem pc_compare_word (w q : ℕ) (x : Reg (w+1)) :
    pcWord (q1PrecisionClipCompare w q) x=booleanWordCondSubResult (q1PrecisionClipWorkWidth w q)
      (booleanWordEncode (q1PrecisionClipWorkWidth w q) (2^q)) (pcMag w q x) := by
  funext k
  unfold pcWord q1PrecisionClipCompare
  rw [pc_append_value]
  change booleanDAGValue (booleanWordCondSubDAG (q1PrecisionClipWorkWidth w q))
    (fun t => booleanDAGValue (q1PrecisionClipDivide w).graph x (q1PrecisionClipCompareSource w q t))
    (booleanWordCondSubSelect (q1PrecisionClipWorkWidth w q) k)=_
  rw [pc_compare_source]
  rfl
private theorem pc_compare_flag (w q : ℕ) (x : Reg (w+1)) :
    pcCmpFlag w q x=decide (booleanWordLSBValue (q1PrecisionClipWorkWidth w q) (pcMag w q x) ≤ 2^q) := by
  have h := (boolean_word_cond_sub_value (q1PrecisionClipWorkWidth w q)
    (booleanWordEncode (q1PrecisionClipWorkWidth w q) (2^q)) (pcMag w q x)).1
  rw [pc_cap_value] at h
  exact h
private theorem pc_mux_source (w q : ℕ) (x : Reg (w+1)) :
    (fun k => booleanDAGValue (q1PrecisionClipCompare w q).graph x (q1PrecisionClipMuxSource w q k))=
      booleanWordMuxInput (q1PrecisionClipWorkWidth w q) (pcMag w q x)
        (booleanWordEncode (q1PrecisionClipWorkWidth w q) (2^q)) (pcCmpFlag w q x) := by
  have hf : booleanDAGValue (q1PrecisionClipCompare w q).graph x
      ((q1PrecisionClipCompare w q).output (Fin.last (q1PrecisionClipWorkWidth w q)))=pcCmpFlag w q x :=
    congrFun (pc_compare_word w q x) (Fin.last (q1PrecisionClipWorkWidth w q))
  unfold q1PrecisionClipMuxSource
  rw [pc_snoc_map,pc_unsigned_pair]
  simp only [pc_compare_lift,pc_cap_bit,pc_pad_bit,hf]
  rfl

private def pcMuxWord (w q : ℕ) (x : Reg (w+1)) : Reg (q1PrecisionClipWorkWidth w q) :=
  booleanWordMuxResult (q1PrecisionClipWorkWidth w q) (pcMag w q x)
    (booleanWordEncode (q1PrecisionClipWorkWidth w q) (2^q)) (pcCmpFlag w q x)
private def pcFullWord (w q : ℕ) (x : Reg (w+1)) : Reg (q1PrecisionClipWorkWidth w q+1) :=
  Fin.snoc (pcMuxWord w q x) (pcPad w q x (Fin.last (q1PrecisionClipWorkWidth w q)))
private theorem pc_low_map {α : Type*} (A U : ℕ) (h : U ≤ A) (a : Fin (A+1) → α) (f : α → Bool) :
    (fun k => f (booleanSignedWordLow A U h a k))=booleanSignedWordLow A U h (fun k => f (a k)) := by
  funext k
  refine Fin.lastCases ?_ (fun l => ?_) k
  · simp only [booleanSignedWordLow,Fin.snoc_last]
  · simp only [booleanSignedWordLow,Fin.snoc_castSucc]
private theorem pc_finish_word (w q : ℕ) (x : Reg (w+1)) :
    q1PrecisionClipWordResult w q x=booleanSignedWordLow (q1PrecisionClipWorkWidth w q) (q+1) (Nat.le_max_right _ _) (pcFullWord w q x) := by
  let A := q1PrecisionClipWorkWidth w q
  let p := q1PrecisionClipCompare w q
  let r := q1PrecisionClipMuxSource w q
  let g := booleanDAGSplice p.graph r (booleanWordMuxDAG A)
  let lift : Fin (w+1+p.nodes) → Fin (w+1+(p.nodes+3*A)) := Fin.castLE (by omega)
  let word : Fin (A+1) → Fin (w+1+(p.nodes+3*A)) :=
    Fin.snoc (fun k => booleanSpliceSource r (booleanWordMuxSelect A k))
      (lift (q1PrecisionClipLift w q (q1PrecisionClipPad w q (Fin.last A))))
  have hm (k : Fin A) : booleanDAGValue g x (booleanSpliceSource r (booleanWordMuxSelect A k))=pcMuxWord w q x k := by
    change booleanDAGValue (booleanDAGSplice p.graph r (booleanWordMuxDAG A)) x _=_
    rw [boolean_dag_splice_value]
    change booleanDAGValue (booleanWordMuxDAG A)
      (fun t => booleanDAGValue p.graph x (q1PrecisionClipMuxSource w q t)) (booleanWordMuxSelect A k)=_
    rw [pc_mux_source]
    rfl
  have hs : booleanDAGValue g x (lift (q1PrecisionClipLift w q (q1PrecisionClipPad w q (Fin.last A))))=
      pcPad w q x (Fin.last A) :=
    (boolean_dag_splice_prefix p.graph r (booleanWordMuxDAG A) x _).trans
      ((pc_compare_lift w q x _).trans (pc_pad_bit w q x (Fin.last A)))
  have hw : (fun k => booleanDAGValue g x (word k))=pcFullWord w q x := by
    funext k
    refine Fin.lastCases ?_ (fun l => ?_) k
    · dsimp only [word,pcFullWord,A]
      simp only [Fin.snoc_last]
      exact hs
    · dsimp only [word,pcFullWord,A]
      simp only [Fin.snoc_castSucc]
      exact hm l
  unfold q1PrecisionClipWordResult q1PrecisionClipWordProgram
  exact (pc_low_map A (q+1) (Nat.le_max_right _ _) word (booleanDAGValue g x)).trans
    (congrArg (booleanSignedWordLow A (q+1) (Nat.le_max_right _ _)) hw)
private theorem pc_mux_magnitude (w q : ℕ) (x : Reg (w+1)) :
    booleanWordLSBValue (q1PrecisionClipWorkWidth w q) (pcMuxWord w q x)=
      min (booleanWordLSBValue (q1PrecisionClipWorkWidth w q) (pcMag w q x)) (2^q) := by
  unfold pcMuxWord
  rw [boolean_word_mux_value,pc_compare_flag]
  by_cases h : booleanWordLSBValue (q1PrecisionClipWorkWidth w q) (pcMag w q x) ≤ 2^q
  · simp [h]
  · simp [h,min_def,pc_cap_value]
private theorem pc_decode_abs (A : ℕ) (a : Reg (A+1)) :
    (pcDecode A a).natAbs=booleanWordLSBValue A (fun k => a k.castSucc) := by
  cases hs : a (Fin.last A) <;> simp [pcDecode,booleanWordSignedValue,hs]
private theorem pc_full_fit (w q : ℕ) (x : Reg (w+1)) :
    (pcDecode (q1PrecisionClipWorkWidth w q) (pcFullWord w q x)).natAbs.size ≤ q+1 := by
  rw [pc_decode_abs]
  simp only [pcFullWord,Fin.snoc_castSucc]
  rw [pc_mux_magnitude]
  have h := Nat.size_le_size (min_le_right
    (booleanWordLSBValue (q1PrecisionClipWorkWidth w q) (pcMag w q x)) (2^q))
  simpa only [Nat.size_pow] using h
private theorem pc_signed_clip (m a : ℕ) (s : Bool) :
    (if s then -((min a m:ℕ):ℤ) else ((min a m:ℕ):ℤ))=
      max (-(m:ℤ)) (min (m:ℤ) (if s then -(a:ℤ) else (a:ℤ))) := by
  cases s
  · simp only [Bool.false_eq_true,ite_false]
    by_cases h : a ≤ m
    · have hi : (a:ℤ) ≤ m := by exact_mod_cast h
      rw [min_eq_left h,min_eq_right hi,max_eq_right (by omega)]
    · have hn : m ≤ a := by omega
      have hi : (m:ℤ) ≤ a := by exact_mod_cast hn
      rw [min_eq_right hn,min_eq_left hi,max_eq_right (by omega)]
  · simp only [ite_true]
    by_cases h : a ≤ m
    · have hi : (a:ℤ) ≤ m := by exact_mod_cast h
      rw [min_eq_left h,min_eq_right (by omega : -(a:ℤ) ≤ m),max_eq_right (by omega)]
    · have hn : m ≤ a := by omega
      have hi : (m:ℤ) ≤ a := by exact_mod_cast hn
      rw [min_eq_right hn,min_eq_right (by omega : -(a:ℤ) ≤ m),max_eq_left (by omega)]
private theorem pc_full_value (w q : ℕ) (x : Reg (w+1)) :
    pcDecode (q1PrecisionClipWorkWidth w q) (pcFullWord w q x)=
      gaussianClampScalar q (q1PrecisionClipInputValue w x/8) := by
  have h := pc_signed_clip (2^q)
    (booleanWordLSBValue (q1PrecisionClipWorkWidth w q) (pcMag w q x))
    (pcPad w q x (Fin.last (q1PrecisionClipWorkWidth w q)))
  have he : pcDecode (q1PrecisionClipWorkWidth w q) (pcFullWord w q x)=
      gaussianClampScalar q (pcDecode (q1PrecisionClipWorkWidth w q) (pcPad w q x)) := by
    unfold pcDecode
    simp only [pcFullWord,Fin.snoc_castSucc,Fin.snoc_last,booleanWordSignedValue]
    rw [pc_mux_magnitude]
    simp only [gaussianClampScalar]
    simp only [Nat.cast_pow,Nat.cast_ofNat] at h
    exact h
  rw [he,pc_pad_value_raw]

theorem q1_precision_clip_word_value (w q : ℕ) (x : Reg (w+1)) :
    q1PrecisionClipWordValue w q x=gaussianClampScalar q (gaussianShiftScalar (q+3) q (q1PrecisionClipInputValue w x)) := by
  change pcDecode (q+1) (q1PrecisionClipWordResult w q x)=_
  rw [pc_finish_word]
  have hl := boolean_signed_word_low_value (q1PrecisionClipWorkWidth w q) (q+1) (Nat.le_max_right _ _)
    (pcFullWord w q x) (pc_full_fit w q x)
  change pcDecode (q+1) (booleanSignedWordLow (q1PrecisionClipWorkWidth w q) (q+1) (Nat.le_max_right _ _) (pcFullWord w q x))=
    pcDecode (q1PrecisionClipWorkWidth w q) (pcFullWord w q x) at hl
  rw [hl,pc_full_value]
  unfold gaussianShiftScalar
  rw [if_neg (by omega : ¬q+3 ≤ q)]
  simp only [Nat.add_sub_cancel_left,show (2:ℤ)^3=8 by decide]

end QuantumAlgorithmResearch.RitzQuantumAccess
