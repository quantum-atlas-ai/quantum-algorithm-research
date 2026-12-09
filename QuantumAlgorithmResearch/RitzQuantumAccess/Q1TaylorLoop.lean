import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TaylorLoopData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TaylorStep
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGSignedLowWord
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicAccuracy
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

/-! The shared graph follows the original Taylor recurrence without losing bits. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] q1TaylorLoopProgram q1TaylorStepProgram

private theorem tl_append_value {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin o) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x ((booleanDAGAppendWord g r h).output j) =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) (h.output j) :=
  boolean_dag_splice_value _ _ _ _ _
private theorem tl_append_old {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin (M+K)) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x
      (Fin.castLE (by dsimp [booleanDAGAppendWord]; omega) j) = booleanDAGValue g x j :=
  boolean_dag_splice_prefix _ _ _ _ _


private theorem tl_snoc_old {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) (j : Fin (M+n)) :
    booleanDAGValue (g.snoc node) x (Fin.castLE (by omega) j) = booleanDAGValue g x j := by
  change booleanDAGValue (g.snoc node) x j.castSucc = _
  simp only [booleanDAGValue,Fin.lastCases_castSucc]


private theorem tl_input {M n : ℕ} (g : BooleanDAG M n) (x : Reg M) (j : Fin M) :
    booleanDAGValue g x (Fin.castLE (by omega) j) = x j := by
  induction g with
  | nil => rfl
  | @snoc n g node ih =>
    change booleanDAGValue (g.snoc node) x (Fin.castSucc (Fin.castLE (Nat.le_add_right M n) j)) = x j
    simpa only [booleanDAGValue,Fin.lastCases_castSucc] using ih

private theorem tl_snoc_last {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) :
    booleanDAGValue (g.snoc node) x (Fin.last (M+n)) = booleanNodeValue node (booleanDAGValue g x) := by
  simp only [booleanDAGValue]
  exact Fin.lastCases_last (n := M+n) (motive := fun _ => Bool)
    (last := booleanNodeValue node (booleanDAGValue g x)) (cast := booleanDAGValue g x)


private theorem tl_round_old (w D n i : ℕ) (p : Q1TaylorLoopState w (q1TaylorLoopWidth w D n))
    (x : Reg (2*(w+1))) (k : Fin (2*(w+1)+p.nodes)) :
    booleanDAGValue (q1TaylorLoopRound w D n i p).graph x
      (Fin.castLE (by change 2*(w+1)+p.nodes ≤ 2*(w+1)+(p.nodes+(q1TaylorStepProgram (q1TaylorLoopWidth w D n) D i).nodes); omega) k)=
      booleanDAGValue p.graph x k := by
  dsimp only [q1TaylorLoopRound]
  exact tl_append_old _ _ _ _ _
private theorem tl_start_zero (w W : ℕ) (x : Reg (2*(w+1))) :
    booleanDAGValue (q1TaylorLoopStart w W).graph x (q1TaylorLoopStart w W).zero=false := by
  change booleanDAGValue (((.nil : BooleanDAG (2*(w+1)) 0).snoc (.constant false)).snoc (.constant true)) x
    (Fin.castSucc (Fin.last (2*(w+1))))=false
  exact (tl_snoc_old _ _ _ _).trans (tl_snoc_last _ _ _)
private theorem tl_start_one (w W : ℕ) (x : Reg (2*(w+1))) :
    booleanDAGValue (q1TaylorLoopStart w W).graph x (q1TaylorLoopStart w W).one=true := by
  change booleanDAGValue (((.nil : BooleanDAG (2*(w+1)) 0).snoc (.constant false)).snoc (.constant true)) x
    (Fin.last (2*(w+1)+1))=true
  exact tl_snoc_last _ _ _
private theorem tl_prefix_constants (w D n : ℕ) (x : Reg (2*(w+1))) (i : ℕ) :
    booleanDAGValue (q1TaylorLoopPrefix w D n i).graph x (q1TaylorLoopPrefix w D n i).zero=false ∧
      booleanDAGValue (q1TaylorLoopPrefix w D n i).graph x (q1TaylorLoopPrefix w D n i).one=true := by
  induction i with
  | zero => exact ⟨tl_start_zero _ _ _,tl_start_one _ _ _⟩
  | succ i ih =>
    dsimp only [q1TaylorLoopPrefix,q1TaylorLoopRound]
    exact ⟨(tl_append_old _ _ _ x _).trans ih.1,(tl_append_old _ _ _ x _).trans ih.2⟩

theorem q1_taylor_loop_zero (w D n : ℕ) (x : Reg (2*(w+1))) :
    let P := q1TaylorLoopProgram w D n
    booleanDAGValue P.graph x P.zero=false := by
  unfold q1TaylorLoopProgram
  exact (tl_prefix_constants w D n x n).1

private theorem tl_scale_bits (w D n i : ℕ) (hi : i<n) :
    (q1TaylorStepScale D i).size≤q1TaylorLoopWidth w D n := by
  have hc : 2*w+D.size+(n+1).size+2 ≤ q1TaylorLoopWidth w D n := by
    have h : 2*w+D.size+(n+1).size+2 ≤ (n+1)*(2*w+D.size+(n+1).size+2) := Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [q1TaylorLoopWidth]
    omega
  have hh := gaussian_integer_mul_bits ((i+1:ℕ):ℤ) (D:ℤ) (n+1).size D.size
    (by simpa only [Int.natAbs_natCast] using Nat.size_le_size (by omega : i+1≤n+1))
    (by simp only [Int.natAbs_natCast,le_refl])
  have hs : (q1TaylorStepScale D i).size ≤ (n+1).size+D.size := by
    simpa only [q1TaylorStepScale,←Int.natCast_mul,Int.natAbs_natCast] using hh
  omega
private theorem tl_step_nodes (w D n i : ℕ) (hi : i<n) :
    (q1TaylorStepProgram (q1TaylorLoopWidth w D n) D i).nodes≤
      2048*(2*q1TaylorLoopWidth w D n+5)^2+3 := by
  have hs := tl_scale_bits w D n i hi
  have he : q1TaylorStepOperandWidth (q1TaylorLoopWidth w D n) D i=q1TaylorLoopWidth w D n+1 := by
    dsimp only [q1TaylorStepOperandWidth]
    omega
  have hu : q1TaylorStepWidth (q1TaylorLoopWidth w D n) D i=2*q1TaylorLoopWidth w D n+4 := by
    rw [q1TaylorStepWidth,he]
    omega
  have hn := (q1_taylor_step_resources (q1TaylorLoopWidth w D n) D i).2.2.1
  simpa only [q1TaylorStepNodeBound,hu,Nat.add_assoc] using hn
private theorem tl_prefix_nodes (w D n i : ℕ) (hi : i≤n) :
    (q1TaylorLoopPrefix w D n i).nodes≤2+i*(2048*(2*q1TaylorLoopWidth w D n+5)^2+3) := by
  induction i with
  | zero => change 2≤2+0*_; simp
  | succ i ih =>
    have hh := ih (by omega)
    have hs := tl_step_nodes w D n i (by omega)
    change (q1TaylorLoopPrefix w D n i).nodes+(q1TaylorStepProgram (q1TaylorLoopWidth w D n) D i).nodes≤_
    rw [Nat.succ_mul i (2048*(2*q1TaylorLoopWidth w D n+5)^2+3)]
    omega

theorem q1_taylor_loop_resources (w D n : ℕ) :
    let W := q1TaylorLoopWidth w D n
    let C := q1TaylorLoopNodeBound w D n
    let P := q1TaylorLoopProgram w D n
    let gs := booleanDAGSteps P.graph P.output
    P.nodes≤C ∧ reflectionLegal gs ∧ gs.length≤30*C+5*(W+1) ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      2*(w+1)+P.nodes+5*(W+1)≤2*(w+1)+C+5*(W+1) := by
  have hn := tl_prefix_nodes w D n n (le_refl n)
  have hn' : (q1TaylorLoopProgram w D n).nodes≤q1TaylorLoopNodeBound w D n := by
    unfold q1TaylorLoopProgram
    exact hn
  have h := boolean_dag_resources (q1TaylorLoopProgram w D n).graph (q1TaylorLoopProgram w D n).output
  exact ⟨hn',h.1,by have := h.2.1; omega,h.2.2.1,h.2.2.2,by omega⟩

theorem q1_taylor_loop_basis (w D n : ℕ) (x : Reg (2*(w+1))) (y : Reg (5*(q1TaylorLoopWidth w D n+1))) :
    let M := 2*(w+1)
    let O := 5*(q1TaylorLoopWidth w D n+1)
    let P := q1TaylorLoopProgram w D n
    Run (1 : Matrix (Reg (M+P.nodes+O)) (Reg (M+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x (fun k => y k ^^ q1TaylorLoopResult w D n x k)) := boolean_dag_basis _ _ _ _

theorem q1_taylor_loop_coherent (w D n : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (2*(w+1)) × Reg (5*(q1TaylorLoopWidth w D n+1)))) :
    let M := 2*(w+1)
    let O := 5*(q1TaylorLoopWidth w D n+1)
    let P := q1TaylorLoopProgram w D n
    Run (1 : Matrix (Reg (M+P.nodes+O)) (Reg (M+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (booleanDAGEmbed M P.nodes O ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O xy.1 (fun k => xy.2 k ^^ q1TaylorLoopResult w D n xy.1 k)) := boolean_dag_coherent _ _ _
private theorem tl_pad_map {α : Type*} (E v : ℕ) (hw : E ≤ v) (z : α)
    (a : Fin (E+1) → α) (f : α → Bool) (hz : f z=false) :
    (fun j => f (booleanSignedWordPadTo E v hw z a j)) =
      booleanSignedWordPadTo E v hw false (fun j => f (a j)) := by
  funext j
  dsimp only [booleanSignedWordPadTo,booleanSignedWordPad]
  split_ifs <;> first | rfl | exact hz
private def tlDecode (w : ℕ) (a : Reg (w+1)) : ℤ :=
  booleanWordSignedValue w (fun j => a j.castSucc) (a (Fin.last w))
private theorem tl_pad_value (w v : ℕ) (hw : w ≤ v) (a : Reg (w+1)) :
    tlDecode v (booleanSignedWordPadTo w v hw false a)=tlDecode w a := by
  rcases Nat.exists_eq_add_of_le hw with ⟨e,rfl⟩
  have he : booleanSignedWordPadTo w (w+e) (by omega) false a=booleanSignedWordPad w e false a := by
    funext j
    dsimp only [booleanSignedWordPadTo,booleanSignedWordPad]
    split_ifs <;> first | rfl | omega
  rw [he]
  exact boolean_signed_word_pad_value w e a
private theorem tl_slot_div (E s : ℕ) (k : Fin (E+1)) : (s*(E+1)+k.val)/(E+1)=s := by
  rw [Nat.mul_comm s,Nat.mul_add_div (by omega),Nat.div_eq_of_lt k.isLt,add_zero]
private theorem tl_slot_mod (E s : ℕ) (k : Fin (E+1)) : (s*(E+1)+k.val)%(E+1)=k.val := by
  rw [Nat.mul_comm s,Nat.mul_add_mod,Nat.mod_eq_of_lt k.isLt]

private def tlInputWord (w : ℕ) (x : Reg (2*(w+1))) (s : Fin 2) : Reg (w+1) :=
  fun k => x ⟨s.val*(w+1)+k.val,by have := s.isLt; have := k.isLt; nlinarith⟩
private def tlStateWord (w W : ℕ) (p : Q1TaylorLoopState w W) (x : Reg (2*(w+1))) (s : Fin 5) : Reg (W+1) :=
  fun k => booleanDAGValue p.graph x (p.output ⟨s.val*(W+1)+k.val,by have := s.isLt; have := k.isLt; nlinarith⟩)
private def tlStateValue (w W : ℕ) (p : Q1TaylorLoopState w W) (x : Reg (2*(w+1))) (s : Fin 5) : ℤ :=
  tlDecode W (tlStateWord w W p x s)
private def tlSourceImage (w W : ℕ) (hW : w≤W) (p : Q1TaylorLoopState w W) (x : Reg (2*(w+1))) : Reg (7*(W+1)) :=
  fun k => booleanDAGValue p.graph x (q1TaylorLoopSource w W hW p k)
private theorem tl_source_raw (w W : ℕ) (hW : w≤W) (p : Q1TaylorLoopState w W)
    (x : Reg (2*(w+1))) (hz : booleanDAGValue p.graph x p.zero=false) (s : Fin 2) :
    (fun k : Fin (W+1) => tlSourceImage w W hW p x ⟨s.val*(W+1)+k.val,by have := s.isLt; have := k.isLt; nlinarith⟩)=
      booleanSignedWordPadTo w W hW false (tlInputWord w x s) := by
  let A : Fin (w+1) → Fin (2*(w+1)+p.nodes) := fun k => ⟨s.val*(w+1)+k.val,by have := s.isLt; have := k.isLt; nlinarith⟩
  have ha : (fun k => booleanDAGValue p.graph x (A k))=tlInputWord w x s := by
    funext k
    exact tl_input p.graph x ⟨s.val*(w+1)+k.val,by have := s.isLt; have := k.isLt; nlinarith⟩
  have hh := (tl_pad_map w W hW p.zero A (booleanDAGValue p.graph x) hz).trans
    (congrArg (booleanSignedWordPadTo w W hW false) ha)
  funext k
  have hidx : s.val*(W+1)+k.val<2*(W+1) := by have := s.isLt; have := k.isLt; nlinarith
  dsimp only [tlSourceImage,q1TaylorLoopSource]
  simp only [dif_pos hidx,tl_slot_div,tl_slot_mod]
  exact congrFun hh k
private theorem tl_source_state (w W : ℕ) (hW : w≤W) (p : Q1TaylorLoopState w W)
    (x : Reg (2*(w+1))) (s : Fin 5) :
    (fun k : Fin (W+1) => tlSourceImage w W hW p x
      ⟨(s.val+2)*(W+1)+k.val,by have := s.isLt; have := k.isLt; nlinarith⟩)=tlStateWord w W p x s := by
  funext k
  have hidx : ¬(s.val+2)*(W+1)+k.val<2*(W+1) := by nlinarith
  have he : ((s.val+2)*(W+1)+k.val)-2*(W+1)=s.val*(W+1)+k.val := by
    rw [Nat.add_mul s.val 2 (W+1)]
    omega
  simp only [tlSourceImage,q1TaylorLoopSource,dif_neg hidx,he,tlStateWord]
private theorem tl_source_decode (w W : ℕ) (hW : w≤W) (p : Q1TaylorLoopState w W)
    (x : Reg (2*(w+1))) (hz : booleanDAGValue p.graph x p.zero=false) (s : Fin 7) :
    q1TaylorStepInputValue W (tlSourceImage w W hW p x) s=
      (![tlDecode w (tlInputWord w x 0),tlDecode w (tlInputWord w x 1),
        tlStateValue w W p x 0,tlStateValue w W p x 1,tlStateValue w W p x 2,
        tlStateValue w W p x 3,tlStateValue w W p x 4] : Fin 7 → ℤ) s := by
  fin_cases s
  · change tlDecode W (fun k => tlSourceImage w W hW p x
      ⟨0*(W+1)+k.val,by have := k.isLt; omega⟩)=_
    rw [tl_source_raw w W hW p x hz ⟨0,by decide⟩,tl_pad_value]
    rfl
  · change tlDecode W (fun k => tlSourceImage w W hW p x
      ⟨1*(W+1)+k.val,by have := k.isLt; omega⟩)=_
    rw [tl_source_raw w W hW p x hz ⟨1,by decide⟩,tl_pad_value]
    rfl
  · change tlDecode W (fun k => tlSourceImage w W hW p x
      ⟨2*(W+1)+k.val,by have := k.isLt; omega⟩)=_
    rw [tl_source_state w W hW p x ⟨0,by decide⟩]
    rfl
  · change tlDecode W (fun k => tlSourceImage w W hW p x
      ⟨3*(W+1)+k.val,by have := k.isLt; omega⟩)=_
    rw [tl_source_state w W hW p x ⟨1,by decide⟩]
    rfl
  · change tlDecode W (fun k => tlSourceImage w W hW p x
      ⟨4*(W+1)+k.val,by have := k.isLt; omega⟩)=_
    rw [tl_source_state w W hW p x ⟨2,by decide⟩]
    rfl
  · change tlDecode W (fun k => tlSourceImage w W hW p x
      ⟨5*(W+1)+k.val,by have := k.isLt; omega⟩)=_
    rw [tl_source_state w W hW p x ⟨3,by decide⟩]
    rfl
  · change tlDecode W (fun k => tlSourceImage w W hW p x
      ⟨6*(W+1)+k.val,by have := k.isLt; omega⟩)=_
    rw [tl_source_state w W hW p x ⟨4,by decide⟩]
    rfl

private theorem tl_decode_bits (w : ℕ) (a : Reg (w+1)) : (tlDecode w a).natAbs.size≤w := by
  have he : (tlDecode w a).natAbs=booleanWordLSBValue w (fun k => a k.castSucc) := by
    cases hs : a (Fin.last w) <;> simp [tlDecode,booleanWordSignedValue,hs]
  rw [he]
  exact Nat.size_le.mpr (bitVecEquiv w (fun k => a (Fin.rev k).castSucc)).isLt
private theorem tl_work_fit (w D n : ℕ) (x : Reg (2*(w+1))) (i : ℕ) (hi : i≤n) :
    GaussianExpStateBits (gaussianExpIntegerRun (q1TaylorLoopInput w x) D i) (q1TaylorLoopWidth w D n) := by
  have hx0 := tl_decode_bits w (tlInputWord w x 0)
  have hx1 := tl_decode_bits w (tlInputWord w x 1)
  have h0 : (q1TaylorLoopInput w x).1.natAbs.size≤w := hx0
  have h1 : (q1TaylorLoopInput w x).2.natAbs.size≤w := hx1
  have hfit : gaussianExpLoopBits (q1TaylorLoopInput w x) D n≤q1TaylorLoopWidth w D n := by
    have hm := Nat.mul_le_mul_left (n+1)
      (show (q1TaylorLoopInput w x).1.natAbs.size+(q1TaylorLoopInput w x).2.natAbs.size+D.size+(n+1).size+2≤
        2*w+D.size+(n+1).size+2 by omega)
    dsimp only [gaussianExpLoopBits,q1TaylorLoopWidth]
    omega
  have hb := (gaussian_exp_integer_work_bits (q1TaylorLoopInput w x) D n).1 i hi
  exact ⟨⟨hb.1.1.trans hfit,hb.1.2.trans hfit⟩,⟨hb.2.1.1.trans hfit,hb.2.1.2.trans hfit⟩,hb.2.2.trans hfit⟩

private def tlStepWord (W D i : ℕ) (z : Reg (7*(W+1))) (s : Fin 5) : Reg (q1TaylorStepWidth W D i+1) :=
  fun k => q1TaylorStepResult W D i z ⟨s.val*(q1TaylorStepWidth W D i+1)+k.val,by have := s.isLt; have := k.isLt; nlinarith⟩
private theorem tl_low_map {α : Type*} (U W : ℕ) (hW : W≤U) (a : Fin (U+1) → α) (f : α → Bool) :
    (fun k => f (booleanSignedWordLow U W hW a k))=booleanSignedWordLow U W hW (fun k => f (a k)) := by
  funext k
  refine Fin.lastCases ?_ (fun l => ?_) k
  · simp only [booleanSignedWordLow,Fin.snoc_last]
  · simp only [booleanSignedWordLow,Fin.snoc_castSucc]
private theorem tl_round_word (w D n i : ℕ) (p : Q1TaylorLoopState w (q1TaylorLoopWidth w D n))
    (x : Reg (2*(w+1))) (hW : w≤q1TaylorLoopWidth w D n) (s : Fin 5) :
    tlStateWord w (q1TaylorLoopWidth w D n) (q1TaylorLoopRound w D n i p) x s=
      booleanSignedWordLow (q1TaylorStepWidth (q1TaylorLoopWidth w D n) D i) (q1TaylorLoopWidth w D n)
        (by dsimp [q1TaylorStepWidth,q1TaylorStepOperandWidth]; omega)
        (tlStepWord (q1TaylorLoopWidth w D n) D i (tlSourceImage w (q1TaylorLoopWidth w D n) hW p x) s) := by
  let W := q1TaylorLoopWidth w D n
  let U := q1TaylorStepWidth W D i
  let source := q1TaylorLoopSource w W hW p
  let u := booleanDAGAppendWord p.graph source (q1TaylorStepProgram W D i)
  let A : Fin (U+1) → Fin (2*(w+1)+u.nodes) := fun k => u.output ⟨s.val*(U+1)+k.val,by have := s.isLt; have := k.isLt; nlinarith⟩
  have he : (fun k => booleanDAGValue u.graph x (A k))=tlStepWord W D i (tlSourceImage w W hW p x) s := by
    funext k
    exact tl_append_value _ _ _ _ _
  have hm := (tl_low_map U W (by dsimp [U,q1TaylorStepWidth,q1TaylorStepOperandWidth]; omega) A
    (booleanDAGValue u.graph x)).trans
    (congrArg (booleanSignedWordLow U W (by dsimp [U,q1TaylorStepWidth,q1TaylorStepOperandWidth]; omega)) he)
  funext k
  dsimp only [tlStateWord,q1TaylorLoopRound]
  simp only [tl_slot_div,tl_slot_mod]
  exact congrFun hm k
private theorem tl_round_value (w D n i : ℕ) (p : Q1TaylorLoopState w (q1TaylorLoopWidth w D n))
    (x : Reg (2*(w+1))) (hW : w≤q1TaylorLoopWidth w D n) (s : Fin 5)
    (hfit : (q1TaylorStepValue (q1TaylorLoopWidth w D n) D i
      (tlSourceImage w (q1TaylorLoopWidth w D n) hW p x) s).natAbs.size≤q1TaylorLoopWidth w D n) :
    tlStateValue w (q1TaylorLoopWidth w D n) (q1TaylorLoopRound w D n i p) x s=
      q1TaylorStepValue (q1TaylorLoopWidth w D n) D i (tlSourceImage w (q1TaylorLoopWidth w D n) hW p x) s := by
  unfold tlStateValue
  rw [tl_round_word w D n i p x hW s]
  exact boolean_signed_word_low_value _ _ _ _ hfit
private theorem tl_expected_bits (z : GaussianDyadicScalar) (D i W : ℕ)
    (h : GaussianExpStateBits (gaussianExpIntegerRun z D i) W) (s : Fin 5) :
    (q1TaylorLoopExpected z D i s).natAbs.size≤W := by
  fin_cases s
  · exact h.1.1
  · exact h.1.2
  · exact h.2.1.1
  · exact h.2.1.2
  · change ((gaussianExpIntegerRun z D i).denominator : ℤ).natAbs.size ≤ W
    simpa only [Int.natAbs_natCast] using h.2.2
private theorem tl_expected_step (z : GaussianDyadicScalar) (D i : ℕ) (s : Fin 5) :
    q1TaylorStepExpected D i (![z.1,z.2,(gaussianExpIntegerRun z D i).power.1,(gaussianExpIntegerRun z D i).power.2,
      (gaussianExpIntegerRun z D i).numerator.1,(gaussianExpIntegerRun z D i).numerator.2,
      ((gaussianExpIntegerRun z D i).denominator:ℤ)] : Fin 7 → ℤ) s=q1TaylorLoopExpected z D (i+1) s := by
  fin_cases s <;> simp [q1TaylorStepExpected,q1TaylorLoopExpected,q1TaylorStepScale,gaussianExpIntegerRun,
    gaussianIntegerMul,gaussianIntegerScale,gaussianScalarAdd]

private theorem tl_start_bit (w W : ℕ) (x : Reg (2*(w+1))) (s : Fin 5) (k : Fin (W+1)) :
    tlStateWord w W (q1TaylorLoopStart w W) x s k=if (s=0 ∨ s=4) ∧ k.val=0 then true else false := by
  have hg : (s.val*(W+1)+k.val=0 ∨ s.val*(W+1)+k.val=4*(W+1)) ↔ (s=0 ∨ s=4) ∧ k.val=0 := by
    have hk := k.isLt
    fin_cases s
    · change (0*(W+1)+k.val=0 ∨ 0*(W+1)+k.val=4*(W+1)) ↔ ((⟨0,by decide⟩ : Fin 5)=0 ∨ (⟨0,by decide⟩ : Fin 5)=4) ∧ k.val=0
      have hs : (⟨0,by decide⟩ : Fin 5)=0 ∨ (⟨0,by decide⟩ : Fin 5)=4 := by decide
      simp only [hs,true_and]
      omega
    · change (1*(W+1)+k.val=0 ∨ 1*(W+1)+k.val=4*(W+1)) ↔ ((⟨1,by decide⟩ : Fin 5)=0 ∨ (⟨1,by decide⟩ : Fin 5)=4) ∧ k.val=0
      have hs : ¬((⟨1,by decide⟩ : Fin 5)=0 ∨ (⟨1,by decide⟩ : Fin 5)=4) := by decide
      simp only [hs,false_and]
      constructor
      · rintro (h0 | h4) <;> omega
      · intro h
        exact False.elim h
    · change (2*(W+1)+k.val=0 ∨ 2*(W+1)+k.val=4*(W+1)) ↔ ((⟨2,by decide⟩ : Fin 5)=0 ∨ (⟨2,by decide⟩ : Fin 5)=4) ∧ k.val=0
      have hs : ¬((⟨2,by decide⟩ : Fin 5)=0 ∨ (⟨2,by decide⟩ : Fin 5)=4) := by decide
      simp only [hs,false_and]
      constructor
      · rintro (h0 | h4) <;> omega
      · intro h
        exact False.elim h
    · change (3*(W+1)+k.val=0 ∨ 3*(W+1)+k.val=4*(W+1)) ↔ ((⟨3,by decide⟩ : Fin 5)=0 ∨ (⟨3,by decide⟩ : Fin 5)=4) ∧ k.val=0
      have hs : ¬((⟨3,by decide⟩ : Fin 5)=0 ∨ (⟨3,by decide⟩ : Fin 5)=4) := by decide
      simp only [hs,false_and]
      constructor
      · rintro (h0 | h4) <;> omega
      · intro h
        exact False.elim h
    · change (4*(W+1)+k.val=0 ∨ 4*(W+1)+k.val=4*(W+1)) ↔ ((⟨4,by decide⟩ : Fin 5)=0 ∨ (⟨4,by decide⟩ : Fin 5)=4) ∧ k.val=0
      have hs : (⟨4,by decide⟩ : Fin 5)=0 ∨ (⟨4,by decide⟩ : Fin 5)=4 := by decide
      simp only [hs,true_and]
      omega
  dsimp only [tlStateWord,q1TaylorLoopStart]
  by_cases hh : (s=0 ∨ s=4) ∧ k.val=0
  · rw [if_pos (hg.mpr hh),if_pos hh]
    exact tl_start_one w W x
  · rw [if_neg (fun h => hh (hg.mp h)),if_neg hh]
    exact tl_start_zero w W x
private theorem tl_bit0_value (W : ℕ) (hW : 0<W) (b : Prop) :
    booleanWordLSBValue W (fun k => if b ∧ k.val=0 then true else false)=if b then 1 else 0 := by
  cases W with
  | zero => omega
  | succ W =>
    by_cases hb : b
    · simp [boolean_word_lsb_value,hb]
    · simp [boolean_word_lsb_value,hb]
private theorem tl_start_value (w W : ℕ) (hW : 0<W) (x : Reg (2*(w+1))) (s : Fin 5) :
    tlStateValue w W (q1TaylorLoopStart w W) x s=if s=0 ∨ s=4 then 1 else 0 := by
  have he : tlStateWord w W (q1TaylorLoopStart w W) x s=
      Fin.snoc (fun k : Fin W => if (s=0 ∨ s=4) ∧ k.val=0 then true else false) false := by
    funext k
    rw [tl_start_bit w W x s k]
    refine Fin.lastCases ?_ (fun l => ?_) k
    · simp only [Fin.val_last,Fin.snoc_last]
      have hn : ¬((s=0 ∨ s=4) ∧ W=0) := by omega
      rw [if_neg hn]
    · simp only [Fin.val_castSucc,Fin.snoc_castSucc]
  unfold tlStateValue
  rw [he]
  have hm := tl_bit0_value W hW (s=0 ∨ s=4)
  have hc : (booleanWordLSBValue W (fun k => if (s=0 ∨ s=4) ∧ k.val=0 then true else false):ℤ)=
      (if s=0 ∨ s=4 then 1 else 0:ℤ) := by
    by_cases hs : s=0 ∨ s=4 <;> simp [hs] at hm ⊢ <;> exact_mod_cast hm
  simpa only [tlDecode,Fin.snoc_castSucc,Fin.snoc_last,booleanWordSignedValue,Bool.false_eq_true,ite_false] using hc
private theorem tl_width_le (w D n : ℕ) : w≤q1TaylorLoopWidth w D n := by
  have h : 2*w+D.size+(n+1).size+2 ≤ (n+1)*(2*w+D.size+(n+1).size+2) := Nat.le_mul_of_pos_left _ (by omega)
  dsimp only [q1TaylorLoopWidth]
  omega
private theorem tl_prefix_value (w D n : ℕ) (x : Reg (2*(w+1))) (i : ℕ) (hi : i≤n) (s : Fin 5) :
    tlStateValue w (q1TaylorLoopWidth w D n) (q1TaylorLoopPrefix w D n i) x s=
      q1TaylorLoopExpected (q1TaylorLoopInput w x) D i s := by
  induction i generalizing s with
  | zero =>
    change tlStateValue w (q1TaylorLoopWidth w D n) (q1TaylorLoopStart w (q1TaylorLoopWidth w D n)) x s=_
    rw [tl_start_value w _ (by dsimp [q1TaylorLoopWidth]; omega)]
    fin_cases s <;> simp [q1TaylorLoopExpected,gaussianExpIntegerRun]
  | succ i ih =>
    let W := q1TaylorLoopWidth w D n
    let p := q1TaylorLoopPrefix w D n i
    let z := q1TaylorLoopInput w x
    let hW := tl_width_le w D n
    let image := tlSourceImage w W hW p x
    have hp : ∀ t : Fin 5, tlStateValue w W p x t=q1TaylorLoopExpected z D i t := by
      intro t
      exact ih (by omega) t
    have hz : booleanDAGValue p.graph x p.zero=false := (tl_prefix_constants w D n x i).1
    have himage : q1TaylorStepInputValue W image=
        (![z.1,z.2,(gaussianExpIntegerRun z D i).power.1,(gaussianExpIntegerRun z D i).power.2,
          (gaussianExpIntegerRun z D i).numerator.1,(gaussianExpIntegerRun z D i).numerator.2,
          ((gaussianExpIntegerRun z D i).denominator:ℤ)] : Fin 7 → ℤ) := by
      funext t
      rw [tl_source_decode w W hW p x hz t]
      simp only [hp]
      rfl
    have hstep (t : Fin 5) : q1TaylorStepValue W D i image t=q1TaylorLoopExpected z D (i+1) t := by
      rw [q1_taylor_step_value,himage,tl_expected_step]
    have hf : (q1TaylorStepValue W D i image s).natAbs.size≤W := by
      rw [hstep]
      exact tl_expected_bits z D (i+1) W (tl_work_fit w D n x (i+1) hi) s
    change tlStateValue w W (q1TaylorLoopRound w D n i p) x s=_
    exact (tl_round_value w D n i p x hW s hf).trans (hstep s)

theorem q1_taylor_loop_value (w D n : ℕ) (x : Reg (2*(w+1))) (s : Fin 5) :
    q1TaylorLoopValue w D n x s=q1TaylorLoopExpected (q1TaylorLoopInput w x) D n s := by
  unfold q1TaylorLoopValue q1TaylorLoopResult q1TaylorLoopProgram
  exact tl_prefix_value w D n x n (le_refl n) s

end QuantumAlgorithmResearch.RitzQuantumAccess
