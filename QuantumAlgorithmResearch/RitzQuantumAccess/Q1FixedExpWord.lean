import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FixedExpWordData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TaylorLoop
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGSignedExpression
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

/-! Fixed-five restoration algebra and actual B8 exponential real words. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] q1FixedExpWordProgram q1TaylorLoopProgram booleanSignedExprProgram

theorem q1_fixed_square_expr_value (r : GaussianIntegerFraction) (h : ℕ) (s : Fin 3) :
    booleanSignedExprEval (![r.numerator.1,r.numerator.2,(r.denominator:ℤ)] : Fin 3 → ℤ) (q1FixedSquareExpr h s)=
      (![ (gaussianIntegerSquareRun r h).value.numerator.1,(gaussianIntegerSquareRun r h).value.numerator.2,
        ((gaussianIntegerSquareRun r h).value.denominator:ℤ)] : Fin 3 → ℤ) s := by
  induction h generalizing s with
  | zero => fin_cases s <;> rfl
  | succ h ih =>
    fin_cases s <;> simp [q1FixedSquareExpr,booleanSignedExprEval,gaussianIntegerSquareRun,
      gaussianIntegerMul,ih,sub_eq_add_neg]

private theorem fx_square_width (W h : ℕ) (s : Fin 3) :
    booleanSignedExprWidth W (q1FixedSquareExpr h s)≤2^h*(W+1)-1 := by
  induction h generalizing s with
  | zero => simp [q1FixedSquareExpr,booleanSignedExprWidth]
  | succ h ih =>
    let R := booleanSignedExprWidth W (q1FixedSquareExpr h 0)
    let I := booleanSignedExprWidth W (q1FixedSquareExpr h 1)
    let D := booleanSignedExprWidth W (q1FixedSquareExpr h 2)
    let A := 2^h*(W+1)
    have hr := ih 0
    have hi := ih 1
    have hd := ih 2
    change R≤A-1 at hr
    change I≤A-1 at hi
    change D≤A-1 at hd
    have ha : 0<A := by dsimp [A]; positivity
    have he : 2^(h+1)*(W+1)=2*A := by rw [pow_succ]; dsimp [A]; ring
    rw [he]
    fin_cases s
    · change max (2*max R R) (2*max I I)+1≤2*A-1
      simp only [max_self]
      omega
    · change max (2*max R I) (2*max I R)+1≤2*A-1
      omega
    · change 2*max D D≤2*A-1
      simp only [max_self]
      omega
private theorem fx_width (w a b : ℕ) : q1FixedExpWordWidth w a b≤q1FixedExpWidthBound w a b := by
  let W := q1FixedExpLoopWidth w a b
  have hr := fx_square_width W 5 0
  have hd := fx_square_width W 5 2
  norm_num only [show (2:ℕ)^5=32 by decide] at hr hd
  unfold q1FixedExpWordWidth q1FixedExpRealExpr q1FixedExpWidthBound
  change max (booleanSignedExprWidth W (q1FixedSquareExpr 5 0)+b) (booleanSignedExprWidth W (q1FixedSquareExpr 5 2))+2≤32*W+b+33
  omega
private theorem fx_size (b : ℕ) : booleanSignedExprSize (q1FixedExpRealExpr b)=2283 := by
  change booleanSignedExprSize (q1FixedSquareExpr 5 0)+1+booleanSignedExprSize (q1FixedSquareExpr 5 2)+1=2283
  decide
attribute [local irreducible] q1FixedSquareExpr gaussianExpIntegerRun gaussianIntegerSquareRun

private theorem fx_append_value {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin o) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x ((booleanDAGAppendWord g r h).output j) =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) (h.output j) :=
  boolean_dag_splice_value _ _ _ _ _
private theorem fx_append_old {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin (M+K)) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x
      (Fin.castLE (by dsimp [booleanDAGAppendWord]; omega) j) = booleanDAGValue g x j :=
  boolean_dag_splice_prefix _ _ _ _ _


private theorem fx_snoc_old {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) (j : Fin (M+n)) :
    booleanDAGValue (g.snoc node) x (Fin.castLE (by omega) j) = booleanDAGValue g x j := by
  change booleanDAGValue (g.snoc node) x j.castSucc = _
  simp only [booleanDAGValue,Fin.lastCases_castSucc]


private theorem fx_input {M n : ℕ} (g : BooleanDAG M n) (x : Reg M) (j : Fin M) :
    booleanDAGValue g x (Fin.castLE (by omega) j) = x j := by
  induction g with
  | nil => rfl
  | @snoc n g node ih =>
    change booleanDAGValue (g.snoc node) x (Fin.castSucc (Fin.castLE (Nat.le_add_right M n) j)) = x j
    simpa only [booleanDAGValue,Fin.lastCases_castSucc] using ih

private theorem fx_snoc_last {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) :
    booleanDAGValue (g.snoc node) x (Fin.last (M+n)) = booleanNodeValue node (booleanDAGValue g x) := by
  simp only [booleanDAGValue]
  exact Fin.lastCases_last (n := M+n) (motive := fun _ => Bool)
    (last := booleanNodeValue node (booleanDAGValue g x)) (cast := booleanDAGValue g x)


private def fxDecode (w : ℕ) (a : Reg (w+1)) : ℤ :=
  booleanWordSignedValue w (fun k => a k.castSucc) (a (Fin.last w))
private def fxSourceImage (w a b : ℕ) (x : Reg (2*(w+1))) : Reg (3*(q1FixedExpLoopWidth w a b+1)) :=
  fun k => booleanDAGValue (q1TaylorLoopProgram w (q1FixedExpScale a) (q1FixedExpTerms b)).graph x (q1FixedExpSource w a b k)
private theorem fx_word (w a b : ℕ) (x : Reg (2*(w+1))) :
    q1FixedExpWordResult w a b x=booleanSignedExprResult (q1FixedExpLoopWidth w a b) (q1FixedExpRealExpr b) (fxSourceImage w a b x) := by
  funext k
  unfold q1FixedExpWordResult q1FixedExpWordProgram
  exact fx_append_value _ _ _ _ _
private theorem fx_expr_value (w a b : ℕ) (x : Reg (2*(w+1))) :
    q1FixedExpWordValue w a b x=booleanSignedExprEval
      (booleanSignedExprInputValue (q1FixedExpLoopWidth w a b) (fxSourceImage w a b x)) (q1FixedExpRealExpr b) := by
  unfold q1FixedExpWordValue
  rw [fx_word]
  exact boolean_signed_expr_value _ _ _
private theorem fx_source_decode (w a b : ℕ) (x : Reg (2*(w+1))) (s : Fin 3) :
    booleanSignedExprInputValue (q1FixedExpLoopWidth w a b) (fxSourceImage w a b x) s=
      q1TaylorLoopValue w (q1FixedExpScale a) (q1FixedExpTerms b) x ⟨s.val+2,by have := s.isLt; omega⟩ := by
  let W := q1FixedExpLoopWidth w a b
  have he : (fun k : Fin (W+1) => fxSourceImage w a b x ⟨s.val*(W+1)+k.val,by have := s.isLt; have := k.isLt; nlinarith⟩)=
      (fun k : Fin (W+1) => q1TaylorLoopResult w (q1FixedExpScale a) (q1FixedExpTerms b) x
        ⟨(s.val+2)*(W+1)+k.val,by change (s.val+2)*(W+1)+k.val<5*(W+1); have := s.isLt; have := k.isLt; nlinarith⟩) := by
    funext k
    dsimp only [fxSourceImage,q1FixedExpSource,q1TaylorLoopResult]
    let P := q1TaylorLoopProgram w (q1FixedExpScale a) (q1FixedExpTerms b)
    apply congrArg (fun t => booleanDAGValue P.graph x (P.output t))
    apply Fin.ext
    dsimp only
    ring
  change fxDecode W (fun k => fxSourceImage w a b x ⟨s.val*(W+1)+k.val,by have := s.isLt; have := k.isLt; nlinarith⟩)=_
  rw [he]
  rfl

theorem q1_fixed_exp_word_zero (w a b : ℕ) (x : Reg (2*(w+1))) :
    let P := q1FixedExpWordProgram w a b
    booleanDAGValue P.graph x P.zero=false := by
  unfold q1FixedExpWordProgram
  exact (fx_append_old _ _ _ x _).trans (q1_taylor_loop_zero _ _ _ x)

theorem q1_fixed_exp_word_resources (w a b : ℕ) :
    let W := q1FixedExpLoopWidth w a b
    let U := q1FixedExpWordWidth w a b
    let V := q1FixedExpWidthBound w a b
    let C := q1FixedExpNodeBound w a b
    let P := q1FixedExpWordProgram w a b
    let gs := booleanDAGSteps P.graph P.output
    W=(b+75)*(2*w+a+8+(b+75).size)+1 ∧ U≤V ∧ P.nodes≤C ∧
      reflectionLegal gs ∧ gs.length≤30*C+V+1 ∧ QueryCount (reflectionCompile gs)=0 ∧
      GateCount (reflectionCompile gs)=gs.length ∧ 2*(w+1)+P.nodes+(U+1)≤2*(w+1)+C+V+1 := by
  let W := q1FixedExpLoopWidth w a b
  let U := q1FixedExpWordWidth w a b
  let V := q1FixedExpWidthBound w a b
  have hW : W=(b+75)*(2*w+a+8+(b+75).size)+1 := by
    dsimp only [W,q1FixedExpLoopWidth,q1TaylorLoopWidth,q1FixedExpScale,q1FixedExpTerms,gaussianExpTerms]
    norm_num only [show gaussianExpScale 8=5 by decide,Nat.size_pow]
    congr 2
    ring
  have hu := fx_width w a b
  have hc : (booleanSignedExprProgram W (q1FixedExpRealExpr b)).nodes≤146112*(V+1)^2 := by
    have he := boolean_signed_expr_resources W (q1FixedExpRealExpr b)
    have hb : (booleanSignedExprProgram W (q1FixedExpRealExpr b)).nodes≤146112*(U+1)^2 := by
      have hs := he.1.trans he.2.1
      rw [fx_size] at hs
      norm_num only [show 64*2283=146112 by decide] at hs
      exact hs
    exact hb.trans (Nat.mul_le_mul_left 146112 (Nat.pow_le_pow_left (Nat.add_le_add_right hu 1) 2))
  have hl := (q1_taylor_loop_resources w (q1FixedExpScale a) (q1FixedExpTerms b)).1
  have hn : (q1FixedExpWordProgram w a b).nodes≤q1FixedExpNodeBound w a b := by
    unfold q1FixedExpWordProgram q1FixedExpNodeBound
    change (q1TaylorLoopProgram w (q1FixedExpScale a) (q1FixedExpTerms b)).nodes+
      (booleanSignedExprProgram W (q1FixedExpRealExpr b)).nodes≤
      q1TaylorLoopNodeBound w (q1FixedExpScale a) (q1FixedExpTerms b)+146112*(V+1)^2
    omega
  have h := boolean_dag_resources (q1FixedExpWordProgram w a b).graph (q1FixedExpWordProgram w a b).output
  exact ⟨hW,hu,hn,h.1,by have := h.2.1; omega,h.2.2.1,h.2.2.2,by omega⟩

theorem q1_fixed_exp_word_basis (w a b : ℕ) (x : Reg (2*(w+1))) (y : Reg (q1FixedExpWordWidth w a b+1)) :
    let M := 2*(w+1)
    let O := q1FixedExpWordWidth w a b+1
    let P := q1FixedExpWordProgram w a b
    Run (1 : Matrix (Reg (M+P.nodes+O)) (Reg (M+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x (fun k => y k ^^ q1FixedExpWordResult w a b x k)) := boolean_dag_basis _ _ _ _

theorem q1_fixed_exp_word_coherent (w a b : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (2*(w+1)) × Reg (q1FixedExpWordWidth w a b+1))) :
    let M := 2*(w+1)
    let O := q1FixedExpWordWidth w a b+1
    let P := q1FixedExpWordProgram w a b
    Run (1 : Matrix (Reg (M+P.nodes+O)) (Reg (M+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (booleanDAGEmbed M P.nodes O ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O xy.1 (fun k => xy.2 k ^^ q1FixedExpWordResult w a b xy.1 k)) := boolean_dag_coherent _ _ _

private theorem fx_fraction (w a b : ℕ) (x : Reg (2*(w+1))) :
    gaussianIntegerExpFraction a (q1TaylorLoopInput w x) 8 (b+2)=
      (gaussianIntegerSquareRun ⟨(gaussianExpIntegerRun (q1TaylorLoopInput w x) (q1FixedExpScale a) (q1FixedExpTerms b)).numerator,
        (gaussianExpIntegerRun (q1TaylorLoopInput w x) (q1FixedExpScale a) (q1FixedExpTerms b)).denominator⟩ 5).value := by
  simp only [gaussianIntegerExpFraction,show gaussianExpScale 8=5 by decide]
  rfl

theorem q1_fixed_exp_word_value (w a b : ℕ) (x : Reg (2*(w+1))) :
    q1FixedExpWordValue w a b x=(gaussianIntegerDyadicExp a (q1TaylorLoopInput w x) 8 b).1 := by
  let W := q1FixedExpLoopWidth w a b
  let z := q1TaylorLoopInput w x
  let r := gaussianExpIntegerRun z (q1FixedExpScale a) (q1FixedExpTerms b)
  let f : GaussianIntegerFraction := ⟨r.numerator,r.denominator⟩
  have hsource : booleanSignedExprInputValue W (fxSourceImage w a b x)=
      (![f.numerator.1,f.numerator.2,(f.denominator:ℤ)] : Fin 3 → ℤ) := by
    funext t
    rw [fx_source_decode,q1_taylor_loop_value]
    fin_cases t <;> rfl
  have hp : 0<(gaussianIntegerSquareRun f 5).value.denominator := by
    have h := (gaussian_integer_exp_fraction_correct a z 8 (b+2)).1
    rw [fx_fraction w a b x] at h
    exact h
  have hpI : (0:ℤ)<((gaussianIntegerSquareRun f 5).value.denominator:ℤ) := by exact_mod_cast hp
  rw [fx_expr_value,hsource]
  unfold q1FixedExpRealExpr
  simp only [booleanSignedExprEval]
  rw [q1_fixed_square_expr_value f 5 0,q1_fixed_square_expr_value f 5 2]
  unfold gaussianIntegerDyadicExp
  rw [fx_fraction w a b x]
  change booleanSignedRatio ((2:ℤ)^b*(gaussianIntegerSquareRun f 5).value.numerator.1)
      ((gaussianIntegerSquareRun f 5).value.denominator:ℤ)=_
  unfold booleanSignedRatio
  rw [if_neg (not_lt_of_ge hpI.le),Int.natAbs_natCast]

end QuantumAlgorithmResearch.RitzQuantumAccess
