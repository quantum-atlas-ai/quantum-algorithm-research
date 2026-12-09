import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReferenceRootSource
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurBracketStepExpression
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

/-! uncompiled candidate. One actual cosine/alias prefix feeds two
appended signed-expression programs. Their actual magnitude selectors, padded
by a real false node, form one unsigned Num/Den output pair. No correct Num,
Den, cosine word, unsigned width, or root value is a supplied premise.
This stops before appending the root DAG or a comparison-mean circuit. -/

namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurReferenceRootArguments

open Matrix
open ShiftedSchurBracketStep (word decode)
set_option autoImplicit false
attribute [local irreducible] q1NodalGreenEntryPrefix booleanSignedExprProgram
  q1CosWordProgram q1AngleCosineNumerator q1ShiftedSchurProducedWeight
  q1ShiftedSchurDeltaPrefix q1ShiftedSchurWeightPrefix

def numeratorExpr (q : ℕ) : Q1NodalGreenExpr :=
  let R : Q1NodalGreenExpr := .pow2 (2*q)
  let Y := q1ShiftedSchurFullYExpr q
  let three : Q1NodalGreenExpr := .add (.pow2 0) (.pow2 1)
  .mul (.mul three R) (.mul (.add R (.neg Y)) (.add (.shift R 2) (.neg Y)))

def denominatorExpr (q : ℕ) : Q1NodalGreenExpr :=
  .shift (.add (.shift (q1ShiftedSchurWeightExpr q 0) 1)
    (q1ShiftedSchurWeightExpr q 1)) 1

def numeratorWidth (q : ℕ) := booleanSignedExprWidth (q+1) (numeratorExpr q)
def denominatorWidth (q : ℕ) := booleanSignedExprWidth (q+1) (denominatorExpr q)
def width (q : ℕ) := max (numeratorWidth q) (denominatorWidth q)

theorem width_exact (q : ℕ) : width q = 16*q+58 := by
  simp [width,numeratorWidth,denominatorWidth,numeratorExpr,denominatorExpr,
    q1ShiftedSchurWeightExpr,q1ShiftedSchurDeltaExpr,q1ShiftedSchurFullXExpr,
    q1ShiftedSchurFullYExpr,booleanSignedExprWidth]
  omega

def first (N n q : ℕ) : BooleanDAGWord (q1NodalGreenInputWidth n) (numeratorWidth q+1) :=
  booleanDAGAppendWord (q1NodalGreenEntryPrefix N n q).graph
    (q1NodalGreenEntryExprSource N n q) (booleanSignedExprProgram (q+1) (numeratorExpr q))

def secondSource (N n q : ℕ) : Fin (6*(q+2)) →
    Fin (q1NodalGreenInputWidth n+(first N n q).nodes) :=
  fun j => Fin.castLE (by
    unfold first
    change q1NodalGreenInputWidth n+(q1NodalGreenEntryPrefix N n q).nodes ≤
      q1NodalGreenInputWidth n+((q1NodalGreenEntryPrefix N n q).nodes+
        (booleanSignedExprProgram (q+1) (numeratorExpr q)).nodes)
    omega) (q1NodalGreenEntryExprSource N n q j)

def second (N n q : ℕ) : BooleanDAGWord (q1NodalGreenInputWidth n) (denominatorWidth q+1) :=
  booleanDAGAppendWord (first N n q).graph (secondSource N n q)
    (booleanSignedExprProgram (q+1) (denominatorExpr q))

def graph (N n q : ℕ) : BooleanDAG (q1NodalGreenInputWidth n) ((second N n q).nodes+1) :=
  (second N n q).graph.snoc (.constant false)

def zero (N n q : ℕ) : Fin (q1NodalGreenInputWidth n+((second N n q).nodes+1)) :=
  ⟨q1NodalGreenInputWidth n+(second N n q).nodes,by omega⟩

def firstSelectors (N n q : ℕ) : Fin (numeratorWidth q+1) →
    Fin (q1NodalGreenInputWidth n+((second N n q).nodes+1)) :=
  fun j => Fin.castSucc (Fin.castLE (by
    change q1NodalGreenInputWidth n+(first N n q).nodes ≤
      q1NodalGreenInputWidth n+((first N n q).nodes+
        (booleanSignedExprProgram (q+1) (denominatorExpr q)).nodes)
    omega) ((first N n q).output j))

def secondSelectors (N n q : ℕ) : Fin (denominatorWidth q+1) →
    Fin (q1NodalGreenInputWidth n+((second N n q).nodes+1)) :=
  fun j => Fin.castSucc ((second N n q).output j)

def paddedFirst (N n q : ℕ) : Fin (width q+1) →
    Fin (q1NodalGreenInputWidth n+((second N n q).nodes+1)) :=
  booleanSignedWordPadTo (numeratorWidth q) (width q) (Nat.le_max_left _ _)
    (zero N n q) (firstSelectors N n q)

def paddedSecond (N n q : ℕ) : Fin (width q+1) →
    Fin (q1NodalGreenInputWidth n+((second N n q).nodes+1)) :=
  booleanSignedWordPadTo (denominatorWidth q) (width q) (Nat.le_max_right _ _)
    (zero N n q) (secondSelectors N n q)

/-- One actual output pair: Num magnitude then Den magnitude, LSB first.
Signs are not copied into this root-input bank. Their omission is justified
by actual nonnegative-source readback below, allowing negative zero. -/
def program (N n q : ℕ) : BooleanDAGWord (q1NodalGreenInputWidth n) (2*width q) :=
  ⟨(second N n q).nodes+1,graph N n q,
    (fun j => if hj : j.val < width q then
      paddedFirst N n q (Fin.castSucc ⟨j.val,hj⟩)
    else paddedSecond N n q (Fin.castSucc ⟨j.val-width q,by have := j.isLt; omega⟩)),
    zero N n q⟩

def numeratorBits (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) : Reg (width q) :=
  fun j => word (program N n q) x ⟨j.val,by have := j.isLt; omega⟩

def denominatorBits (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) : Reg (width q) :=
  fun j => word (program N n q) x ⟨width q+j.val,by have := j.isLt; omega⟩

private def sourceInput (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) : Reg (6*(q+2)) :=
  fun j => booleanDAGValue (q1NodalGreenEntryPrefix N n q).graph x
    (q1NodalGreenEntryExprSource N n q j)

private theorem zero_value (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    booleanDAGValue (graph N n q) x (zero N n q) = false := by
  change booleanDAGValue ((second N n q).graph.snoc (.constant false)) x
    (Fin.last (q1NodalGreenInputWidth n+(second N n q).nodes)) = false
  simp [booleanDAGValue,booleanNodeValue]

private theorem first_word (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    (fun j => booleanDAGValue (graph N n q) x (firstSelectors N n q j)) =
      booleanSignedExprResult (q+1) (numeratorExpr q) (sourceInput N n q x) := by
  funext j
  dsimp only [graph,firstSelectors]
  simp only [booleanDAGValue,Fin.lastCases_castSucc]
  calc
    _ = booleanDAGValue (first N n q).graph x ((first N n q).output j) := by
      unfold second
      exact boolean_dag_splice_prefix (first N n q).graph (secondSource N n q)
        (booleanSignedExprProgram (q+1) (denominatorExpr q)).graph x
        ((first N n q).output j)
    _ = _ := by
      unfold first
      exact boolean_dag_splice_value (q1NodalGreenEntryPrefix N n q).graph
        (q1NodalGreenEntryExprSource N n q)
        (booleanSignedExprProgram (q+1) (numeratorExpr q)).graph x
        ((booleanSignedExprProgram (q+1) (numeratorExpr q)).output j)

private theorem second_source_value (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    (fun j => booleanDAGValue (first N n q).graph x (secondSource N n q j)) =
      sourceInput N n q x := by
  funext j
  unfold secondSource first
  exact boolean_dag_splice_prefix _ _ _ _ _

private theorem second_word (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    (fun j => booleanDAGValue (graph N n q) x (secondSelectors N n q j)) =
      booleanSignedExprResult (q+1) (denominatorExpr q) (sourceInput N n q x) := by
  funext j
  dsimp only [graph,secondSelectors]
  simp only [booleanDAGValue,Fin.lastCases_castSucc]
  unfold second
  have h := boolean_dag_splice_value (first N n q).graph (secondSource N n q)
    (booleanSignedExprProgram (q+1) (denominatorExpr q)).graph x
    ((booleanSignedExprProgram (q+1) (denominatorExpr q)).output j)
  rw [second_source_value] at h
  exact h

private theorem signed_first_value (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    decode (width q) (fun j => booleanDAGValue (graph N n q) x (paddedFirst N n q j)) =
      booleanSignedExprEval (booleanSignedExprInputValue (q+1) (sourceInput N n q x))
        (numeratorExpr q) := by
  have hp := ShiftedSchurBracketStep.eval_padTo (graph N n q) x
    (Nat.le_max_left (numeratorWidth q) (denominatorWidth q))
    (zero N n q) (zero_value N n q x) (firstSelectors N n q)
  rw [first_word] at hp
  change (fun j => booleanDAGValue (graph N n q) x (paddedFirst N n q j)) = _ at hp
  rw [hp]
  unfold width
  rw [ShiftedSchurBracketStep.padTo_value]
  exact boolean_signed_expr_value _ _ _

private theorem signed_second_value (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    decode (width q) (fun j => booleanDAGValue (graph N n q) x (paddedSecond N n q j)) =
      booleanSignedExprEval (booleanSignedExprInputValue (q+1) (sourceInput N n q x))
        (denominatorExpr q) := by
  have hp := ShiftedSchurBracketStep.eval_padTo (graph N n q) x
    (Nat.le_max_right (numeratorWidth q) (denominatorWidth q))
    (zero N n q) (zero_value N n q x) (secondSelectors N n q)
  rw [second_word] at hp
  change (fun j => booleanDAGValue (graph N n q) x (paddedSecond N n q j)) = _ at hp
  rw [hp]
  unfold width
  rw [ShiftedSchurBracketStep.padTo_value]
  exact boolean_signed_expr_value _ _ _

private theorem numerator_expr_value (q : ℕ) (v : Fin 6 → ℤ) :
    booleanSignedExprEval v (numeratorExpr q) =
      3*(2 : ℤ)^(2*q)*((2 : ℤ)^(2*q)-(2 : ℤ)^q*(1-2*v 3)*v 1)*
        (4*(2 : ℤ)^(2*q)-(2 : ℤ)^q*(1-2*v 3)*v 1) := by
  simp only [numeratorExpr,q1ShiftedSchurFullYExpr,booleanSignedExprEval]
  norm_num
  ring

/-- Both signed values are decoded from the SAME two-expression graph at the
literal original labels. In particular Den is the actual produced weights. -/
theorem signed_literal_values (n Q : ℕ) (k l : Fin (2^n)) (e : Fin 2) :
    let q := ShiftedSchurReferenceRootSource.precision n Q
    let x := q1NodalGreenInput (2^n) k l (0,e)
    decode (width q) (fun j => booleanDAGValue (graph (2^n) (2^n).size q) x
      (paddedFirst (2^n) (2^n).size q j)) =
        ShiftedSchurReferenceRootSource.integerNumerator n Q l e ∧
    decode (width q) (fun j => booleanDAGValue (graph (2^n) (2^n).size q) x
      (paddedSecond (2^n) (2^n).size q j)) =
        ShiftedSchurReferenceRootSource.integerDenominator n Q k l e := by
  let q := ShiftedSchurReferenceRootSource.precision n Q
  let x := q1NodalGreenInput (2^n) k l (0,e)
  let v := booleanSignedExprInputValue (q+1) (sourceInput (2^n) (2^n).size q x)
  have hv := q1_nodal_green_literal_source_values (2^n) k l e q
  have hv0 : v 0 = q1AngleCosineNumerator (2^n) k q q q := hv.1
  have hv1 : v 1 = q1AngleCosineNumerator (2^n) l q q q := hv.2.1
  have hv3 : v 3 = if e = 1 then 1 else 0 := hv.2.2
  have hw (slot : Fin 2) : booleanSignedExprEval v (q1ShiftedSchurWeightExpr q slot) =
      q1ShiftedSchurProducedWeight (2^n) (2^n).size q slot x := by
    have he := q1_shifted_schur_weight_expr_value q slot v
    have hp := (q1_shifted_schur_produced_literal_values (2^n) k l e q slot).1
    dsimp only at he hp
    rw [hv0,hv1,hv3] at he
    exact he.trans hp.symm
  constructor
  · rw [signed_first_value]
    change booleanSignedExprEval v (numeratorExpr q) = _
    rw [numerator_expr_value,hv1,hv3]
    rfl
  · rw [signed_second_value]
    change booleanSignedExprEval v (denominatorExpr q) = _
    change 2*(2*booleanSignedExprEval v (q1ShiftedSchurWeightExpr q 0)+
      booleanSignedExprEval v (q1ShiftedSchurWeightExpr q 1)) = _
    rw [hw 0,hw 1]
    rfl

private theorem magnitude_of_nonneg_decode (w : ℕ) (a : Reg (w+1)) (z : ℤ)
    (hz : 0 ≤ z) (hv : decode w a = z) :
    booleanWordLSBValue w (fun j => a j.castSucc) = z.toNat := by
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg hz]
  have hh := congrArg abs hv
  cases hs : a (Fin.last w) <;>
    simpa [decode,booleanWordSignedValue,hs,abs_of_nonneg hz] using hh

private theorem numerator_bits (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    numeratorBits N n q x =
      fun j => booleanDAGValue (graph N n q) x (paddedFirst N n q j.castSucc) := by
  funext j
  dsimp only [numeratorBits,word,program]
  rw [dif_pos j.isLt]

private theorem denominator_bits (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    denominatorBits N n q x =
      fun j => booleanDAGValue (graph N n q) x (paddedSecond N n q j.castSucc) := by
  funext j
  dsimp only [denominatorBits,word,program]
  rw [dif_neg (by omega)]
  simp only [Nat.add_sub_cancel_left]

section ActualReadback

attribute [local irreducible] ShiftedSchurReferenceRootSource.integerNumerator
  ShiftedSchurReferenceRootSource.integerDenominator
  graph paddedFirst paddedSecond width program numeratorWidth denominatorWidth
  first second firstSelectors secondSelectors numeratorBits denominatorBits

/-- Actual unsigned LSB root arguments and no-wrap width bounds. Nonnegativity
is derived from original labels/precision, and negative zero is harmless. -/
theorem actual_values (n Q : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l ≠ 0) :
    let q := ShiftedSchurReferenceRootSource.precision n Q
    let x := q1NodalGreenInput (2^n) k l (0,e)
    let A := ShiftedSchurReferenceRootSource.unsignedNumerator n Q l e
    let D := ShiftedSchurReferenceRootSource.unsignedDenominator n Q k l e
    booleanWordLSBValue (width q) (numeratorBits (2^n) (2^n).size q x) = A ∧
      booleanWordLSBValue (width q) (denominatorBits (2^n) (2^n).size q x) = D ∧
      A < 2^(width q) ∧ D < 2^(width q) ∧ 0 < D ∧ A < D := by
  let q := ShiftedSchurReferenceRootSource.precision n Q
  let x := q1NodalGreenInput (2^n) k l (0,e)
  have hs :
      decode (width q) (fun j => booleanDAGValue (graph (2^n) (2^n).size q) x
        (paddedFirst (2^n) (2^n).size q j)) =
          ShiftedSchurReferenceRootSource.integerNumerator n Q l e ∧
      decode (width q) (fun j => booleanDAGValue (graph (2^n) (2^n).size q) x
        (paddedSecond (2^n) (2^n).size q j)) =
          ShiftedSchurReferenceRootSource.integerDenominator n Q k l e :=
    signed_literal_values n Q k l e
  have hg : 0 ≤ ShiftedSchurReferenceRootSource.integerNumerator n Q l e ∧
      ShiftedSchurReferenceRootSource.integerNumerator n Q l e <
        ShiftedSchurReferenceRootSource.integerDenominator n Q k l e ∧
      0 < ShiftedSchurReferenceRootSource.integerDenominator n Q k l e :=
    ShiftedSchurReferenceRootSource.actual_integer_guards n Q k l e hne
  have hu :
      (ShiftedSchurReferenceRootSource.unsignedNumerator n Q l e : ℤ) =
        ShiftedSchurReferenceRootSource.integerNumerator n Q l e ∧
      (ShiftedSchurReferenceRootSource.unsignedDenominator n Q k l e : ℤ) =
        ShiftedSchurReferenceRootSource.integerDenominator n Q k l e ∧
      0 < ShiftedSchurReferenceRootSource.unsignedDenominator n Q k l e ∧
      ShiftedSchurReferenceRootSource.unsignedNumerator n Q l e <
        ShiftedSchurReferenceRootSource.unsignedDenominator n Q k l e :=
    ShiftedSchurReferenceRootSource.actual_unsigned_guards n Q k l e hne
  have ha : booleanWordLSBValue (width q) (numeratorBits (2^n) (2^n).size q x) =
      ShiftedSchurReferenceRootSource.unsignedNumerator n Q l e := by
    rw [numerator_bits]
    have hmag : booleanWordLSBValue (width q)
        (fun j => booleanDAGValue (graph (2^n) (2^n).size q) x
          (paddedFirst (2^n) (2^n).size q j.castSucc)) =
        (ShiftedSchurReferenceRootSource.integerNumerator n Q l e).toNat :=
      magnitude_of_nonneg_decode (width q)
        (fun j => booleanDAGValue (graph (2^n) (2^n).size q) x
          (paddedFirst (2^n) (2^n).size q j))
        (ShiftedSchurReferenceRootSource.integerNumerator n Q l e) hg.1 hs.1
    simpa only [ShiftedSchurReferenceRootSource.unsignedNumerator] using hmag
  have hd : booleanWordLSBValue (width q) (denominatorBits (2^n) (2^n).size q x) =
      ShiftedSchurReferenceRootSource.unsignedDenominator n Q k l e := by
    rw [denominator_bits]
    have hmag : booleanWordLSBValue (width q)
        (fun j => booleanDAGValue (graph (2^n) (2^n).size q) x
          (paddedSecond (2^n) (2^n).size q j.castSucc)) =
        (ShiftedSchurReferenceRootSource.integerDenominator n Q k l e).toNat :=
      magnitude_of_nonneg_decode (width q)
        (fun j => booleanDAGValue (graph (2^n) (2^n).size q) x
          (paddedSecond (2^n) (2^n).size q j))
        (ShiftedSchurReferenceRootSource.integerDenominator n Q k l e) hg.2.2.le hs.2
    simpa only [ShiftedSchurReferenceRootSource.unsignedDenominator] using hmag
  have hafit : booleanWordLSBValue (width q) (numeratorBits (2^n) (2^n).size q x) <
      2^(width q) := (bitVecEquiv _ _).isLt
  have hdfit : booleanWordLSBValue (width q) (denominatorBits (2^n) (2^n).size q x) <
      2^(width q) := (bitVecEquiv _ _).isLt
  rw [ha] at hafit
  rw [hd] at hdfit
  exact ⟨ha,hd,hafit,hdfit,hu.2.2.1,hu.2.2.2⟩

end ActualReadback

theorem nodes (N n q : ℕ) :
    (program N n q).nodes = (q1NodalGreenEntryPrefix N n q).nodes+
      (booleanSignedExprProgram (q+1) (numeratorExpr q)).nodes+
      (booleanSignedExprProgram (q+1) (denominatorExpr q)).nodes+1 := rfl

theorem node_budget (N n q : ℕ) :
    (program N n q).nodes ≤ (q1NodalGreenEntryPrefix N n q).nodes+
      booleanSignedExprBudget (q+1) (numeratorExpr q)+
      booleanSignedExprBudget (q+1) (denominatorExpr q)+1 := by
  rw [nodes]
  have ha := (boolean_signed_expr_resources (q+1) (numeratorExpr q)).1
  have hd := (boolean_signed_expr_resources (q+1) (denominatorExpr q)).1
  omega

private theorem prefix_budget (N n q : ℕ) :
    (q1NodalGreenEntryPrefix N n q).nodes ≤ 2*q1CosWordNodeBound N n q+6*n+9 := by
  have h := (q1_cos_word_resources N n q).2.2.1
  have he : (q1NodalGreenCosPrefix N n q).nodes =
      (q1CosWordProgram N n q).nodes+(q1CosWordProgram N n q).nodes := by
    unfold q1NodalGreenCosPrefix
    dsimp only [booleanDAGAppendWord]
    unfold q1NodalGreenPrefix0
    dsimp only [booleanDAGAppendWord]
    omega
  unfold q1NodalGreenEntryPrefix q1NodalGreenZeroPrefix
  change (q1NodalGreenCosPrefix N n q).nodes+(3*(2*n+2)+1)+2 ≤ _
  rw [he]
  omega

def nodeBound (N n q : ℕ) := 2*q1CosWordNodeBound N n q+6*n+10+
  booleanSignedExprBudget (q+1) (numeratorExpr q)+
  booleanSignedExprBudget (q+1) (denominatorExpr q)

theorem nodes_le_bound (N n q : ℕ) : (program N n q).nodes ≤ nodeBound N n q := by
  have ha := node_budget N n q
  have hb := prefix_budget N n q
  unfold nodeBound
  omega

/-- The same unsigned-output word pays the shared prefix once, both full
expression graphs, one false node, output copies, and compute uncomputation. -/
theorem resources (N n q : ℕ) :
    let p := program N n q
    let gs := booleanDAGSteps p.graph p.output
    reflectionLegal gs ∧ gs.length ≤ 30*p.nodes+2*width q ∧
      QueryCount (reflectionCompile gs) = 0 ∧ GateCount (reflectionCompile gs) = gs.length :=
  boolean_dag_resources _ _

theorem bounded_resources (N n q : ℕ) :
    let p := program N n q
    let gs := booleanDAGSteps p.graph p.output
    p.nodes ≤ nodeBound N n q ∧
      gs.length ≤ 30*nodeBound N n q+2*(16*q+58) ∧
      q1NodalGreenInputWidth n+p.nodes+2*width q ≤
        q1NodalGreenInputWidth n+nodeBound N n q+2*(16*q+58) := by
  have hn := nodes_le_bound N n q
  have hr := (resources N n q).2.1
  have hw := width_exact q
  exact ⟨hn,hr.trans (by omega),by omega⟩

theorem basis (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) (y : Reg (2*width q)) :
    let p := program N n q
    Run (1 : Matrix (Reg (q1NodalGreenInputWidth n+p.nodes+2*width q)) _ ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (q1NodalGreenInputWidth n) p.nodes (2*width q) x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (q1NodalGreenInputWidth n) p.nodes (2*width q) x
        (booleanDAGOutput p.graph p.output x y)) :=
  boolean_dag_basis _ _ _ _

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurReferenceRootArguments
