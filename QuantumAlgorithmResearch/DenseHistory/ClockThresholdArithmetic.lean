import QuantumAlgorithmResearch.DenseHistory.ClockThresholdData
import QuantumAlgorithmResearch.DenseHistory.ClockHorner
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! The emitted finish graph evaluates the actual signed threshold quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped BigOperators

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock

private def decode (W : ℕ) (a : Reg (W+1)) : ℤ :=
  booleanWordSignedValue W (fun j => a j.castSucc) (a (Fin.last W))

private theorem dag_input {n k : ℕ} (g : BooleanDAG n k) (x : Reg n) (j : Fin n) :
    booleanDAGValue g x (Fin.castLE (by omega) j) = x j := by
  induction g with
  | nil => rfl
  | @snoc k g node ih =>
    change booleanDAGValue (g.snoc node) x (Fin.castSucc (Fin.castLE (Nat.le_add_right n k) j)) = x j
    simpa only [booleanDAGValue,Fin.lastCases_castSucc] using ih

private theorem append_value {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin o) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x ((booleanDAGAppendWord g r h).output j) =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) (h.output j) :=
  boolean_dag_splice_value _ _ _ _ _

private theorem append_old {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin (M+K)) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x
      (Fin.castLE (by dsimp [booleanDAGAppendWord]; omega) j) = booleanDAGValue g x j :=
  boolean_dag_splice_prefix _ _ _ _ _

private def indexSourceImage (n : ℕ) (cs : List ℤ) (x : Reg n) : Reg (1*(n+1)) :=
  fun j => booleanDAGValue (clockHornerProgram n cs).graph x (clockIndexSource n cs j)

private theorem index_source_value (n : ℕ) (cs : List ℤ) (x : Reg n) (j : Fin (1*(n+1))) :
    indexSourceImage n cs x j = if hj : j.val < n then x ⟨j.val,hj⟩ else false := by
  dsimp only [indexSourceImage,clockIndexSource]
  split_ifs with hj
  · exact dag_input _ x ⟨j.val,hj⟩
  · exact clock_horner_zero n cs x

private theorem index_source_decode (n : ℕ) (cs : List ℤ) (x : Reg n) :
    booleanSignedExprInputValue n (indexSourceImage n cs x) 0 = (booleanWordLSBValue n x:ℤ) := by
  have hw : (fun k : Fin (n+1) => indexSourceImage n cs x ⟨k.val,by have := k.isLt; omega⟩) =
      Fin.snoc x false := by
    funext k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [index_source_value,Fin.val_last,lt_self_iff_false,dite_false,Fin.snoc_last]
    · simp only [index_source_value,Fin.val_castSucc,dif_pos j.isLt,Fin.snoc_castSucc]
  change decode n (fun k => indexSourceImage n cs x ⟨0*(n+1)+k.val,by have := k.isLt; omega⟩) = _
  simp only [zero_mul,zero_add]
  rw [hw]
  simp only [decode,Fin.snoc_castSucc,Fin.snoc_last,booleanWordSignedValue,Bool.false_eq_true,ite_false]

private theorem index_program_value (n : ℕ) (cs : List ℤ) (x : Reg n) :
    decode (clockIndexWidth n) (fun j => booleanDAGValue (clockIndexProgram n cs).graph x
      ((clockIndexProgram n cs).output j)) = clockMidpointNumerator (2^n) (booleanWordLSBValue n x) := by
  have hw : (fun j => booleanDAGValue (clockIndexProgram n cs).graph x ((clockIndexProgram n cs).output j)) =
      booleanSignedExprResult n (clockIndexExpr n) (indexSourceImage n cs x) := by
    funext j
    exact append_value _ _ _ _ _
  rw [hw]
  change booleanSignedExprValue n (clockIndexExpr n) (indexSourceImage n cs x) = _
  rw [boolean_signed_expr_value]
  simp only [clockIndexExpr,booleanSignedExprEval,index_source_decode,clockMidpointNumerator,
    Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  ring

private theorem state_old (n : ℕ) (cs : List ℤ) (E : ℕ) (x : Reg n)
    (j : Fin (n+(clockHornerProgram n cs).nodes)) :
    booleanDAGValue (clockThresholdState n cs E).graph x
      (Fin.castLE (by dsimp only [clockThresholdState,clockIndexProgram,booleanDAGAppendWord]; omega) j) =
        booleanDAGValue (clockHornerProgram n cs).graph x j := by
  have hlen : n+(clockHornerProgram n cs).nodes ≤ n+(clockIndexProgram n cs).nodes := by
    change n+(clockHornerProgram n cs).nodes ≤
      n+((clockHornerProgram n cs).nodes+(booleanSignedExprProgram n (clockIndexExpr n)).nodes)
    omega
  change booleanDAGValue ((clockIndexProgram n cs).graph.snoc (.constant true)) x
    (Fin.castSucc (Fin.castLE hlen j)) = _
  simp only [booleanDAGValue,Fin.lastCases_castSucc]
  exact append_old _ _ _ _ _

private theorem state_index (n : ℕ) (cs : List ℤ) (E : ℕ) (x : Reg n)
    (j : Fin (n+(clockIndexProgram n cs).nodes)) :
    booleanDAGValue (clockThresholdState n cs E).graph x (Fin.castSucc j) =
      booleanDAGValue (clockIndexProgram n cs).graph x j := by
  simp only [clockThresholdState,booleanDAGValue,Fin.lastCases_castSucc]

private theorem state_constants (n : ℕ) (cs : List ℤ) (E : ℕ) (x : Reg n) :
    booleanDAGValue (clockThresholdState n cs E).graph x (clockThresholdState n cs E).zero = false ∧
      booleanDAGValue (clockThresholdState n cs E).graph x (clockThresholdState n cs E).one = true := by
  refine ⟨(state_old n cs E x _).trans (clock_horner_zero n cs x),?_⟩
  change booleanDAGValue ((clockIndexProgram n cs).graph.snoc (.constant true)) x
    (Fin.last (n+(clockIndexProgram n cs).nodes)) = true
  simp only [booleanDAGValue,booleanNodeValue]
  exact Fin.lastCases_last (n := n+(clockIndexProgram n cs).nodes) (motive := fun _ => Bool)
    (last := true) (cast := booleanDAGValue (clockIndexProgram n cs).graph x)

private theorem pad_map {α : Type*} (U W : ℕ) (hW : U ≤ W) (z : α)
    (a : Fin (U+1) → α) (f : α → Bool) (hz : f z = false) :
    (fun j => f (booleanSignedWordPadTo U W hW z a j)) =
      booleanSignedWordPadTo U W hW false (fun j => f (a j)) := by
  funext j
  dsimp only [booleanSignedWordPadTo,booleanSignedWordPad]
  split_ifs <;> first | rfl | exact hz

private theorem pad_value (U W : ℕ) (hW : U ≤ W) (a : Reg (U+1)) :
    decode W (booleanSignedWordPadTo U W hW false a) = decode U a := by
  rcases Nat.exists_eq_add_of_le hW with ⟨e,rfl⟩
  have he : booleanSignedWordPadTo U (U+e) (by omega) false a = booleanSignedWordPad U e false a := by
    funext j
    dsimp only [booleanSignedWordPadTo,booleanSignedWordPad]
    split_ifs <;> first | rfl | omega
  rw [he]
  exact boolean_signed_word_pad_value U e a

private theorem state_numerator (n : ℕ) (cs : List ℤ) (E : ℕ) (x : Reg n) :
    decode (clockThresholdWidth n cs E) (fun j => booleanDAGValue (clockThresholdState n cs E).graph x
      ((clockThresholdState n cs E).numerator j)) =
        integerHorner cs ((clockMidpointNumerator (2^n) (booleanWordLSBValue n x))^2) := by
  have hz := (state_constants n cs E x).1
  have hm := pad_map (clockHornerWidth n cs) (clockThresholdWidth n cs E)
    (by unfold clockThresholdWidth; omega) (clockThresholdState n cs E).zero
    (fun j => Fin.castLE (by dsimp only [clockThresholdState,clockIndexProgram,booleanDAGAppendWord]; omega)
      ((clockHornerProgram n cs).output j)) (booleanDAGValue (clockThresholdState n cs E).graph x) hz
  have hv : (fun j => booleanDAGValue (clockThresholdState n cs E).graph x
      (Fin.castLE (by dsimp only [clockThresholdState,clockIndexProgram,booleanDAGAppendWord]; omega)
        ((clockHornerProgram n cs).output j))) = clockHornerResult n cs x := by
    funext j
    exact state_old n cs E x _
  rw [hv] at hm
  change (fun j => booleanDAGValue (clockThresholdState n cs E).graph x
    ((clockThresholdState n cs E).numerator j)) = _ at hm
  rw [hm,pad_value]
  exact clock_horner_value n cs x

private theorem state_midpoint (n : ℕ) (cs : List ℤ) (E : ℕ) (x : Reg n) :
    decode (clockThresholdWidth n cs E) (fun j => booleanDAGValue (clockThresholdState n cs E).graph x
      ((clockThresholdState n cs E).midpoint j)) = clockMidpointNumerator (2^n) (booleanWordLSBValue n x) := by
  have hz := (state_constants n cs E x).1
  have hW : clockIndexWidth n ≤ clockThresholdWidth n cs E := by
    have := clockIndexWidth_le_square n
    unfold clockThresholdWidth clockHornerWidth
    omega
  have hm := pad_map (clockIndexWidth n) (clockThresholdWidth n cs E) hW (clockThresholdState n cs E).zero
    (fun j => Fin.castSucc ((clockIndexProgram n cs).output j))
    (booleanDAGValue (clockThresholdState n cs E).graph x) hz
  have hv : (fun j => booleanDAGValue (clockThresholdState n cs E).graph x
      (Fin.castSucc ((clockIndexProgram n cs).output j))) =
        (fun j => booleanDAGValue (clockIndexProgram n cs).graph x ((clockIndexProgram n cs).output j)) := by
    funext j
    exact state_index n cs E x _
  rw [hv] at hm
  change (fun j => booleanDAGValue (clockThresholdState n cs E).graph x
    ((clockThresholdState n cs E).midpoint j)) = _ at hm
  rw [hm,pad_value,index_program_value]

private theorem literal_value {n W : ℕ} (p : ClockThresholdState n W) (E : ℕ) (x : Reg n)
    (hz : booleanDAGValue p.graph x p.zero = false) (ho : booleanDAGValue p.graph x p.one = true)
    (hE : E.size ≤ W) :
    decode W (fun j => booleanDAGValue p.graph x (clockThresholdLiteral p E j)) = (E:ℤ) := by
  have hw : (fun j => booleanDAGValue p.graph x (clockThresholdLiteral p E j)) =
      Fin.snoc (booleanWordEncode W E) false := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa only [clockThresholdLiteral,Fin.snoc_last] using hz
    · simp only [clockThresholdLiteral,Fin.snoc_castSucc]
      cases booleanWordEncode W E k <;> simp [hz,ho]
  rw [hw]
  simp only [decode,Fin.snoc_castSucc,Fin.snoc_last,booleanWordSignedValue,Bool.false_eq_true,ite_false,
    boolean_word_encode_exact W E hE]

private def sourceImage (n : ℕ) (cs : List ℤ) (E : ℕ) (x : Reg n) : Reg (3*(clockThresholdWidth n cs E+1)) :=
  let p := clockThresholdState n cs E
  fun j => booleanDAGValue p.graph x (clockThresholdSource p E j)

private theorem slot_div (W s : ℕ) (k : Fin (W+1)) : (s*(W+1)+k.val)/(W+1) = s := by
  rw [Nat.mul_comm s,Nat.mul_add_div (by omega),Nat.div_eq_of_lt k.isLt,add_zero]
private theorem slot_mod (W s : ℕ) (k : Fin (W+1)) : (s*(W+1)+k.val)%(W+1) = k.val := by
  rw [Nat.mul_comm s,Nat.mul_add_mod,Nat.mod_eq_of_lt k.isLt]

private theorem source_decode (n : ℕ) (cs : List ℤ) (E : ℕ) (x : Reg n) (s : Fin 3) :
    booleanSignedExprInputValue (clockThresholdWidth n cs E) (sourceImage n cs E x) s =
      (![integerHorner cs ((clockMidpointNumerator (2^n) (booleanWordLSBValue n x))^2),
        (E:ℤ),clockMidpointNumerator (2^n) (booleanWordLSBValue n x)] : Fin 3 → ℤ) s := by
  let p := clockThresholdState n cs E
  let W := clockThresholdWidth n cs E
  have hw : (fun k : Fin (W+1) => sourceImage n cs E x
      ⟨s.val*(W+1)+k.val,by have := s.isLt; have := k.isLt; nlinarith⟩) =
      if s.val=0 then (fun j => booleanDAGValue p.graph x (p.numerator j)) else
      if s.val=1 then (fun j => booleanDAGValue p.graph x (clockThresholdLiteral p E j)) else
        (fun j => booleanDAGValue p.graph x (p.midpoint j)) := by
    funext k
    dsimp only [W] at k ⊢
    simp only [sourceImage,clockThresholdSource,slot_div,slot_mod]
    split_ifs <;> rfl
  change decode W (fun k => sourceImage n cs E x ⟨s.val*(W+1)+k.val,by have := s.isLt; have := k.isLt; nlinarith⟩) = _
  rw [hw]
  fin_cases s
  · exact state_numerator n cs E x
  · exact literal_value p E x (state_constants n cs E x).1 (state_constants n cs E x).2
      (by unfold clockThresholdWidth; omega)
  · exact state_midpoint n cs E x

/-- Both static and primitive thresholds are computed from the original clock bits. -/
theorem clock_threshold_arithmetic_value (n : ℕ) (cs : List ℤ) (E bits : ℕ)
    (primitive : Bool) (x : Reg n) :
    clockThresholdArithmeticValue n cs E bits primitive x =
      ((2:ℤ)^bits*((clockThresholdModelDenominator n E primitive:ℤ)+
        clockThresholdModelNumerator n cs primitive (booleanWordLSBValue n x)))/
          (2*(clockThresholdModelDenominator n E primitive:ℤ)) := by
  have hw : clockThresholdArithmeticWord n cs E bits primitive x =
      booleanSignedExprResult (clockThresholdWidth n cs E) (clockThresholdExpr n bits primitive)
        (sourceImage n cs E x) := by
    funext j
    exact append_value _ _ _ _ _
  unfold clockThresholdArithmeticValue
  rw [hw]
  change booleanSignedExprValue (clockThresholdWidth n cs E) (clockThresholdExpr n bits primitive) _ = _
  rw [boolean_signed_expr_value]
  simp only [clockThresholdExpr,booleanSignedExprEval]
  cases primitive <;>
    simp [clockThresholdNumeratorExpr,clockThresholdDenominatorExpr,booleanSignedExprEval,
      source_decode,clockThresholdModelDenominator,clockThresholdModelNumerator,booleanSignedRatio]
  <;> congr 1

theorem clock_threshold_arithmetic_zero (n : ℕ) (cs : List ℤ) (E bits : ℕ)
    (primitive : Bool) (x : Reg n) :
    booleanDAGValue (clockThresholdArithmetic n cs E bits primitive).graph x
      (clockThresholdArithmetic n cs E bits primitive).zero = false :=
  (append_old _ _ _ _ _).trans (state_constants n cs E x).1

end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock
