import QuantumAlgorithmResearch.RitzQuantumAccess.Q1AngleWordData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerAngle
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncoding
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGSignedExpression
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

/-! Actual signed arithmetic on the original frequency word, including static finite pi bits. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] q1AngleWordProgram q1AngleWordMul
  booleanWordSignedMulProgram booleanWordSignedDivProgram gaussianIntegerPi

private def awDecode (w : ℕ) (a : Reg (w+1)) : ℤ :=
  booleanWordSignedValue w (fun j => a j.castSucc) (a (Fin.last w))

private def awWord {M O : ℕ} (p : BooleanDAGWord M O) (x : Reg M) : Reg O :=
  fun j => booleanDAGValue p.graph x (p.output j)

private theorem aw_append_value {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin o) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x ((booleanDAGAppendWord g r h).output j) =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) (h.output j) :=
  boolean_dag_splice_value _ _ _ _ _

private theorem aw_append_old {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin (M+K)) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x
      (Fin.castLE (by dsimp [booleanDAGAppendWord]; omega) j) = booleanDAGValue g x j :=
  boolean_dag_splice_prefix _ _ _ _ _

private theorem aw_snoc_old {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) (j : Fin (M+n)) :
    booleanDAGValue (g.snoc node) x (Fin.castLE (by omega) j) = booleanDAGValue g x j := by
  change booleanDAGValue (g.snoc node) x j.castSucc = _
  simp only [booleanDAGValue,Fin.lastCases_castSucc]

private theorem aw_snoc_last {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) :
    booleanDAGValue (g.snoc node) x (Fin.last (M+n)) = booleanNodeValue node (booleanDAGValue g x) := by
  simp only [booleanDAGValue]
  exact Fin.lastCases_last (n := M+n) (motive := fun _ => Bool)
    (last := booleanNodeValue node (booleanDAGValue g x)) (cast := booleanDAGValue g x)

private theorem aw_pair_map {α : Type*} (w : ℕ) (a b : Fin (w+1) → α) (f : α → Bool) :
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

private theorem aw_input {M n : ℕ} (g : BooleanDAG M n) (x : Reg M) (j : Fin M) :
    booleanDAGValue g x (Fin.castLE (by omega) j) = x j := by
  induction g with
  | nil => rfl
  | @snoc n g node ih =>
    change booleanDAGValue (g.snoc node) x (Fin.castSucc (Fin.castLE (Nat.le_add_right M n) j)) = x j
    simpa only [booleanDAGValue,Fin.lastCases_castSucc] using ih

private theorem aw_pair_fun {α : Type*} (w : ℕ) (a b : Fin (w+1) → α) (f : α → Bool) :
    (fun j => f (booleanSignedPairSelect w a b j)) =
      booleanSignedPairSelect w (fun j => f (a j)) (fun j => f (b j)) := by
  funext j
  dsimp only [booleanSignedPairSelect]
  split_ifs <;> rfl

private theorem aw_pad_map {α : Type*} (w v : ℕ) (hw : w ≤ v) (z : α)
    (a : Fin (w+1) → α) (f : α → Bool) (hz : f z=false) :
    (fun j => f (booleanSignedWordPadTo w v hw z a j)) =
      booleanSignedWordPadTo w v hw false (fun j => f (a j)) := by
  funext j
  dsimp only [booleanSignedWordPadTo,booleanSignedWordPad]
  split_ifs <;> first | rfl | exact hz

private theorem aw_pad_value (w v : ℕ) (hw : w ≤ v) (a : Reg (w+1)) :
    awDecode v (booleanSignedWordPadTo w v hw false a) = awDecode w a := by
  rcases Nat.exists_eq_add_of_le hw with ⟨e,rfl⟩
  have he : booleanSignedWordPadTo w (w+e) (by omega) false a = booleanSignedWordPad w e false a := by
    funext j
    dsimp only [booleanSignedWordPadTo,booleanSignedWordPad]
    split_ifs <;> first | rfl | omega
  rw [he]
  exact boolean_signed_word_pad_value w e a

private theorem aw_snoc_map {α : Type*} (n : ℕ) (a : Fin n → α) (z : α) (f : α → Bool) :
    (fun j => f ((Fin.snoc a z : Fin (n+1) → α) j))=(Fin.snoc (fun j => f (a j)) (f z) : Reg (n+1)) := by
  funext j
  refine Fin.lastCases ?_ (fun _ => ?_) j
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]

private theorem aw_shift_map {α : Type*} (w q : ℕ) (z : α) (a : Fin (w+1) → α)
    (f : α → Bool) (hz : f z=false) :
    (fun j => f (booleanSignedWordShift w q z a j))=booleanSignedWordShift w q false (fun j => f (a j)) := by
  funext j
  dsimp only [booleanSignedWordShift]
  split_ifs <;> first | rfl | exact hz

private theorem aw_base_zero (n : ℕ) (x : Reg n) :
    booleanDAGValue (q1AngleWordBase n) x (q1AngleWordZero n)=false := by
  change booleanDAGValue (((.nil : BooleanDAG n 0).snoc (.constant false)).snoc (.constant true)) x
    (Fin.castLE (by omega) (Fin.last n)) = false
  rw [aw_snoc_old]
  change Fin.lastCases false x (Fin.last n)=false
  exact Fin.lastCases_last (motive := fun _ => Bool) (last := false) (cast := x)
private theorem aw_base_one (n : ℕ) (x : Reg n) :
    booleanDAGValue (q1AngleWordBase n) x (q1AngleWordOne n)=true := by
  change booleanDAGValue (((.nil : BooleanDAG n 0).snoc (.constant false)).snoc (.constant true)) x (Fin.last (n+1)) = true
  rw [aw_snoc_last]
  rfl
private theorem aw_literal (n w : ℕ) (z : ℤ) (x : Reg n) :
    (fun j => booleanDAGValue (q1AngleWordBase n) x (q1AngleWordLiteral n w z j)) =
      (Fin.snoc (booleanWordEncode w z.natAbs) (decide (z<0)) : Reg (w+1)) := by
  funext j
  unfold q1AngleWordLiteral
  cases hb : (Fin.snoc (booleanWordEncode w z.natAbs) (decide (z<0)) : Reg (w+1)) j <;>
    simp only [Bool.false_eq_true,if_false,if_true,aw_base_zero,aw_base_one]
private theorem aw_frequency (N n p : ℕ) (x : Reg n) :
    (fun j => booleanDAGValue (q1AngleWordBase n) x (q1AngleWordFrequency N n p j)) =
      booleanSignedWordPadTo n (q1AngleWordMagnitudeWidth N n p)
        (by
      change n ≤ max (max (gaussianIntegerPi p).numerator.natAbs.size ((gaussianIntegerPi p).denominator*N).size) n+1
      omega) false (Fin.snoc x false) := by
  unfold q1AngleWordFrequency
  rw [aw_pad_map _ _ _ _ _ _ (aw_base_zero n x),aw_snoc_map]
  have hi : (fun j : Fin n => booleanDAGValue (q1AngleWordBase n) x
      (⟨j.val,by have := j.isLt; omega⟩ : Fin (n+2))) = x := by
    funext j
    exact aw_input (q1AngleWordBase n) x j
  rw [hi,aw_base_zero]
private def awPiWord (N n p : ℕ) : Reg (q1AngleWordMagnitudeWidth N n p+1) :=
  Fin.snoc (booleanWordEncode (q1AngleWordMagnitudeWidth N n p) (gaussianIntegerPi p).numerator.natAbs)
    (decide ((gaussianIntegerPi p).numerator<0))
private def awFrequencyWord (N n p : ℕ) (x : Reg n) : Reg (q1AngleWordMagnitudeWidth N n p+1) :=
  booleanSignedWordPadTo n (q1AngleWordMagnitudeWidth N n p)
    (by
      change n ≤ max (max (gaussianIntegerPi p).numerator.natAbs.size ((gaussianIntegerPi p).denominator*N).size) n+1
      omega) false (Fin.snoc x false)
private theorem aw_mul_input (N n p : ℕ) (x : Reg n) :
    (fun j => booleanDAGValue (q1AngleWordBase n) x
      (booleanSignedPairSelect (q1AngleWordMagnitudeWidth N n p)
        (q1AngleWordLiteral n (q1AngleWordMagnitudeWidth N n p) (gaussianIntegerPi p).numerator)
        (q1AngleWordFrequency N n p) j)) =
      booleanWordSignedMulInput (q1AngleWordMagnitudeWidth N n p)
        (fun j => awPiWord N n p j.castSucc) (fun j => awFrequencyWord N n p x j.castSucc)
        (awPiWord N n p (Fin.last (q1AngleWordMagnitudeWidth N n p)))
        (awFrequencyWord N n p x (Fin.last (q1AngleWordMagnitudeWidth N n p))) := by
  rw [aw_pair_fun,aw_literal,aw_frequency]
  exact aw_pair_map _ _ _ id
private theorem aw_mul_word (N n p : ℕ) (x : Reg n) :
    awWord (q1AngleWordMul N n p) x =
      booleanWordSignedMulResult (q1AngleWordMagnitudeWidth N n p)
        (fun j => awPiWord N n p j.castSucc) (fun j => awFrequencyWord N n p x j.castSucc)
        (awPiWord N n p (Fin.last (q1AngleWordMagnitudeWidth N n p)))
        (awFrequencyWord N n p x (Fin.last (q1AngleWordMagnitudeWidth N n p))) := by
  funext j
  unfold awWord q1AngleWordMul
  rw [aw_append_value,aw_mul_input]
  rfl
private theorem aw_mul_value (N n p : ℕ) (x : Reg n) :
    awDecode (2*q1AngleWordMagnitudeWidth N n p) (awWord (q1AngleWordMul N n p) x) =
      (gaussianIntegerPi p).numerator*(booleanWordLSBValue n x : ℤ) := by
  rw [aw_mul_word]
  change booleanWordSignedMulValue (q1AngleWordMagnitudeWidth N n p) _ _ _ _ = _
  rw [boolean_word_signed_mul_value]
  have hp : awDecode (q1AngleWordMagnitudeWidth N n p) (awPiWord N n p)=(gaussianIntegerPi p).numerator := by
    have hw : (gaussianIntegerPi p).numerator.natAbs.size ≤ q1AngleWordMagnitudeWidth N n p := by
      dsimp only [q1AngleWordMagnitudeWidth]
      omega
    simpa only [awDecode,awPiWord,Fin.snoc_castSucc,Fin.snoc_last] using
      boolean_signed_word_encode_exact _ _ hw
  have hk : awDecode (q1AngleWordMagnitudeWidth N n p) (awFrequencyWord N n p x)=(booleanWordLSBValue n x : ℤ) := by
    unfold awFrequencyWord
    rw [aw_pad_value]
    simp only [awDecode,Fin.snoc_castSucc,Fin.snoc_last,booleanWordSignedValue,Bool.false_eq_true,if_false]
  change awDecode (q1AngleWordMagnitudeWidth N n p) (awPiWord N n p) *
    awDecode (q1AngleWordMagnitudeWidth N n p) (awFrequencyWord N n p x) = _
  rw [hp,hk]
private theorem aw_old (N n p : ℕ) (x : Reg n) (j : Fin (n+2)) :
    booleanDAGValue (q1AngleWordMul N n p).graph x (q1AngleWordOld N n p j) =
      booleanDAGValue (q1AngleWordBase n) x j := by
  unfold q1AngleWordOld q1AngleWordMul
  exact boolean_dag_splice_prefix _ _ _ x j
private def awNumeratorWord (N n a p : ℕ) (x : Reg n) : Reg (q1AngleWordDivWidth N n a p+1) :=
  fun j => booleanDAGValue (q1AngleWordMul N n p).graph x (q1AngleWordNumerator N n a p j)
private def awDenominatorWord (N n a p : ℕ) (x : Reg n) : Reg (q1AngleWordDivWidth N n a p+1) :=
  fun j => booleanDAGValue (q1AngleWordMul N n p).graph x (q1AngleWordDenominator N n a p j)
private theorem aw_numerator (N n a p : ℕ) (x : Reg n) :
    awNumeratorWord N n a p x = booleanSignedWordShift (2*q1AngleWordMagnitudeWidth N n p) a false
      (awWord (q1AngleWordMul N n p) x) := by
  unfold awNumeratorWord q1AngleWordNumerator
  exact aw_shift_map (2*q1AngleWordMagnitudeWidth N n p) a
    (q1AngleWordOld N n p (q1AngleWordZero n)) (q1AngleWordMul N n p).output
    (booleanDAGValue (q1AngleWordMul N n p).graph x)
    ((aw_old N n p x (q1AngleWordZero n)).trans (aw_base_zero n x))
private theorem aw_numerator_value (N n a p : ℕ) (x : Reg n) :
    awDecode (q1AngleWordDivWidth N n a p) (awNumeratorWord N n a p x) =
      (2:ℤ)^a*((gaussianIntegerPi p).numerator*(booleanWordLSBValue n x : ℤ)) := by
  rw [aw_numerator]
  have h := boolean_signed_word_shift_value (2*q1AngleWordMagnitudeWidth N n p) a (awWord (q1AngleWordMul N n p) x)
  change awDecode _ _=(2:ℤ)^a*awDecode _ _ at h
  exact h.trans (congrArg (fun z : ℤ => (2:ℤ)^a*z) (aw_mul_value N n p x))
private theorem aw_denominator (N n a p : ℕ) (x : Reg n) :
    awDenominatorWord N n a p x =
      (Fin.snoc (booleanWordEncode (q1AngleWordDivWidth N n a p) ((gaussianIntegerPi p).denominator*N)) false :
        Reg (q1AngleWordDivWidth N n a p+1)) := by
  unfold awDenominatorWord q1AngleWordDenominator
  simp only [aw_old]
  have hn : ¬((((gaussianIntegerPi p).denominator*N : ℕ) : ℤ) < 0) :=
    not_lt_of_ge (Int.natCast_nonneg _)
  simpa only [Int.natAbs_natCast, hn, decide_false] using
    aw_literal n (q1AngleWordDivWidth N n a p) (((gaussianIntegerPi p).denominator*N : ℕ) : ℤ) x
private theorem aw_denominator_magnitude (N n a p : ℕ) (x : Reg n) :
    booleanWordLSBValue (q1AngleWordDivWidth N n a p) (fun j => awDenominatorWord N n a p x j.castSucc)=
      (gaussianIntegerPi p).denominator*N := by
  rw [aw_denominator]
  simp only [Fin.snoc_castSucc]
  apply boolean_word_encode_exact
  dsimp only [q1AngleWordDivWidth,q1AngleWordMagnitudeWidth]
  omega

private theorem aw_source_input (N n a p : ℕ) (x : Reg n) :
    (fun j => booleanDAGValue (q1AngleWordMul N n p).graph x (q1AngleWordSource N n a p j)) =
      booleanWordSignedDivInput (q1AngleWordDivWidth N n a p)
        (fun j => awNumeratorWord N n a p x j.castSucc) (fun j => awDenominatorWord N n a p x j.castSucc)
        (awNumeratorWord N n a p x (Fin.last (q1AngleWordDivWidth N n a p))) := by
  funext j
  have h := congrFun (aw_pair_map (q1AngleWordDivWidth N n a p)
    (q1AngleWordNumerator N n a p) (q1AngleWordDenominator N n a p)
    (booleanDAGValue (q1AngleWordMul N n p).graph x)) j.castSucc
  simp only [booleanWordSignedMulInput,Fin.snoc_castSucc] at h
  cases j
  simpa only [q1AngleWordSource, awNumeratorWord, awDenominatorWord,
    booleanWordSignedDivInput,Fin.castSucc_mk] using h
private theorem aw_main_word (N n a p : ℕ) (x : Reg n) :
    awWord (q1AngleWordProgram N n a p) x =
      booleanWordSignedDivResult (q1AngleWordDivWidth N n a p)
        (fun j => awNumeratorWord N n a p x j.castSucc) (fun j => awDenominatorWord N n a p x j.castSucc)
        (awNumeratorWord N n a p x (Fin.last (q1AngleWordDivWidth N n a p))) := by
  funext j
  unfold awWord q1AngleWordProgram
  dsimp only
  rw [aw_append_value,aw_source_input]
  rfl

theorem q1_angle_word_value (N n a p : ℕ) (x : Reg n) :
    q1AngleWordValue N n a p x=(q1AngleScan (gaussianIntegerPi p) N (booleanWordLSBValue n x) a).quotient := by
  change awDecode (q1AngleWordDivWidth N n a p+2) (awWord (q1AngleWordProgram N n a p) x)=_
  rw [aw_main_word]
  change booleanWordSignedDivValue (q1AngleWordDivWidth N n a p) _ _ _ = _
  rw [boolean_word_signed_div_value]
  change awDecode (q1AngleWordDivWidth N n a p) (awNumeratorWord N n a p x) /
    (booleanWordLSBValue (q1AngleWordDivWidth N n a p) (fun j => awDenominatorWord N n a p x j.castSucc) : ℤ) = _
  rw [aw_numerator_value,aw_denominator_magnitude,(q1_angle_scan_value _ _ _ _).2.2]
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul]

theorem q1_angle_word_zero (N n a p : ℕ) (x : Reg n) :
    let P := q1AngleWordProgram N n a p
    booleanDAGValue P.graph x P.zero=false := by
  unfold q1AngleWordProgram
  dsimp only
  rw [aw_append_old]
  exact (aw_old N n p x (q1AngleWordZero n)).trans (aw_base_zero n x)

private theorem aw_width (N n p : ℕ) :
    q1AngleWordMagnitudeWidth N n p ≤ 16*(p+8)^2+N.size+n+1 := by
  let P := 16*(p+8)^2
  have hpi := gaussian_integer_pi_bits p
  have hn : (gaussianIntegerPi p).numerator.natAbs.size ≤ P := hpi.1.trans hpi.2.2.2
  have hd : (gaussianIntegerPi p).denominator.size ≤ P := hpi.2.1.trans hpi.2.2.2
  have hD : ((gaussianIntegerPi p).denominator*N).size ≤ P+N.size := by
    have h := gaussian_integer_mul_bits ((gaussianIntegerPi p).denominator : ℤ) (N:ℤ) P N.size
      (by simpa only [Int.natAbs_natCast] using hd) (by simp)
    simpa only [←Nat.cast_mul,Int.natAbs_natCast] using h
  unfold q1AngleWordMagnitudeWidth
  change max (max (gaussianIntegerPi p).numerator.natAbs.size ((gaussianIntegerPi p).denominator*N).size) n+1 ≤ P+N.size+n+1
  omega
private theorem aw_nodes (N n a p : ℕ) :
    (q1AngleWordProgram N n a p).nodes ≤ q1AngleWordNodeBound N n a p := by
  let W := q1AngleWordMagnitudeWidth N n p
  let R := q1AngleWordDivWidth N n a p
  let s := 16*(p+8)^2+N.size+n+a+2
  have hw := aw_width N n p
  have hs : W+a+1 ≤ s := by dsimp only [s,W]; omega
  have hr : R=2*W+a := rfl
  have hm := (boolean_word_signed_mul_resources W).1
  have hd := (boolean_word_signed_div_resources R).1
  have hb : 2+(11*W^2+W+2)+(20*R^2+17*R+10) ≤ 128*(W+a+1)^2 := by
    rw [hr]
    nlinarith only [Nat.zero_le W,Nat.zero_le a,Nat.zero_le (W*a),Nat.zero_le (W^2),Nat.zero_le (a^2)]
  have hc := Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hs 2)
  unfold q1AngleWordProgram q1AngleWordMul q1AngleWordNodeBound
  change 2+(booleanWordSignedMulProgram W).nodes+(booleanWordSignedDivProgram R).nodes ≤ 128*s^2
  exact (show 2+(booleanWordSignedMulProgram W).nodes+(booleanWordSignedDivProgram R).nodes ≤
    2+(11*W^2+W+2)+(20*R^2+17*R+10) by omega).trans (hb.trans hc)

theorem q1_angle_word_resources (N n a p : ℕ) :
    let C := q1AngleWordNodeBound N n a p
    let R := q1AngleWordDivWidth N n a p
    let P := q1AngleWordProgram N n a p
    let gs := booleanDAGSteps P.graph P.output
    q1AngleWordMagnitudeWidth N n p ≤ 16*(p+8)^2+N.size+n+1 ∧
      P.nodes ≤ C ∧ reflectionLegal gs ∧ gs.length ≤ 30*C+R+3 ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      n+P.nodes+(R+3) ≤ n+C+R+3 := by
  have hw := aw_width N n p
  have hn := aw_nodes N n a p
  have h := boolean_dag_resources (q1AngleWordProgram N n a p).graph (q1AngleWordProgram N n a p).output
  refine ⟨hw,hn,h.1,by have := h.2.1; omega,h.2.2.1,h.2.2.2,?_⟩
  omega

theorem q1_angle_word_basis (N n a p : ℕ) (x : Reg n) (y : Reg (q1AngleWordDivWidth N n a p+3)) :
    let R := q1AngleWordDivWidth N n a p
    let P := q1AngleWordProgram N n a p
    Run (1 : Matrix (Reg (n+P.nodes+(R+3))) (Reg (n+P.nodes+(R+3))) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes (R+3) x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes (R+3) x (fun j => y j ^^ q1AngleWordResult N n a p x j)) := boolean_dag_basis _ _ _ _

theorem q1_angle_word_coherent (N n a p : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg (q1AngleWordDivWidth N n a p+3))) :
    let R := q1AngleWordDivWidth N n a p
    let P := q1AngleWordProgram N n a p
    Run (1 : Matrix (Reg (n+P.nodes+(R+3))) (Reg (n+P.nodes+(R+3))) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (booleanDAGEmbed n P.nodes (R+3) ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes (R+3) xy.1 (fun j => xy.2 j ^^ q1AngleWordResult N n a p xy.1 j)) := boolean_dag_coherent _ _ _

theorem q1_angle_word_label (N : ℕ) (k : Fin N) (a p : ℕ) :
    q1AngleWordValue N N.size a p (booleanWordEncode N.size k.val)=
      (q1AngleScan (gaussianIntegerPi p) N k.val a).quotient := by
  rw [q1_angle_word_value,boolean_word_encode_exact N.size k.val (Nat.size_le_size (Nat.le_of_lt k.isLt))]

end QuantumAlgorithmResearch.RitzQuantumAccess
