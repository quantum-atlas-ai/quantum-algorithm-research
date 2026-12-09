import QuantumAlgorithmResearch.DenseHistory.ClockHornerData
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGSignedExpression
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGSignedLowWord
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncoding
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
open Qatlib.Concepts.ReferenceError.MixturePaths
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Exact semantics and paid resources of the shared clock Horner graph. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped BigOperators

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock

theorem clockSquareWidth_eq (n : ℕ) : clockSquareWidth n = 2*(n+4) := by
  simp only [clockSquareWidth,clockSquareExpr,clockIndexExpr,booleanSignedExprWidth,Nat.max_self]
  omega

theorem integerHornerBound_tail_le (c : ℤ) (cs : List ℤ) (A : ℕ) :
    integerHornerBound cs A ≤ integerHornerBound (c::cs) A := by
  simp only [integerHornerBound,List.map_cons,List.sum_cons,List.length_cons]
  apply Nat.mul_le_mul (by omega)
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem integerHornerBound_head (c : ℤ) (cs : List ℤ) (A : ℕ) :
    c.natAbs ≤ integerHornerBound (c::cs) A := by
  have hp : 1 ≤ (A+1)^(c::cs).length := Nat.one_le_pow _ _ (by omega)
  dsimp only [integerHornerBound]
  simp only [List.map_cons,List.sum_cons]
  exact (show c.natAbs ≤ c.natAbs+(cs.map Int.natAbs).sum+1 by omega).trans
    (Nat.le_mul_of_pos_right _ (by omega))

/-- Intermediate Horner values use an absolute coefficient bound, never cancellation. -/
theorem integerHorner_natAbs_le (cs : List ℤ) (x : ℤ) (A : ℕ) (hx : x.natAbs ≤ A) :
    (integerHorner cs x).natAbs ≤ integerHornerBound cs A := by
  induction cs with
  | nil => simp [integerHorner,integerHornerBound]
  | cons c cs ih =>
    have ht := Int.natAbs_add_le c (x*integerHorner cs x)
    rw [Int.natAbs_mul] at ht
    have hm := Nat.mul_le_mul hx ih
    have hp : 1 ≤ (A+1)^cs.length := Nat.one_le_pow _ _ (by omega)
    change (c+x*integerHorner cs x).natAbs ≤ _
    apply ht.trans
    have hu : c.natAbs+x.natAbs*(integerHorner cs x).natAbs ≤
        c.natAbs+A*integerHornerBound cs A := by omega
    apply hu.trans
    simp only [integerHornerBound,List.map_cons,List.sum_cons,List.length_cons,pow_succ]
    have hb : (cs.map Int.natAbs).sum+1 ≤ c.natAbs+(cs.map Int.natAbs).sum+1 := by omega
    have hc : c.natAbs ≤ (c.natAbs+(cs.map Int.natAbs).sum+1)*(A+1)^cs.length :=
      (show c.natAbs ≤ c.natAbs+(cs.map Int.natAbs).sum+1 by omega).trans
        (Nat.le_mul_of_pos_right _ (by omega))
    calc
      _ ≤ (c.natAbs+(cs.map Int.natAbs).sum+1)*(A+1)^cs.length+
          A*((c.natAbs+(cs.map Int.natAbs).sum+1)*(A+1)^cs.length) :=
        Nat.add_le_add hc (Nat.mul_le_mul_left A (Nat.mul_le_mul_right _ hb))
      _ = _ := by ring

theorem clockMidpointNumerator_natAbs (N j : ℕ) (hj : j < N) :
    (clockMidpointNumerator N j).natAbs ≤ 2*N := by
  have hj' : (j:ℤ)+1 ≤ N := by exact_mod_cast hj
  have hj0 : (0:ℤ) ≤ j := by positivity
  have he : |clockMidpointNumerator N j| ≤ (2*N:ℕ) := by
    simp only [clockMidpointNumerator,Nat.cast_mul,Nat.cast_ofNat]
    rw [abs_le]
    constructor <;> omega
  have hc : ((clockMidpointNumerator N j).natAbs:ℤ) ≤ (2*N:ℕ) := by
    simpa only [Int.natCast_natAbs] using he
  exact_mod_cast hc

private def decode (W : ℕ) (a : Reg (W+1)) : ℤ :=
  booleanWordSignedValue W (fun j => a j.castSucc) (a (Fin.last W))
private def stateSquare {n W : ℕ} (p : ClockHornerState n W) (x : Reg n) : Reg (W+1) :=
  fun j => booleanDAGValue p.graph x (p.square j)
private def stateWord {n W : ℕ} (p : ClockHornerState n W) (x : Reg n) : Reg (W+1) :=
  fun j => booleanDAGValue p.graph x (p.value j)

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

private theorem low_map {α : Type*} (U W : ℕ) (hW : W ≤ U)
    (a : Fin (U+1) → α) (f : α → Bool) :
    (fun j => f (booleanSignedWordLow U W hW a j)) =
      booleanSignedWordLow U W hW (fun j => f (a j)) := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [booleanSignedWordLow,Fin.snoc_last]
  · simp only [booleanSignedWordLow,Fin.snoc_castSucc]

private theorem constants_input (n : ℕ) (x : Reg n) (j : Fin n) :
    booleanDAGValue (clockHornerConstants n) x ⟨j.val,by have := j.isLt; omega⟩ = x j := by
  change booleanDAGValue (clockHornerConstants n) x j.castSucc.castSucc = x j
  simp only [clockHornerConstants,booleanDAGValue,Fin.lastCases_castSucc]
private theorem constants_zero (n : ℕ) (x : Reg n) :
    booleanDAGValue (clockHornerConstants n) x ⟨n,by omega⟩ = false := by
  change booleanDAGValue (clockHornerConstants n) x (Fin.last n).castSucc = false
  simp only [clockHornerConstants,booleanDAGValue,Fin.lastCases_castSucc,booleanNodeValue]
  exact Fin.lastCases_last (n := n) (motive := fun _ => Bool) (last := false) (cast := x)
private theorem constants_one (n : ℕ) (x : Reg n) :
    booleanDAGValue (clockHornerConstants n) x ⟨n+1,by omega⟩ = true := by
  change booleanDAGValue (clockHornerConstants n) x (Fin.last (n+1)) = true
  simp only [clockHornerConstants,booleanDAGValue,Fin.lastCases_last,booleanNodeValue]

private theorem seed_constants (n W : ℕ) (hW : clockSquareWidth n ≤ W) (x : Reg n) :
    booleanDAGValue (clockHornerSeed n W hW).graph x (clockHornerSeed n W hW).zero = false ∧
      booleanDAGValue (clockHornerSeed n W hW).graph x (clockHornerSeed n W hW).one = true := by
  dsimp only [clockHornerSeed,clockSquareProgram]
  exact ⟨(append_old _ _ _ x _).trans (constants_zero n x),
    (append_old _ _ _ x _).trans (constants_one n x)⟩

private theorem seed_value (n W : ℕ) (hW : clockSquareWidth n ≤ W) (x : Reg n) :
    decode W (stateWord (clockHornerSeed n W hW) x) = 0 := by
  have hz := (seed_constants n W hW x).1
  have hw : stateWord (clockHornerSeed n W hW) x = fun _ => false := by
    funext j
    exact hz
  rw [hw]
  simp [decode,booleanWordSignedValue,boolean_word_lsb_value]

private def squareSourceImage (n : ℕ) (x : Reg n) : Reg (1*(n+1)) :=
  fun k => booleanDAGValue (clockHornerConstants n) x (clockSquareSource n k)

private theorem square_source_value (n : ℕ) (x : Reg n) (k : Fin (1*(n+1))) :
    squareSourceImage n x k = if hk : k.val < n then x ⟨k.val,hk⟩ else false := by
  dsimp only [squareSourceImage,clockSquareSource]
  split_ifs with hk
  · exact constants_input n x ⟨k.val,hk⟩
  · exact constants_zero n x

private theorem square_source_decode (n : ℕ) (x : Reg n) :
    booleanSignedExprInputValue n (squareSourceImage n x) 0 = (booleanWordLSBValue n x:ℤ) := by
  have hw : (fun k : Fin (n+1) => squareSourceImage n x ⟨k.val,by have := k.isLt; omega⟩) =
      Fin.snoc x false := by
    funext k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [square_source_value,Fin.val_last,lt_self_iff_false,dite_false,Fin.snoc_last]
    · simp only [square_source_value,Fin.val_castSucc,dif_pos j.isLt,Fin.snoc_castSucc]
  change decode n (fun k => squareSourceImage n x ⟨0*(n+1)+k.val,by have := k.isLt; omega⟩) = _
  simp only [zero_mul,zero_add]
  rw [hw]
  simp only [decode,Fin.snoc_castSucc,Fin.snoc_last,booleanWordSignedValue,Bool.false_eq_true,ite_false]

private theorem square_program_value (n : ℕ) (x : Reg n) :
    decode (clockSquareWidth n) (fun j => booleanDAGValue (clockSquareProgram n).graph x
      ((clockSquareProgram n).output j)) =
        (clockMidpointNumerator (2^n) (booleanWordLSBValue n x))^2 := by
  have hw : (fun j => booleanDAGValue (clockSquareProgram n).graph x ((clockSquareProgram n).output j)) =
      booleanSignedExprResult n (clockSquareExpr n) (squareSourceImage n x) := by
    funext j
    exact append_value _ _ _ _ _
  rw [hw]
  change booleanSignedExprValue n (clockSquareExpr n) (squareSourceImage n x) = _
  rw [boolean_signed_expr_value]
  simp only [clockSquareExpr,clockIndexExpr,booleanSignedExprEval,square_source_decode,
    clockMidpointNumerator,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  ring

private theorem seed_square (n W : ℕ) (hW : clockSquareWidth n ≤ W) (x : Reg n) :
    decode W (stateSquare (clockHornerSeed n W hW) x) =
      (clockMidpointNumerator (2^n) (booleanWordLSBValue n x))^2 := by
  have hz := (seed_constants n W hW x).1
  have hw : stateSquare (clockHornerSeed n W hW) x =
      booleanSignedWordPadTo (clockSquareWidth n) W hW false
        (fun j => booleanDAGValue (clockSquareProgram n).graph x ((clockSquareProgram n).output j)) := by
    exact pad_map _ _ _ _ _ _ hz
  rw [hw,pad_value,square_program_value]

private theorem step_constants {n W : ℕ} (p : ClockHornerState n W) (x : Reg n) (c : ℤ) :
    booleanDAGValue (clockHornerStep p c).graph x (clockHornerStep p c).zero = booleanDAGValue p.graph x p.zero ∧
      booleanDAGValue (clockHornerStep p c).graph x (clockHornerStep p c).one = booleanDAGValue p.graph x p.one := by
  dsimp only [clockHornerStep]
  exact ⟨append_old _ _ _ _ _,append_old _ _ _ _ _⟩

private theorem step_square {n W : ℕ} (p : ClockHornerState n W) (x : Reg n) (c : ℤ) :
    stateSquare (clockHornerStep p c) x = stateSquare p x := by
  funext j
  exact append_old _ _ _ _ _

private theorem prefix_constants (n W : ℕ) (hW : clockSquareWidth n ≤ W) (cs : List ℤ) (x : Reg n) :
    booleanDAGValue (clockHornerPrefix n W hW cs).graph x (clockHornerPrefix n W hW cs).zero = false ∧
      booleanDAGValue (clockHornerPrefix n W hW cs).graph x (clockHornerPrefix n W hW cs).one = true := by
  induction cs with
  | nil => exact seed_constants n W hW x
  | cons c cs ih =>
    exact ⟨(step_constants _ x c).1.trans ih.1,(step_constants _ x c).2.trans ih.2⟩

private theorem prefix_square (n W : ℕ) (hW : clockSquareWidth n ≤ W) (cs : List ℤ) (x : Reg n) :
    decode W (stateSquare (clockHornerPrefix n W hW cs) x) =
      (clockMidpointNumerator (2^n) (booleanWordLSBValue n x))^2 := by
  induction cs with
  | nil => exact seed_square n W hW x
  | cons c cs ih => simpa only [clockHornerPrefix,step_square] using ih

private theorem literal_decode {n W : ℕ} (p : ClockHornerState n W) (x : Reg n) (c : ℤ)
    (hz : booleanDAGValue p.graph x p.zero = false) (ho : booleanDAGValue p.graph x p.one = true)
    (hc : c.natAbs.size ≤ W) :
    decode W (fun j => booleanDAGValue p.graph x (clockHornerLiteral p c j)) = c := by
  have hw : (fun j => booleanDAGValue p.graph x (clockHornerLiteral p c j)) =
      Fin.snoc (booleanWordEncode W c.natAbs) (decide (c < 0)) := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [clockHornerLiteral,Fin.snoc_last]
      split_ifs <;> simp_all
    · simp only [clockHornerLiteral,Fin.snoc_castSucc]
      cases booleanWordEncode W c.natAbs k <;> simp [hz,ho]
  rw [hw]
  simpa only [decode,Fin.snoc_castSucc,Fin.snoc_last] using boolean_signed_word_encode_exact W c hc

private def sourceImage {n W : ℕ} (p : ClockHornerState n W) (c : ℤ) (x : Reg n) : Reg (3*(W+1)) :=
  fun j => booleanDAGValue p.graph x (clockHornerSource p c j)

private theorem slot_div (W s : ℕ) (k : Fin (W+1)) : (s*(W+1)+k.val)/(W+1) = s := by
  rw [Nat.mul_comm s,Nat.mul_add_div (by omega),Nat.div_eq_of_lt k.isLt,add_zero]
private theorem slot_mod (W s : ℕ) (k : Fin (W+1)) : (s*(W+1)+k.val)%(W+1) = k.val := by
  rw [Nat.mul_comm s,Nat.mul_add_mod,Nat.mod_eq_of_lt k.isLt]

private theorem source_slot {n W : ℕ} (p : ClockHornerState n W) (c : ℤ) (x : Reg n) (s : Fin 3) :
    (fun k : Fin (W+1) => sourceImage p c x ⟨s.val*(W+1)+k.val,by have := s.isLt; have := k.isLt; nlinarith⟩) =
      if s.val=0 then stateSquare p x else if s.val=1 then stateWord p x else
        (fun j => booleanDAGValue p.graph x (clockHornerLiteral p c j)) := by
  funext k
  simp only [sourceImage,clockHornerSource,slot_div,slot_mod]
  split_ifs <;> rfl

private theorem source_decode {n W : ℕ} (p : ClockHornerState n W) (c : ℤ) (x : Reg n)
    (hz : booleanDAGValue p.graph x p.zero = false) (ho : booleanDAGValue p.graph x p.one = true)
    (hc : c.natAbs.size ≤ W) (s : Fin 3) :
    booleanSignedExprInputValue W (sourceImage p c x) s =
      (![decode W (stateSquare p x),decode W (stateWord p x),c] : Fin 3 → ℤ) s := by
  change decode W (fun k => sourceImage p c x ⟨s.val*(W+1)+k.val,by have := s.isLt; have := k.isLt; nlinarith⟩) = _
  rw [source_slot]
  fin_cases s
  · rfl
  · rfl
  · exact literal_decode p x c hz ho hc

private theorem kernel_value {n W : ℕ} (p : ClockHornerState n W) (c : ℤ) (x : Reg n)
    (hz : booleanDAGValue p.graph x p.zero = false) (ho : booleanDAGValue p.graph x p.one = true)
    (hc : c.natAbs.size ≤ W) :
    booleanSignedExprValue W clockHornerExpr (sourceImage p c x) =
      c+decode W (stateSquare p x)*decode W (stateWord p x) := by
  rw [boolean_signed_expr_value]
  simp only [clockHornerExpr,booleanSignedExprEval,source_decode p c x hz ho hc]
  rfl

private theorem step_word {n W : ℕ} (p : ClockHornerState n W) (c : ℤ) (x : Reg n) :
    stateWord (clockHornerStep p c) x =
      booleanSignedWordLow (clockHornerKernelWidth W) W (by rw [clockHornerKernelWidth_eq]; omega)
        (booleanSignedExprResult W clockHornerExpr (sourceImage p c x)) := by
  let q := booleanDAGAppendWord p.graph (clockHornerSource p c) (clockHornerKernel W)
  have hv : (fun j => booleanDAGValue q.graph x (q.output j)) =
      booleanSignedExprResult W clockHornerExpr (sourceImage p c x) := by
    funext j
    exact append_value _ _ _ _ _
  exact (low_map _ _ _ q.output (booleanDAGValue q.graph x)).trans (congrArg
    (booleanSignedWordLow (clockHornerKernelWidth W) W (by rw [clockHornerKernelWidth_eq]; omega)) hv)

private theorem step_value {n W : ℕ} (p : ClockHornerState n W) (c : ℤ) (x : Reg n)
    (hz : booleanDAGValue p.graph x p.zero = false) (ho : booleanDAGValue p.graph x p.one = true)
    (hc : c.natAbs.size ≤ W)
    (hfit : (c+decode W (stateSquare p x)*decode W (stateWord p x)).natAbs.size ≤ W) :
    decode W (stateWord (clockHornerStep p c) x) = c+decode W (stateSquare p x)*decode W (stateWord p x) := by
  rw [step_word]
  have he := kernel_value p c x hz ho hc
  have hf : (booleanSignedExprValue W clockHornerExpr (sourceImage p c x)).natAbs.size ≤ W := by
    rw [he]
    exact hfit
  exact (boolean_signed_word_low_value _ _ _ _ hf).trans he

private theorem prefix_value (n W : ℕ) (hW : clockSquareWidth n ≤ W) (cs : List ℤ) (x : Reg n)
    (hfit : (integerHornerBound cs (4*(2^n)^2)).size ≤ W) :
    decode W (stateWord (clockHornerPrefix n W hW cs) x) =
      integerHorner cs ((clockMidpointNumerator (2^n) (booleanWordLSBValue n x))^2) := by
  induction cs with
  | nil => exact seed_value n W hW x
  | cons c cs ih =>
    have ht := (Nat.size_le_size (integerHornerBound_tail_le c cs (4*(2^n)^2))).trans hfit
    have hv := ih ht
    have hc := (Nat.size_le_size (integerHornerBound_head c cs (4*(2^n)^2))).trans hfit
    have hz := prefix_constants n W hW cs x
    have hx := prefix_square n W hW cs x
    have hidx : booleanWordLSBValue n x < 2^n := (bitVecEquiv n (fun j => x (Fin.rev j))).isLt
    have ha := clockMidpointNumerator_natAbs (2^n) (booleanWordLSBValue n x) hidx
    have hsq : ((clockMidpointNumerator (2^n) (booleanWordLSBValue n x))^2).natAbs ≤ 4*(2^n)^2 := by
      rw [Int.natAbs_pow]
      simpa only [mul_pow,show (2:ℕ)^2 = 4 by decide] using Nat.pow_le_pow_left ha 2
    have hb := (Nat.size_le_size (integerHorner_natAbs_le (c::cs) _ _ hsq)).trans hfit
    have hf : (c+decode W (stateSquare (clockHornerPrefix n W hW cs) x)*
        decode W (stateWord (clockHornerPrefix n W hW cs) x)).natAbs.size ≤ W := by
      rw [hx,hv]
      exact hb
    have he := step_value (clockHornerPrefix n W hW cs) c x hz.1 hz.2 hc hf
    rw [hx,hv] at he
    exact he

/-- Every raw clock index reaches the exact integer polynomial through the emitted graph. -/
theorem clock_horner_value (n : ℕ) (cs : List ℤ) (x : Reg n) :
    clockHornerValue n cs x = integerHorner cs
      ((clockMidpointNumerator (2^n) (booleanWordLSBValue n x))^2) := by
  exact prefix_value n (clockHornerWidth n cs) (by unfold clockHornerWidth; omega) cs x
    (by unfold clockHornerWidth; omega)

theorem clock_horner_zero (n : ℕ) (cs : List ℤ) (x : Reg n) :
    booleanDAGValue (clockHornerProgram n cs).graph x (clockHornerProgram n cs).zero = false :=
  (prefix_constants n (clockHornerWidth n cs) (by unfold clockHornerWidth; omega) cs x).1

private theorem prefix_nodes (n W : ℕ) (hW : clockSquareWidth n ≤ W) (cs : List ℤ) :
    (clockHornerPrefix n W hW cs).nodes ≤ 2+booleanSignedExprBudget n (clockSquareExpr n)+
      cs.length*booleanSignedExprBudget W clockHornerExpr := by
  induction cs with
  | nil =>
    have hs := (boolean_signed_expr_resources n (clockSquareExpr n)).1
    change 2+(booleanSignedExprProgram n (clockSquareExpr n)).nodes ≤ _
    simp only [List.length_nil,zero_mul,add_zero]
    omega
  | cons c cs ih =>
    have hs := (boolean_signed_expr_resources W clockHornerExpr).1
    change (clockHornerPrefix n W hW cs).nodes+(clockHornerKernel W).nodes ≤ _
    simp only [clockHornerKernel] at *
    simp only [List.length_cons,Nat.succ_mul]
    omega

/-- Gate and width charges are obtained from the emitted shared graph. -/
theorem clock_horner_resources (n : ℕ) (cs : List ℤ) :
    let W := clockHornerWidth n cs
    let p := clockHornerProgram n cs
    let C := clockHornerNodeBound n cs
    let gs := booleanDAGSteps p.graph p.output
    p.nodes ≤ C ∧ reflectionLegal gs ∧ gs.length ≤ 30*C+(W+1) ∧
      QueryCount (reflectionCompile gs) = 0 ∧ GateCount (reflectionCompile gs) = gs.length ∧
      n+p.nodes+(W+1) ≤ n+C+(W+1) := by
  have hn := prefix_nodes n (clockHornerWidth n cs) (by unfold clockHornerWidth; omega) cs
  have hd := boolean_dag_resources (clockHornerProgram n cs).graph (clockHornerProgram n cs).output
  exact ⟨hn,hd.1,by have := hd.2.1; dsimp only [clockHornerProgram,clockHornerNodeBound] at *; omega,
    hd.2.2.1,hd.2.2.2,by dsimp only [clockHornerProgram,clockHornerNodeBound] at *; omega⟩

end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock
