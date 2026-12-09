import QuantumAlgorithmResearch.RitzQuantumAccess.Q1LiftRitzMatrixData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1RitzMatrix
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TailMatrix
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1LiftThreshold
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdder
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGBilinearQuotientData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGCoarseBranchData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedDivisionData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedDot
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedDotData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.BlockEncoding

/-!
# The actual lift-production graph realizes the retained Ritz matrix

The original scalar and inverse words are supplied at the boundary. Lift
coefficients are actual intermediate selectors, including physical negative
zero, and the same program supplies the matrix normalization and norm error.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1AngleTNumerator q1AngleRNumerator q1AnglePipelineInverseScan
  q1AngleRetainedRitzCorrectionScan q1AngleRetainedAllRitzCorrectionScan
  q1IntegerRitzLiftScan q1IntegerRitzCorrectionScan

private abbrev lrQ (N B : ℕ) := q1LiftRitzPrecision N B
private abbrev lrW (N B : ℕ) := q1LiftRitzScalarWidth N B
private abbrev lrV (N B d : ℕ) := q1LiftThresholdWordWidth (lrW N B) (lrQ N B) d
private abbrev lrM (N B d : ℕ) := q1LiftRitzPrefixWidth N B d
private def lrZ (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) : Fin 4 → ℤ :=
  let q := lrQ N B
  ![q1AngleTNumerator N j q q q q,q1AngleTNumerator N l q q q q,
    q1AngleRNumerator N j q q q q q,q1AngleRNumerator N l q q q q q]
private def lrF (N : ℕ) (j l : Fin N) : Reg (2*N.size) :=
  booleanWordAdderInput N.size (booleanWordEncode N.size j.val) (booleanWordEncode N.size l.val)
private def lrDecode (w : ℕ) (a : Reg (w+1)) : ℤ :=
  booleanWordSignedValue w (fun j => a j.castSucc) (a (Fin.last w))

private theorem lr_interval (x : ℤ) (q : ℕ) (a b : ℤ)
    (hx : (a:ℝ) ≤ (x:ℝ)/(2:ℝ)^q ∧ (x:ℝ)/(2:ℝ)^q ≤ (b:ℝ)) :
    a*(2:ℤ)^q ≤ x ∧ x ≤ b*(2:ℤ)^q := by
  have hQ : (0:ℝ)<(2:ℝ)^q := by positivity
  have hlo := (le_div_iff₀ hQ).mp hx.1
  have hhi := (div_le_iff₀ hQ).mp hx.2
  exact ⟨by exact_mod_cast hlo,by exact_mod_cast hhi⟩
private theorem lr_small_word (q : ℕ) (x : ℤ) (hx : |x| ≤ 3*(2:ℤ)^q) : x.natAbs.size ≤ q+2 := by
  have hp : (0:ℤ)<(2:ℤ)^q := by positivity
  have he : (2:ℤ)^(q+2)=4*(2:ℤ)^q := by rw [pow_add]; norm_num; ring
  have ht : |x| < (2:ℤ)^(q+2) := by rw [he]; linarith
  rw [←Int.natCast_natAbs] at ht
  apply Nat.size_le.mpr
  exact_mod_cast ht
private theorem lr_t_word (N : ℕ) [NeZero N] (j : Fin N) (q : ℕ) :
    (q1AngleTNumerator N j q q q q).natAbs.size ≤ q+2 := by
  have h := lr_interval (q1AngleTNumerator N j q q q q) q 0 3
    (by simpa only [Int.cast_zero,Int.cast_ofNat] using q1_angle_t_bounds N j q q q q)
  have hp : 0 ≤ q1AngleTNumerator N j q q q q := by simpa only [zero_mul] using h.1
  apply lr_small_word
  rw [abs_of_nonneg hp]
  exact h.2
private theorem lr_r_word (N : ℕ) [NeZero N] (j : Fin N) (q : ℕ) :
    (q1AngleRNumerator N j q q q q q).natAbs.size ≤ q+2 := by
  have h := lr_interval (q1AngleRNumerator N j q q q q q) q (-2) 2
    (by simpa only [Int.cast_neg,Int.cast_ofNat] using q1_angle_r_bounds N j q q q q q)
  have ha : |q1AngleRNumerator N j q q q q q| ≤ 2*(2:ℤ)^q := by
    rw [abs_le]
    simpa only [neg_mul] using h
  apply lr_small_word
  have hp : (0:ℤ)<(2:ℤ)^q := by positivity
  exact ha.trans (by linarith)
private theorem lr_z_words (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) :
    ∀ s, (lrZ N j l B s).natAbs.size ≤ lrW N B := by
  intro s
  fin_cases s
  · exact lr_t_word N j (lrQ N B)
  · exact lr_t_word N l (lrQ N B)
  · exact lr_r_word N j (lrQ N B)
  · exact lr_r_word N l (lrQ N B)

private theorem lr_scalar_at (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) (s : Fin 4) (t : Fin (lrW N B+1)) :
    q1LiftRitzScalarInput N j l B ⟨s.val*(lrW N B+1)+t.val,by have := s.isLt; have := t.isLt; nlinarith⟩ =
      (Fin.snoc (booleanWordEncode (lrW N B) (lrZ N j l B s).natAbs) (decide (lrZ N j l B s<0)) : Reg (lrW N B+1)) t := by
  have hd : (s.val*(lrW N B+1)+t.val)/(lrW N B+1)=s.val := by
    rw [Nat.mul_comm s.val,Nat.mul_add_div (by omega),Nat.div_eq_of_lt t.isLt,add_zero]
  have hm : (s.val*(lrW N B+1)+t.val)%(lrW N B+1)=t.val := by
    rw [Nat.mul_comm s.val,Nat.mul_add_mod,Nat.mod_eq_of_lt t.isLt]
  simp only [q1LiftRitzScalarInput,hd,hm]
  rfl
private theorem lr_scalar_decode (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) (s : Fin 4) :
    q1LiftInputValue (lrW N B) (q1LiftRitzScalarInput N j l B) s = lrZ N j l B s := by
  have he : (fun t => q1LiftRitzScalarInput N j l B
      ⟨s.val*(lrW N B+1)+t.val,by have := s.isLt; have := t.isLt; nlinarith⟩) =
      (Fin.snoc (booleanWordEncode (lrW N B) (lrZ N j l B s).natAbs) (decide (lrZ N j l B s<0)) : Reg (lrW N B+1)) :=
    funext (lr_scalar_at N j l B s)
  change lrDecode (lrW N B) (fun t => q1LiftRitzScalarInput N j l B
    ⟨s.val*(lrW N B+1)+t.val,by have := s.isLt; have := t.isLt; nlinarith⟩) = _
  rw [he]
  simpa only [lrDecode,Fin.snoc_castSucc,Fin.snoc_last] using
    boolean_signed_word_encode_exact _ _ (lr_z_words N j l B s)

private theorem lr_scalars_view (N : ℕ) [NeZero N] (j l : Fin N) (B d : ℕ) (i k : Fin 2 × Fin 2) :
    q1LiftThresholdScalars N.size (lrW N B) (lrQ N B) d (q1LiftRitzInput N j l B d i k) = q1LiftRitzScalarInput N j l B := by
  funext h
  have hh := h.isLt
  have ht : h.val < lrM N B d := by change h.val < 4*(lrW N B+1)+9*(lrV N B d+1)+2*N.size; omega
  simp only [q1LiftThresholdScalars,q1LiftRitzInput,q1TailInput,dif_pos ht,q1LiftRitzPrefix,dif_pos hh]
private theorem lr_W_view (N : ℕ) [NeZero N] (j l : Fin N) (B d : ℕ) (i k : Fin 2 × Fin 2) :
    q1LiftThresholdW N.size (lrW N B) (lrQ N B) d (q1LiftRitzInput N j l B d i k) = q1LiftRitzWInput N j l B d := by
  funext h
  have hh : h.val < 9*(lrV N B d+1) := h.isLt
  have ht : 4*(lrW N B+1)+h.val < lrM N B d := by
    change 4*(lrW N B+1)+h.val < 4*(lrW N B+1)+9*(lrV N B d+1)+2*N.size; omega
  have h0 : ¬4*(lrW N B+1)+h.val < 4*(lrW N B+1) := by omega
  have h1 : 4*(lrW N B+1)+h.val < 4*(lrW N B+1)+9*(lrV N B d+1) := by omega
  simp only [q1LiftThresholdW,q1LiftRitzInput,q1TailInput,dif_pos ht,q1LiftRitzPrefix,dif_neg h0,dif_pos h1,Nat.add_sub_cancel_left]
private theorem lr_frequency_view (N : ℕ) [NeZero N] (j l : Fin N) (B d : ℕ) (i k : Fin 2 × Fin 2) :
    q1LiftThresholdFrequency N.size (lrW N B) (lrQ N B) d (q1LiftRitzInput N j l B d i k) = lrF N j l := by
  funext h
  have hh := h.isLt
  have ht : 4*(lrW N B+1)+9*(lrV N B d+1)+h.val < lrM N B d := by
    change _ < 4*(lrW N B+1)+9*(lrV N B d+1)+2*N.size; omega
  have h0 : ¬4*(lrW N B+1)+9*(lrV N B d+1)+h.val < 4*(lrW N B+1) := by omega
  have h1 : ¬4*(lrW N B+1)+9*(lrV N B d+1)+h.val < 4*(lrW N B+1)+9*(lrV N B d+1) := by omega
  simp only [q1LiftThresholdFrequency,q1LiftRitzInput,q1TailInput,dif_pos ht,q1LiftRitzPrefix,dif_neg h0,dif_neg h1,Nat.add_sub_cancel_left]
  rfl
private theorem lr_entry_view (N : ℕ) [NeZero N] (j l : Fin N) (B d : ℕ) (i k : Fin 2 × Fin 2) :
    q1LiftThresholdEntry N.size (lrW N B) (lrQ N B) d (q1LiftRitzInput N j l B d i k) = q1FormedEntryBits i k := by
  funext h
  change q1TailInput (lrM N B d) (q1LiftRitzPrefix N j l B d) (q1FormedEntryBits i k)
    ⟨lrM N B d+h.val,by have := h.isLt; omega⟩ = _
  have hn : ¬lrM N B d+h.val < lrM N B d := by omega
  simp only [q1TailInput,dif_neg hn,Nat.add_sub_cancel_left]

private theorem lr_pad_value (w v : ℕ) (hw : w ≤ v) (a : Reg (w+1)) :
    lrDecode v (booleanSignedWordPadTo w v hw false a) = lrDecode w a := by
  rcases Nat.exists_eq_add_of_le hw with ⟨e,rfl⟩
  have he : booleanSignedWordPadTo w (w+e) (by omega) false a = booleanSignedWordPad w e false a := by
    funext j
    dsimp only [booleanSignedWordPadTo,booleanSignedWordPad]
    split_ifs <;> first | rfl | omega
  rw [he]
  exact boolean_signed_word_pad_value w e a
private def lr_lift_word (w q : ℕ) (x : Reg (4*(w+1))) (s : Fin 13) : Reg (q1LiftTableWidth w q+1) :=
  fun t => q1LiftTableResult w q x ⟨s.val*(q1LiftTableWidth w q+1)+t.val,by have := s.isLt; have := t.isLt; nlinarith⟩

private theorem lr_produced_L_word (n w q d : ℕ) (x : Reg (q1LiftThresholdInputWidth n w q d)) (s : Fin 12) :
    q1RawTableWord (q1LiftThresholdWordWidth w q d) (q1LiftProducedTable n w q d x) ⟨s.val,by have := s.isLt; omega⟩ =
      booleanSignedWordPadTo (q1LiftTableWidth w q) (q1LiftThresholdWordWidth w q d) (Nat.le_max_left _ _) false
        (lr_lift_word w q (q1LiftThresholdScalars n w q d x) ⟨s.val,by have := s.isLt; omega⟩) := by
  funext t
  have ht := t.isLt
  have hs := s.isLt
  have hmul := Nat.mul_le_mul_right (q1LiftThresholdWordWidth w q d+1) (show s.val ≤ 11 by omega)
  have h12 : s.val*(q1LiftThresholdWordWidth w q d+1)+t.val < 12*(q1LiftThresholdWordWidth w q d+1) := by omega
  have hd : (s.val*(q1LiftThresholdWordWidth w q d+1)+t.val)/(q1LiftThresholdWordWidth w q d+1)=s.val := by
    rw [Nat.mul_comm s.val,Nat.mul_add_div (by omega),Nat.div_eq_of_lt t.isLt,add_zero]
  have hm : (s.val*(q1LiftThresholdWordWidth w q d+1)+t.val)%(q1LiftThresholdWordWidth w q d+1)=t.val := by
    rw [Nat.mul_comm s.val,Nat.mul_add_mod,Nat.mod_eq_of_lt t.isLt]
  simp only [q1RawTableWord,q1LiftProducedTable,dif_pos h12,hd,hm]
  rfl
private theorem lr_produced_K_word (n w q d : ℕ) (x : Reg (q1LiftThresholdInputWidth n w q d)) :
    q1RawTableWord (q1LiftThresholdWordWidth w q d) (q1LiftProducedTable n w q d x) 21 =
      booleanSignedWordPadTo (q1LiftTableWidth w q) (q1LiftThresholdWordWidth w q d) (Nat.le_max_left _ _) false
        (lr_lift_word w q (q1LiftThresholdScalars n w q d x) 12) := by
  funext t
  have ht := t.isLt
  have h12 : ¬21*(q1LiftThresholdWordWidth w q d+1)+t.val < 12*(q1LiftThresholdWordWidth w q d+1) := by omega
  have h21 : ¬21*(q1LiftThresholdWordWidth w q d+1)+t.val < 21*(q1LiftThresholdWordWidth w q d+1) := by omega
  change q1LiftProducedTable n w q d x ⟨21*(q1LiftThresholdWordWidth w q d+1)+t.val,by omega⟩ = _
  simp only [q1LiftProducedTable,dif_neg h12,dif_neg h21,Nat.add_sub_cancel_left]
  rfl
private theorem lr_produced_W_word (n w q d : ℕ) (x : Reg (q1LiftThresholdInputWidth n w q d)) (s : Fin 9) :
    q1RawTableWord (q1LiftThresholdWordWidth w q d) (q1LiftProducedTable n w q d x) ⟨12+s.val,by have := s.isLt; omega⟩ =
      (fun t => q1LiftThresholdW n w q d x
        ⟨s.val*(q1LiftThresholdWordWidth w q d+1)+t.val,by have := s.isLt; have := t.isLt; nlinarith⟩) := by
  funext t
  have ht := t.isLt
  have hs := s.isLt
  have hlo := Nat.mul_le_mul_right (q1LiftThresholdWordWidth w q d+1) (show 12 ≤ 12+s.val by omega)
  have hhi := Nat.mul_le_mul_right (q1LiftThresholdWordWidth w q d+1) (show 12+s.val ≤ 20 by omega)
  have h12 : ¬(12+s.val)*(q1LiftThresholdWordWidth w q d+1)+t.val < 12*(q1LiftThresholdWordWidth w q d+1) := by omega
  have h21 : (12+s.val)*(q1LiftThresholdWordWidth w q d+1)+t.val < 21*(q1LiftThresholdWordWidth w q d+1) := by omega
  have he : (12+s.val)*(q1LiftThresholdWordWidth w q d+1)+t.val =
      12*(q1LiftThresholdWordWidth w q d+1)+(s.val*(q1LiftThresholdWordWidth w q d+1)+t.val) := by ring
  simp only [q1RawTableWord,q1LiftProducedTable,dif_neg h12,dif_pos h21]
  simp only [he,Nat.add_sub_cancel_left]

private theorem lr_produced_lift (n w q d : ℕ) (x : Reg (q1LiftThresholdInputWidth n w q d)) :
    let L := q1IntegerRitzLiftScan (q1LiftInputValue w (q1LiftThresholdScalars n w q d x) 0)
      (q1LiftInputValue w (q1LiftThresholdScalars n w q d x) 1)
      (q1LiftInputValue w (q1LiftThresholdScalars n w q d x) 2)
      (q1LiftInputValue w (q1LiftThresholdScalars n w q d x) 3) q
    q1RawTableLift (q1LiftThresholdWordWidth w q d) (q1LiftProducedTable n w q d x)=L.entries ∧
      q1RawTableValue (q1LiftThresholdWordWidth w q d) (q1LiftProducedTable n w q d x) 21=L.denominator := by
  dsimp only
  have h := q1_lift_table_value w q (q1LiftThresholdScalars n w q d x)
  refine ⟨?_,?_⟩
  · funext i k
    let s : Fin 12 := ⟨3*(2*i.1.val+i.2.val)+k.val,by have := i.1.isLt; have := i.2.isLt; have := k.isLt; omega⟩
    change lrDecode (q1LiftThresholdWordWidth w q d)
      (q1RawTableWord (q1LiftThresholdWordWidth w q d) (q1LiftProducedTable n w q d x) ⟨s.val,by have := s.isLt; omega⟩) = _
    rw [lr_produced_L_word,lr_pad_value]
    exact h.1 i k
  · change lrDecode (q1LiftThresholdWordWidth w q d)
      (q1RawTableWord (q1LiftThresholdWordWidth w q d) (q1LiftProducedTable n w q d x) 21) = _
    rw [lr_produced_K_word,lr_pad_value]
    exact h.2
private theorem lr_lift_values (N : ℕ) [NeZero N] (j l : Fin N) (B d : ℕ) (i k : Fin 2 × Fin 2) :
    let a := q1LiftProducedTable N.size (lrW N B) (lrQ N B) d (q1LiftRitzInput N j l B d i k)
    q1RawTableLift (lrV N B d) a=(q1AngleRitzLiftScan N j l B).entries ∧
      q1RawTableValue (lrV N B d) a 21=(q1AngleRitzLiftScan N j l B).denominator := by
  dsimp only
  have h := lr_produced_lift N.size (lrW N B) (lrQ N B) d (q1LiftRitzInput N j l B d i k)
  dsimp only at h
  simp only [lr_scalars_view,lr_scalar_decode] at h
  exact h

private theorem lr_W_at (N : ℕ) [NeZero N] (j l : Fin N) (B d : ℕ) (s : Fin 9) (t : Fin (lrV N B d+1)) :
    q1LiftRitzWInput N j l B d ⟨s.val*(lrV N B d+1)+t.val,by have := s.isLt; have := t.isLt; nlinarith⟩ =
      (Fin.snoc (booleanWordEncode (lrV N B d)
        ((q1AnglePipelineInverseScan N j l B d).entries ⟨s.val/3,by have := s.isLt; omega⟩
          ⟨s.val%3,Nat.mod_lt _ (by omega)⟩).natAbs)
        (decide ((q1AnglePipelineInverseScan N j l B d).entries ⟨s.val/3,by have := s.isLt; omega⟩
          ⟨s.val%3,Nat.mod_lt _ (by omega)⟩<0)) : Reg (lrV N B d+1)) t := by
  have hd : (s.val*(lrV N B d+1)+t.val)/(lrV N B d+1)=s.val := by
    rw [Nat.mul_comm s.val,Nat.mul_add_div (by omega),Nat.div_eq_of_lt t.isLt,add_zero]
  have hm : (s.val*(lrV N B d+1)+t.val)%(lrV N B d+1)=t.val := by
    rw [Nat.mul_comm s.val,Nat.mul_add_mod,Nat.mod_eq_of_lt t.isLt]
  simp only [q1LiftRitzWInput,hd,hm]
private theorem lr_inverse_values (N : ℕ) [NeZero N] (j l : Fin N) (hne : (j,l)≠(0,0)) (B d : ℕ) (i k : Fin 2 × Fin 2) :
    q1RawTableInverse (lrV N B d)
      (q1LiftProducedTable N.size (lrW N B) (lrQ N B) d (q1LiftRitzInput N j l B d i k)) =
      (q1AnglePipelineInverseScan N j l B d).entries := by
  have hw := (q1_angle_pipeline_inverse_scan N j l hne B d).2.2.2.2.1
  have hv : d+1 ≤ lrV N B d := Nat.le_max_right _ _
  funext u v
  let s : Fin 9 := ⟨3*u.val+v.val,by have := u.isLt; have := v.isLt; omega⟩
  have hs0 : (⟨s.val/3,by have := s.isLt; omega⟩ : Fin 3)=u := by apply Fin.ext; have := v.isLt; dsimp only [s]; omega
  have hs1 : (⟨s.val%3,Nat.mod_lt _ (by omega)⟩ : Fin 3)=v := by apply Fin.ext; have := v.isLt; dsimp only [s]; omega
  unfold q1RawTableInverse
  simp only [Nat.add_assoc]
  change lrDecode (lrV N B d) (q1RawTableWord (lrV N B d)
    (q1LiftProducedTable N.size (lrW N B) (lrQ N B) d (q1LiftRitzInput N j l B d i k)) ⟨12+s.val,by have := s.isLt; omega⟩) = _
  rw [lr_produced_W_word]
  simp only [lr_W_view]
  have he : (fun t => q1LiftRitzWInput N j l B d
      ⟨s.val*(lrV N B d+1)+t.val,by have := s.isLt; have := t.isLt; nlinarith⟩) =
      (Fin.snoc (booleanWordEncode (lrV N B d) ((q1AnglePipelineInverseScan N j l B d).entries u v).natAbs)
        (decide ((q1AnglePipelineInverseScan N j l B d).entries u v<0)) : Reg (lrV N B d+1)) := by
    funext t
    simpa only [hs0,hs1] using lr_W_at N j l B d s t
  rw [he]
  simpa only [lrDecode,Fin.snoc_castSucc,Fin.snoc_last] using
    boolean_signed_word_encode_exact (lrV N B d) ((q1AnglePipelineInverseScan N j l B d).entries u v) ((hw u v).trans hv)

private theorem lr_word_zero_iff (w : ℕ) (a : Reg w) :
    booleanWordLSBValue w a = 0 ↔ ∀ j, a j = false := by
  rw [boolean_word_lsb_value]
  constructor
  · intro h j
    have hj := (Finset.sum_eq_zero_iff.mp h) j (Finset.mem_univ j)
    cases hb : a j
    · rfl
    · simp [hb] at hj
  · intro h
    simp [h]
private theorem lr_pair_zero_iff (n : ℕ) (a b : Reg n) :
    booleanWordLSBValue (2*n) (booleanWordAdderInput n a b) = 0 ↔
      booleanWordLSBValue n a = 0 ∧ booleanWordLSBValue n b = 0 := by
  rw [lr_word_zero_iff,lr_word_zero_iff,lr_word_zero_iff]
  constructor
  · intro h
    constructor
    · intro j
      have hj := h ⟨j.val,by have := j.isLt; omega⟩
      simpa only [booleanWordAdderInput,dif_pos j.isLt] using hj
    · intro j
      have hn : ¬n+j.val < n := by omega
      have hj := h ⟨n+j.val,by have := j.isLt; omega⟩
      simpa only [booleanWordAdderInput,dif_neg hn,Nat.add_sub_cancel_left] using hj
  · rintro ⟨ha,hb⟩ j
    by_cases hj : j.val < n
    · simp only [booleanWordAdderInput,dif_pos hj]
      exact ha _
    · simp only [booleanWordAdderInput,dif_neg hj]
      exact hb _
private theorem lr_frequency_zero_iff (N : ℕ) [NeZero N] (j l : Fin N) :
    booleanWordLSBValue (2*N.size)
      (booleanWordAdderInput N.size (booleanWordEncode N.size j.val) (booleanWordEncode N.size l.val)) = 0 ↔
      (j,l)=(0,0) := by
  rw [lr_pair_zero_iff,boolean_word_encode_exact N.size j.val (Nat.size_le_size (Nat.le_of_lt j.isLt)),
    boolean_word_encode_exact N.size l.val (Nat.size_le_size (Nat.le_of_lt l.isLt))]
  simp only [Prod.mk.injEq,Fin.ext_iff,Fin.val_zero]


private theorem lr_raw_correction (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    q1RawTableCorrection N.size (lrV N B d) b d
      (q1LiftProducedTable N.size (lrW N B) (lrQ N B) d (q1LiftRitzInput N j l B d i k))
      (q1LiftThresholdFrequency N.size (lrW N B) (lrQ N B) d (q1LiftRitzInput N j l B d i k)) i k =
      (q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k := by
  rw [lr_frequency_view,q1RawTableCorrection,q1_angle_retained_all_eq,q1AngleAllRitzCorrectionScan]
  simp only [lrF]
  by_cases h : (j,l)=(0,0)
  · rw [if_pos ((lr_frequency_zero_iff N j l).mpr h),if_pos h]
  · rw [if_neg ((lr_frequency_zero_iff N j l).not.mpr h),if_neg h]
    have hl := lr_lift_values N j l B d i k
    dsimp only at hl
    rw [hl.1,hl.2,lr_inverse_values N j l h B d i k]
    rfl

theorem q1_lift_ritz_threshold_word (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    q1LiftThresholdResult N.size (q1LiftRitzScalarWidth N B) (q1LiftRitzPrecision N B) b d
      (q1LiftRitzInput N j l B d i k) =
      q1SignedThresholdWord b ((q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k) := by
  rw [q1_lift_threshold_value,lr_entry_view]
  let a := q1LiftProducedTable N.size (lrW N B) (lrQ N B) d (q1LiftRitzInput N j l B d i k)
  let f := q1LiftThresholdFrequency N.size (lrW N B) (lrQ N B) d (q1LiftRitzInput N j l B d i k)
  let x := booleanTableSelectedInput N.size (lrV N B d) (booleanTableThresholdInput N.size (lrV N B d) a f (q1FormedEntryBits i k))
  have hc : booleanWordCoarseValue N.size (lrV N B d) b d x =
      (q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k :=
    (q1_raw_table_coarse_value N.size (lrV N B d) b d a f i k).trans (lr_raw_correction N j l B d b i k)
  have hz := (q1_angle_retained_pipeline N j l B d b i k).2.1 i k
  have hb : -(18*(2:ℤ)^b) ≤ booleanWordCoarseValue N.size (lrV N B d) b d x ∧
      booleanWordCoarseValue N.size (lrV N B d) b d x ≤ 18*(2:ℤ)^b := by rw [hc]; exact hz
  rw [boolean_table_threshold_value,q1_formed_threshold_word _ _ _ _ _ hb,hc]




private theorem lr_signal (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    q1TailMatrixSignal (lrM N B d) (b+6) (q1LiftRitzProgram N B d b) (q1LiftRitzPrefix N j l B d) i k =
      q1RoundedRitzMatrix N j l B d b i k/32 := by
  unfold q1TailMatrixSignal
  change (q1ComparisonValue (b+6) (q1LiftThresholdResult N.size (lrW N B) (lrQ N B) b d (q1LiftRitzInput N j l B d i k)) : ℂ) = _
  rw [q1_lift_ritz_threshold_word]
  have hz := (q1_angle_retained_pipeline N j l B d b i k).2.1 i k
  rw [(q1_signed_threshold_mean b _ hz).1]
  simp only [q1RoundedRitzMatrix]
  push_cast
  ring

theorem q1_lift_ritz_matrix_corner (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    (q1LiftRitzMatrixFrame N j l B d b)ᴴ * reflectionProgramMatrix (q1LiftRitzMatrixSteps N B d b) *
      q1LiftRitzMatrixFrame N j l B d b = (fun i k => q1RoundedRitzMatrix N j l B d b i k/128) := by
  change (q1TailMatrixFrame (lrM N B d) (b+6) (q1LiftRitzProgram N B d b) (q1LiftRitzPrefix N j l B d))ᴴ *
    reflectionProgramMatrix (q1TailMatrixSteps (lrM N B d) (b+6) (q1LiftRitzProgram N B d b)) *
    q1TailMatrixFrame (lrM N B d) (b+6) (q1LiftRitzProgram N B d b) (q1LiftRitzPrefix N j l B d) = _
  rw [q1_tail_matrix_corner]
  ext i k
  change q1TailMatrixSignal (lrM N B d) (b+6) (q1LiftRitzProgram N B d b) (q1LiftRitzPrefix N j l B d) i k/4 = _
  rw [lr_signal]
  ring

private theorem lr_encoded (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    (128:ℝ) • Qatlib.Concepts.Execution.WorkspaceCP.compress (q1LiftRitzMatrixFrame N j l B d b)
      (reflectionProgramMatrix (q1LiftRitzMatrixSteps N B d b)) (q1LiftRitzMatrixFrame N j l B d b) =
      q1RoundedRitzMatrix N j l B d b := by
  rw [Qatlib.Concepts.Execution.WorkspaceCP.compress,q1_lift_ritz_matrix_corner]
  ext i k
  simp
  ring

theorem q1_lift_ritz_matrix_block_encoding (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RoundedRitzMatrix N j l B d b)
      (reflectionProgramMatrix (q1LiftRitzMatrixSteps N B d b))
      (q1LiftRitzMatrixFrame N j l B d b) (q1LiftRitzMatrixFrame N j l B d b) 128 0 := by
  have ht := q1_tail_matrix_block_encoding (lrM N B d) (b+6) (q1LiftRitzProgram N B d b) (q1LiftRitzPrefix N j l B d)
  refine ⟨ht.unitary,ht.left_isometry,ht.right_isometry,by norm_num,le_rfl,?_⟩
  rw [lr_encoded,sub_self,norm_zero]

theorem q1_lift_ritz_scaled_matrix_block_encoding (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RitzMeshScale N • q1RoundedRitzMatrix N j l B d b)
      (reflectionProgramMatrix (q1LiftRitzMatrixSteps N B d b))
      (q1LiftRitzMatrixFrame N j l B d b) (q1LiftRitzMatrixFrame N j l B d b) (128*q1RitzMeshScale N) 0 := by
  have ht := q1_lift_ritz_matrix_block_encoding N j l B d b
  have hk := (q1_ritz_mesh_normalization N).1
  refine ⟨ht.unitary,ht.left_isometry,ht.right_isometry,mul_pos (by norm_num) hk,le_rfl,?_⟩
  rw [mul_comm (128:ℝ),mul_smul,lr_encoded,sub_self,norm_zero]

theorem q1_lift_ritz_approximate_matrix_block_encoding (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1RitzMeshScale N • q1SymbolRitzCorrection (q1AliasCos N j) (q1AliasCos N l))
      (reflectionProgramMatrix (q1LiftRitzMatrixSteps N B d b))
      (q1LiftRitzMatrixFrame N j l B d b) (q1LiftRitzMatrixFrame N j l B d b) (128*q1RitzMeshScale N)
      (q1RitzMeshScale N*(16/(2:ℝ)^B+15/(2:ℝ)^d+4/(2:ℝ)^b)) := by
  have ht := q1_lift_ritz_scaled_matrix_block_encoding N j l B d b
  have hk := (q1_ritz_mesh_normalization N).1
  have he := (q1_angle_retained_pipeline N j l B d b (0,0) (0,0)).2.2.2.1
  change ‖q1RoundedRitzMatrix N j l B d b-q1SymbolRitzCorrection (q1AliasCos N j) (q1AliasCos N l)‖ ≤ _ at he
  have hdiff : ‖q1RitzMeshScale N • q1SymbolRitzCorrection (q1AliasCos N j) (q1AliasCos N l)-
      q1RitzMeshScale N • q1RoundedRitzMatrix N j l B d b‖ ≤
      q1RitzMeshScale N*(16/(2:ℝ)^B+15/(2:ℝ)^d+4/(2:ℝ)^b) := by
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg hk.le,norm_sub_rev]
    exact mul_le_mul_of_nonneg_left he hk.le
  have hδ : 0 ≤ q1RitzMeshScale N*(16/(2:ℝ)^B+15/(2:ℝ)^d+4/(2:ℝ)^b) := by positivity
  simpa only [zero_add] using ht.perturb hδ hdiff

theorem q1_lift_ritz_matrix_resources (N B d b : ℕ) :
    let q := q1LiftRitzPrecision N B
    let w := q1LiftRitzScalarWidth N B
    let v := q1LiftThresholdWordWidth w q d
    let V := booleanWordBilinearQuotientWidth v b d
    let p := q1LiftRitzProgram N B d b
    let gs := q1LiftRitzMatrixSteps N B d b
    reflectionLegal gs ∧ gs.length=2*(booleanDAGSteps p.graph p.output).length+16*(b+6)^2+28*(b+6)+11 ∧
      gs.length ≤ 2400*V^2+4080*V+14520*v^2+57240*v+1320*w^2+1980*w+360*N.size+16*(b+6)^2+30*b+49451 ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      q1ComputedMeanWires p ≤ 40*V^2+68*V+242*v^2+963*v+22*w^2+37*w+8*N.size+4*b+863 ∧
      reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1ComputedMeanWires p)) ℂ := by
  let q := lrQ N B
  let w := lrW N B
  let v := q1LiftThresholdWordWidth w q d
  let V := booleanWordBilinearQuotientWidth v b d
  let p := q1LiftRitzProgram N B d b
  have ht := q1_tail_matrix_resources (lrM N B d) (b+6) p
  have hn := (q1_lift_threshold_resources N.size w q b d).1
  change p.nodes ≤ 40*V^2+68*V+242*v^2+954*v+22*w^2+33*w+6*N.size+821 at hn
  refine ⟨ht.1,ht.2.2.1,?_,ht.2.2.2.2.1,ht.2.2.2.2.2.1,?_,ht.2.2.2.2.2.2.2⟩
  · have hf := ht.2.2.2.1
    change (q1LiftRitzMatrixSteps N B d b).length ≤ 60*p.nodes+16*(b+6)^2+30*(b+6)+11 at hf
    change (q1LiftRitzMatrixSteps N B d b).length ≤
      2400*V^2+4080*V+14520*v^2+57240*v+1320*w^2+1980*w+360*N.size+16*(b+6)^2+30*b+49451
    omega
  · have hs := (q1_lift_threshold_resources N.size w q b d).2.2.2.2.2
    change q1LiftThresholdInputWidth N.size w q d+p.nodes+(b+6) ≤
      40*V^2+68*V+242*v^2+963*v+22*w^2+37*w+8*N.size+b+844 at hs
    change q1LiftThresholdInputWidth N.size w q d+p.nodes+(4*(b+6)+1) ≤
      40*V^2+68*V+242*v^2+963*v+22*w^2+37*w+8*N.size+4*b+863
    omega

end QuantumAlgorithmResearch.RitzQuantumAccess
