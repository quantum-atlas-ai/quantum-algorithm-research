import QuantumAlgorithmResearch.RitzQuantumAccess.Q1RawTableData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TableMatrix
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FormedThreshold
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGBilinearQuotient
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGBilinearQuotientData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGCoarseBranch
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGCoarseBranchData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSelectFourData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedDivisionData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGThreshold
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.BlockEncoding

/-!
# Arbitrary physical signed tables feed the actual Ritz arithmetic

The raw-bit routing preserves negative zero. The arithmetic depends on the
decoded coefficients; only the final matrix normalization uses a range bound.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1IntegerRitzCorrectionScan

private theorem rt_entry_view (n w : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) (e : Reg 4) :
    booleanTableThresholdEntry n w (booleanTableThresholdInput n w a f e) = e := by
  funext j
  have h1 : ¬22*(w+1)+2*n+j.val < 22*(w+1) := by omega
  have h2 : ¬22*(w+1)+2*n+j.val < 22*(w+1)+2*n := by omega
  simp only [booleanTableThresholdEntry,booleanTableThresholdInput,dif_neg h1,dif_neg h2,Nat.add_sub_cancel_left]
private theorem rt_row_id (i k : Fin 2 × Fin 2) :
    booleanSelectFourRow (q1FormedEntryBits i k 0) (q1FormedEntryBits i k 1) =
      (⟨2*i.1.val+i.2.val,by have := i.1.isLt; have := i.2.isLt; omega⟩ : Fin 4) := by
  rcases i with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> rfl
private theorem rt_col_id (i k : Fin 2 × Fin 2) :
    booleanSelectFourRow (q1FormedEntryBits i k 2) (q1FormedEntryBits i k 3) =
      (⟨2*k.1.val+k.2.val,by have := k.1.isLt; have := k.2.isLt; omega⟩ : Fin 4) := by
  rcases k with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> rfl

private def rtSlot (i k : Fin 2 × Fin 2) (s : Fin 16) : Fin 22 :=
  ⟨if s.val<3 then 3*(2*i.1.val+i.2.val)+s.val
    else if s.val<12 then s.val+9
    else if s.val<15 then 3*(2*k.1.val+k.2.val)+(s.val-12) else 21,by
      have hi := i.1.isLt; have hj := i.2.isLt
      have hk := k.1.isLt; have hl := k.2.isLt
      split_ifs <;> omega⟩
private theorem rt_routing (n w : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n))
    (i k : Fin 2 × Fin 2) (s : Fin 16) (t : Fin (w+1)) :
    booleanTableSelectedInput n w (booleanTableThresholdInput n w a f (q1FormedEntryBits i k))
      ⟨s.val*(w+1)+t.val,by have := s.isLt; have := t.isLt; dsimp only [booleanWordCoarseInputWidth]; nlinarith⟩ =
      a ⟨(rtSlot i k s).val*(w+1)+t.val,by have := (rtSlot i k s).isLt; have := t.isLt; nlinarith⟩ := by
  have ht := t.isLt
  have hi := i.1.isLt; have hj := i.2.isLt
  have hk := k.1.isLt; have hl := k.2.isLt
  have hri : 2*i.1.val+i.2.val ≤ 3 := by omega
  have hrk : 2*k.1.val+k.2.val ≤ 3 := by omega
  have hmi := Nat.mul_le_mul_right (3*(w+1)) hri
  have hmk := Nat.mul_le_mul_right (3*(w+1)) hrk
  unfold booleanTableSelectedInput
  simp only [rt_entry_view,rt_row_id,rt_col_id]
  by_cases hs3 : s.val < 3
  · have hj3 : s.val*(w+1)+t.val < 3*(w+1) := by
      have hm := Nat.mul_le_mul_right (w+1) (show s.val ≤ 2 by omega)
      omega
    have hx : (2*i.1.val+i.2.val)*(3*(w+1))+(s.val*(w+1)+t.val) < 22*(w+1) := by omega
    simp only [rtSlot,Fin.val_mk,if_pos hs3,dif_pos hj3]
    rw [booleanTableThresholdInput,dif_pos hx]
    congr 1
    apply Fin.ext
    dsimp only
    ring
  · have hj3 : ¬s.val*(w+1)+t.val < 3*(w+1) := by
      have hm := Nat.mul_le_mul_right (w+1) (show 3 ≤ s.val by omega)
      omega
    by_cases hs12 : s.val < 12
    · have hj12 : s.val*(w+1)+t.val < 12*(w+1) := by
        have hm := Nat.mul_le_mul_right (w+1) (show s.val ≤ 11 by omega)
        omega
      have hx : (s.val*(w+1)+t.val)+3*(3*(w+1)) < 22*(w+1) := by omega
      simp only [rtSlot,Fin.val_mk,if_neg hs3,if_pos hs12,dif_neg hj3,dif_pos hj12]
      rw [booleanTableThresholdInput,dif_pos hx]
      congr 1
      apply Fin.ext
      dsimp only
      ring
    · have hj12 : ¬s.val*(w+1)+t.val < 12*(w+1) := by
        have hm := Nat.mul_le_mul_right (w+1) (show 12 ≤ s.val by omega)
        omega
      by_cases hs15 : s.val < 15
      · have hj15 : s.val*(w+1)+t.val < 15*(w+1) := by
          have hm := Nat.mul_le_mul_right (w+1) (show s.val ≤ 14 by omega)
          omega
        have hx : (2*k.1.val+k.2.val)*(3*(w+1))+(s.val*(w+1)+t.val-12*(w+1)) < 22*(w+1) := by omega
        simp only [rtSlot,Fin.val_mk,if_neg hs3,if_neg hs12,if_pos hs15,dif_neg hj3,dif_neg hj12,dif_pos hj15]
        rw [booleanTableThresholdInput,dif_pos hx]
        congr 1
        apply Fin.ext
        dsimp only
        have hm := Nat.mul_le_mul_right (w+1) (show 12 ≤ s.val by omega)
        have hd : s.val*(w+1)+t.val-12*(w+1) = (s.val-12)*(w+1)+t.val := by
          rw [Nat.sub_mul]
          omega
        rw [hd]
        ring
      · have hs : s.val=15 := by have := s.isLt; omega
        have hj15 : ¬s.val*(w+1)+t.val < 15*(w+1) := by rw [hs]; omega
        have hj16 : s.val*(w+1)+t.val < 16*(w+1) := by rw [hs]; omega
        have hx : 21*(w+1)+(s.val*(w+1)+t.val-15*(w+1)) < 22*(w+1) := by rw [hs]; omega
        simp only [rtSlot,Fin.val_mk,if_neg hs3,if_neg hs12,if_neg hs15,dif_neg hj3,dif_neg hj12,dif_neg hj15,dif_pos hj16]
        rw [booleanTableThresholdInput,dif_pos hx]
        congr 1
        apply Fin.ext
        dsimp only
        rw [hs]
        omega


attribute [local irreducible] rtSlot booleanTableSelectedInput booleanTableThresholdInput q1FormedEntryBits
private abbrev rtX (n w : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) (i k : Fin 2 × Fin 2) :=
  booleanTableSelectedInput n w (booleanTableThresholdInput n w a f (q1FormedEntryBits i k))
private abbrev rtA (n w : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) (i k : Fin 2 × Fin 2) :=
  booleanWordCoarseCoefficients n w (rtX n w a f i k)
private def rtDecode (w : ℕ) (a : Reg (w+1)) : ℤ :=
  booleanWordSignedValue w (fun j => a j.castSucc) (a (Fin.last w))

private theorem rt_decode (n w : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n))
    (i k : Fin 2 × Fin 2) (s : Fin 16) :
    booleanWordBilinearInputValue w (rtA n w a f i k) s = q1RawTableValue w a (rtSlot i k s) := by
  have he : (fun j => rtA n w a f i k (booleanWordBilinearRaw w 0 s j)) =
      q1RawTableWord w a (rtSlot i k s) := by
    funext j
    exact rt_routing n w a f i k s j
  change rtDecode w (fun j => rtA n w a f i k (booleanWordBilinearRaw w 0 s j)) =
    rtDecode w (q1RawTableWord w a (rtSlot i k s))
  rw [he]
private theorem rt_du (n w : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) (i k : Fin 2 × Fin 2) (j : Fin 3) :
    booleanWordBilinearInputValue w (rtA n w a f i k) ⟨j.val,by have := j.isLt; omega⟩ =
      q1RawTableLift w a i j := by
  rw [rt_decode]
  simp only [rtSlot,q1RawTableLift,if_pos j.isLt]
private theorem rt_dv (n w : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) (i k : Fin 2 × Fin 2) (j : Fin 3) :
    booleanWordBilinearInputValue w (rtA n w a f i k) ⟨12+j.val,by have := j.isLt; omega⟩ =
      q1RawTableLift w a k j := by
  rw [rt_decode]
  have hj := j.isLt
  have h0 : ¬12+j.val < 3 := by omega
  have h1 : ¬12+j.val < 12 := by omega
  have h2 : 12+j.val < 15 := by omega
  simp only [rtSlot,q1RawTableLift,if_neg h0,if_neg h1,if_pos h2,Nat.add_sub_cancel_left]
private theorem rt_dW (n w : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) (i k : Fin 2 × Fin 2) (u v : Fin 3) :
    booleanWordBilinearInputValue w (rtA n w a f i k) (booleanWordBilinearMatrixSlot u v) =
      q1RawTableInverse w a u v := by
  rw [rt_decode]
  have hu := u.isLt; have hv := v.isLt
  simp (disch := omega) only [rtSlot,booleanWordBilinearMatrixSlot,q1RawTableInverse,if_neg,if_pos]
  congr 1
  apply Fin.ext
  dsimp only
  omega
private theorem rt_dK (n w : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) (i k : Fin 2 × Fin 2) :
    booleanWordBilinearInputValue w (rtA n w a f i k) 15 = q1RawTableValue w a 21 := by
  rw [rt_decode]
  apply congrArg (q1RawTableValue w a)
  apply Fin.ext
  norm_num [rtSlot]
private theorem rt_form (n w : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) (i k : Fin 2 × Fin 2) :
    booleanWordBilinearForm w (rtA n w a f i k) =
      (q1RawTableLift w a * q1RawTableInverse w a * (q1RawTableLift w a).transpose) i k := by
  simp only [booleanWordBilinearForm,rt_du,rt_dW,rt_dv,Matrix.mul_apply,Matrix.transpose_apply]
private theorem rt_quotient (n w b d : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) (i k : Fin 2 × Fin 2) :
    booleanWordBilinearQuotientValue w b d (rtA n w a f i k) =
      (q1IntegerRitzCorrectionScan (q1RawTableValue w a 21) (q1RawTableLift w a) (q1RawTableInverse w a) d b).entries i k := by
  have hc := q1_integer_ritz_correction_value (q1RawTableValue w a 21) (q1RawTableLift w a) (q1RawTableInverse w a) d b
  dsimp only at hc
  rw [boolean_word_bilinear_quotient_value,rt_dK,rt_form,hc.2,hc.1,Int.natCast_natAbs,
    abs_of_nonneg (mul_nonneg (by positivity) (mul_self_nonneg _))]
private theorem rt_frequency (n w : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) (i k : Fin 2 × Fin 2) :
    booleanWordCoarseFrequency n w (rtX n w a f i k) = f := by
  funext j
  have hj := j.isLt
  have h1 : ¬16*(w+1)+j.val < 3*(w+1) := by omega
  have h2 : ¬16*(w+1)+j.val < 12*(w+1) := by omega
  have h3 : ¬16*(w+1)+j.val < 15*(w+1) := by omega
  have h4 : ¬16*(w+1)+j.val < 16*(w+1) := by omega
  simp only [booleanWordCoarseFrequency,rtX,booleanTableSelectedInput,dif_neg h1,dif_neg h2,dif_neg h3,dif_neg h4]
  have ht : ¬22*(w+1)+(16*(w+1)+j.val-16*(w+1)) < 22*(w+1) := by omega
  have hf : 22*(w+1)+(16*(w+1)+j.val-16*(w+1)) < 22*(w+1)+2*n := by omega
  rw [booleanTableThresholdInput,dif_neg ht,dif_pos hf]
  congr 1
  apply Fin.ext
  dsimp only
  omega
private theorem rt_entry (n w : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) (i k : Fin 2 × Fin 2) :
    booleanWordCoarseEntry n w (rtX n w a f i k) = q1FormedEntryBits i k := by
  funext j
  have hj := j.isLt
  have h1 : ¬16*(w+1)+2*n+j.val < 3*(w+1) := by omega
  have h2 : ¬16*(w+1)+2*n+j.val < 12*(w+1) := by omega
  have h3 : ¬16*(w+1)+2*n+j.val < 15*(w+1) := by omega
  have h4 : ¬16*(w+1)+2*n+j.val < 16*(w+1) := by omega
  simp only [booleanWordCoarseEntry,rtX,booleanTableSelectedInput,dif_neg h1,dif_neg h2,dif_neg h3,dif_neg h4]
  have ht : ¬22*(w+1)+(16*(w+1)+2*n+j.val-16*(w+1)) < 22*(w+1) := by omega
  have hf : ¬22*(w+1)+(16*(w+1)+2*n+j.val-16*(w+1)) < 22*(w+1)+2*n := by omega
  rw [booleanTableThresholdInput,dif_neg ht,dif_neg hf]
  congr 1
  apply Fin.ext
  dsimp only
  omega
private theorem rt_zero (b : ℕ) (i k : Fin 2 × Fin 2) :
    (if booleanZeroDetailMask (q1FormedEntryBits i k) then (2:ℤ)^b else 0) /
      (booleanZeroDetailDivisor (q1FormedEntryBits i k) : ℤ) = (q1IntegerZeroGreenScan b).entries i k := by
  have h := q1_zero_detail_circuit_value (b+5) b (by omega) (by omega) i k
  rw [boolean_zero_detail_value] at h
  exact h

theorem q1_raw_table_coarse_value (n w b d : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) (i k : Fin 2 × Fin 2) :
    booleanWordCoarseValue n w b d (booleanTableSelectedInput n w
      (booleanTableThresholdInput n w a f (q1FormedEntryBits i k))) = q1RawTableCorrection n w b d a f i k := by
  rw [boolean_word_coarse_value,rt_frequency,rt_entry,q1RawTableCorrection]
  by_cases hf : booleanWordLSBValue (2*n) f=0
  · simp only [if_pos hf]
    exact rt_zero b i k
  · simp only [if_neg hf]
    exact rt_quotient n w b d a f i k

theorem q1_raw_table_threshold_word (n w b d : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) (i k : Fin 2 × Fin 2) :
    booleanTableThresholdResult n w b d (booleanTableThresholdInput n w a f (q1FormedEntryBits i k)) =
      q1RawTableThresholdWord b (q1RawTableCorrection n w b d a f i k) := by
  rw [boolean_table_threshold_value]
  apply (bitVecEquiv (b+6)).injective
  apply Fin.ext
  rw [boolean_word_threshold_value,q1_raw_table_coarse_value]
  simp only [q1RawTableThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]

private theorem rt_signal (n w b d : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) (i k : Fin 2 × Fin 2)
    (hz : -(18*(2:ℤ)^b) ≤ q1RawTableCorrection n w b d a f i k ∧
      q1RawTableCorrection n w b d a f i k ≤ 18*(2:ℤ)^b) :
    q1TableEntrySignal n w b d a f i k = (((q1RawTableCorrection n w b d a f i k : ℝ)/(32*(2:ℝ)^b) : ℝ) : ℂ) := by
  have hb : -(18*(2:ℤ)^b) ≤ booleanWordCoarseValue n w b d (rtX n w a f i k) ∧
      booleanWordCoarseValue n w b d (rtX n w a f i k) ≤ 18*(2:ℤ)^b := by
    rw [q1_raw_table_coarse_value]; exact hz
  unfold q1TableEntrySignal
  rw [boolean_table_threshold_value,q1_formed_threshold_word _ _ _ _ _ hb,q1_raw_table_coarse_value,
    (q1_signed_threshold_mean b _ hz).1]

theorem q1_raw_table_matrix_corner (n w b d : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n))
    (hz : ∀ i k, -(18*(2:ℤ)^b) ≤ q1RawTableCorrection n w b d a f i k ∧
      q1RawTableCorrection n w b d a f i k ≤ 18*(2:ℤ)^b) :
    (q1TableMatrixFrame n w b d a f)ᴴ * reflectionProgramMatrix (q1TableMatrixSteps n w b d) *
      q1TableMatrixFrame n w b d a f =
      (fun i k => (((q1RawTableCorrection n w b d a f i k : ℝ)/(128*(2:ℝ)^b) : ℝ) : ℂ)) := by
  rw [q1_table_matrix_corner]
  ext i k
  change q1TableEntrySignal n w b d a f i k/4 = _
  rw [rt_signal n w b d a f i k (hz i k)]
  push_cast
  ring

theorem q1_raw_table_matrix_block_encoding (n w b d : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n))
    (hz : ∀ i k, -(18*(2:ℤ)^b) ≤ q1RawTableCorrection n w b d a f i k ∧
      q1RawTableCorrection n w b d a f i k ≤ 18*(2:ℤ)^b) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (fun i k => (((q1RawTableCorrection n w b d a f i k : ℝ)/(2:ℝ)^b : ℝ) : ℂ))
      (reflectionProgramMatrix (q1TableMatrixSteps n w b d))
      (q1TableMatrixFrame n w b d a f) (q1TableMatrixFrame n w b d a f) 128 0 := by
  have ht := q1_table_matrix_block_encoding n w b d a f
  refine ⟨ht.unitary,ht.left_isometry,ht.right_isometry,by norm_num,le_rfl,?_⟩
  have he : (128:ℝ) • Qatlib.Concepts.Execution.WorkspaceCP.compress (q1TableMatrixFrame n w b d a f)
      (reflectionProgramMatrix (q1TableMatrixSteps n w b d)) (q1TableMatrixFrame n w b d a f) =
      (fun i k => (((q1RawTableCorrection n w b d a f i k : ℝ)/(2:ℝ)^b : ℝ) : ℂ)) := by
    rw [Qatlib.Concepts.Execution.WorkspaceCP.compress,q1_raw_table_matrix_corner n w b d a f hz]
    ext i k
    simp
    ring
  rw [he,sub_self,norm_zero]

end QuantumAlgorithmResearch.RitzQuantumAccess
