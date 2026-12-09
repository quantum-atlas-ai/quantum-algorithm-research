import QuantumAlgorithmResearch.RitzQuantumAccess.Q1AllFormedQuotientData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FormedQuotient
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGCoarseBranch
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdder
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGBilinearQuotientData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGCoarseBranchData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# Real-label all-frequency Ritz forming

The actual frequency zero flag is connected to no-wrap labels; entry bits select
the original 12/24 detail values. The same graph covers both coarse branches.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Classical BigOperators
set_option autoImplicit false
private theorem all_coeff_view (n w : ℕ) (a : Reg (16*(w+1))) (f : Reg (2*n)) (e : Reg 4) :
    booleanWordCoarseCoefficients n w (booleanWordCoarseInput n w a f e) = a := by
  funext j
  simp only [booleanWordCoarseCoefficients,booleanWordCoarseInput,dif_pos j.isLt]
private theorem all_freq_view (n w : ℕ) (a : Reg (16*(w+1))) (f : Reg (2*n)) (e : Reg 4) :
    booleanWordCoarseFrequency n w (booleanWordCoarseInput n w a f e) = f := by
  funext j
  have h0 : ¬16*(w+1)+j.val < 16*(w+1) := by omega
  have h1 : 16*(w+1)+j.val < 16*(w+1)+2*n := by have := j.isLt; omega
  simp only [booleanWordCoarseFrequency,booleanWordCoarseInput,dif_neg h0,dif_pos h1,Nat.add_sub_cancel_left]
private theorem all_entry_view (n w : ℕ) (a : Reg (16*(w+1))) (f : Reg (2*n)) (e : Reg 4) :
    booleanWordCoarseEntry n w (booleanWordCoarseInput n w a f e) = e := by
  funext j
  have h0 : ¬16*(w+1)+2*n+j.val < 16*(w+1) := by omega
  have h1 : ¬16*(w+1)+2*n+j.val < 16*(w+1)+2*n := by omega
  simp only [booleanWordCoarseEntry,booleanWordCoarseInput,dif_neg h0,dif_neg h1,Nat.add_sub_cancel_left]

private theorem all_word_zero_iff (w : ℕ) (a : Reg w) :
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
private theorem all_pair_zero_iff (n : ℕ) (a b : Reg n) :
    booleanWordLSBValue (2*n) (booleanWordAdderInput n a b) = 0 ↔
      booleanWordLSBValue n a = 0 ∧ booleanWordLSBValue n b = 0 := by
  rw [all_word_zero_iff,all_word_zero_iff,all_word_zero_iff]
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
private theorem all_frequency_zero_iff (N : ℕ) [NeZero N] (j l : Fin N) :
    booleanWordLSBValue (2*N.size)
      (booleanWordAdderInput N.size (booleanWordEncode N.size j.val) (booleanWordEncode N.size l.val)) = 0 ↔
      (j,l)=(0,0) := by
  rw [all_pair_zero_iff,boolean_word_encode_exact N.size j.val (Nat.size_le_size (Nat.le_of_lt j.isLt)),
    boolean_word_encode_exact N.size l.val (Nat.size_le_size (Nat.le_of_lt l.isLt))]
  simp only [Prod.mk.injEq,Fin.ext_iff,Fin.val_zero]

theorem q1_zero_detail_circuit_value (V b : ℕ) (hb : b < V) (hV : 5 ≤ V)
    (i k : Fin 2 × Fin 2) :
    booleanZeroDetailValue V b hb hV (q1FormedEntryBits i k) = (q1IntegerZeroGreenScan b).entries i k := by
  rw [boolean_zero_detail_value]
  rcases i with ⟨i₀,i₁⟩
  rcases k with ⟨k₀,k₁⟩
  fin_cases i₀ <;> fin_cases i₁ <;> fin_cases k₀ <;> fin_cases k₁ <;>
    norm_num [q1FormedEntryBits,booleanZeroDetailMask,booleanZeroDetailDivisor,
      q1IntegerZeroGreenScan,gaussianScanNatCast,gaussian_scan_pow2_value,gaussian_scan_int_div_value]

private theorem all_zero_formula (b : ℕ) (i k : Fin 2 × Fin 2) :
    (if booleanZeroDetailMask (q1FormedEntryBits i k) then (2 : ℤ)^b else 0) /
      (booleanZeroDetailDivisor (q1FormedEntryBits i k) : ℤ) = (q1IntegerZeroGreenScan b).entries i k := by
  have h := q1_zero_detail_circuit_value (b+5) b (by omega) (by omega) i k
  rw [boolean_zero_detail_value] at h
  exact h

theorem q1_all_formed_coarse_flag (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ)
    (i k : Fin 2 × Fin 2) :
    q1AllFormedCoarseFlag N j l B d b i k = decide ((j,l)=(0,0)) := by
  rw [q1AllFormedCoarseFlag,boolean_word_coarse_flag]
  dsimp only [q1AllFormedQuotientInput]
  simp only [all_freq_view]
  by_cases h : (j,l)=(0,0)
  · have hf := (all_frequency_zero_iff N j l).mpr h
    simp [hf,h]
  · have hf := (all_frequency_zero_iff N j l).not.mpr h
    simp [hf,h]

theorem q1_all_retained_formed_quotient_kernel (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    let w := q1AngleFormingWidth N B d
    let V := booleanWordBilinearQuotientWidth w b d
    let p := booleanWordCoarseProgram N.size w b d
    let gs := booleanDAGSteps p.graph p.output
    q1AllFormedQuotientKernel N j l B d b i k =
      (q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k ∧
      reflectionLegal gs ∧
      gs.length ≤ 1200*V^2+1111*V+7260*w^2+27000*w+180*N.size+20223 ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) = gs.length ∧
      booleanWordCoarseInputWidth N.size w+p.nodes+(V+3) ≤
        40*V^2+38*V+242*w^2+916*w+8*N.size+697
 := by
  have hr := boolean_word_coarse_resources N.size (q1AngleFormingWidth N B d) b d
  refine ⟨?_,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2⟩
  rw [q1AllFormedQuotientKernel,boolean_word_coarse_value]
  dsimp only [q1AllFormedQuotientInput]
  simp only [all_freq_view,all_entry_view,all_coeff_view]
  by_cases h : (j,l)=(0,0)
  · rw [if_pos ((all_frequency_zero_iff N j l).mpr h),q1AngleRetainedAllRitzCorrectionScan,if_pos h]
    exact all_zero_formula b i k
  · rw [if_neg ((all_frequency_zero_iff N j l).not.mpr h),q1AngleRetainedAllRitzCorrectionScan,if_neg h]
    exact (q1_angle_retained_formed_quotient_kernel N j l h B d b i k).1

end QuantumAlgorithmResearch.RitzQuantumAccess
