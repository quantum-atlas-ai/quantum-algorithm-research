import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TableThresholdData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FormedThreshold
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComputedMean
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGTableThreshold
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGBilinearQuotientData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGCoarseBranchData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSelectFourData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# Real Ritz threshold and physical mean from one complete initial table

The initial table is independent of the entry labels. The proved bit routing
identifies the actual selected inputs without another numeric encoding step.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] q1AngleRetainedAllRitzCorrectionScan q1AngleAllRitzCorrectionScan

private def tableWord (w : ℕ) (z : ℤ) : Reg (w+1) :=
  Fin.snoc (booleanWordEncode w z.natAbs) (decide (z<0))
private theorem table_at (w : ℕ) (K : ℤ) (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ)
    (W : Matrix (Fin 3) (Fin 3) ℤ) (s : Fin 22) (t : Fin (w+1)) :
    q1FormingTableInput w K L W ⟨s.val*(w+1)+t.val,by have := s.isLt; have := t.isLt; nlinarith⟩ =
      tableWord w (q1FormingTableCoefficients K L W s) t := by
  have hd : (s.val*(w+1)+t.val)/(w+1) = s.val := by
    rw [Nat.mul_comm s.val (w+1),Nat.mul_add_div (by omega),Nat.div_eq_of_lt t.isLt,add_zero]
  have hm : (s.val*(w+1)+t.val)%(w+1) = t.val := by
    simp only [Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_eq_of_lt t.isLt]
  simp only [q1FormingTableInput,hd,hm]
  rfl
private theorem formed_at (w : ℕ) (K : ℤ) (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ)
    (W : Matrix (Fin 3) (Fin 3) ℤ) (i k : Fin 2 × Fin 2) (s : Fin 16) (t : Fin (w+1)) :
    q1FormedQuotientInput w K L W i k ⟨s.val*(w+1)+t.val,by have := s.isLt; have := t.isLt; nlinarith⟩ =
      tableWord w (q1FormingCoefficients K L W i k s) t := by
  have hd : (s.val*(w+1)+t.val)/(w+1) = s.val := by
    rw [Nat.mul_comm s.val (w+1),Nat.mul_add_div (by omega),Nat.div_eq_of_lt t.isLt,add_zero]
  have hm : (s.val*(w+1)+t.val)%(w+1) = t.val := by
    simp only [Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_eq_of_lt t.isLt]
  simp only [q1FormedQuotientInput,booleanWordBilinearInput,hd,hm]
  rfl
private theorem table_entry_view (n w : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) (e : Reg 4) :
    booleanTableThresholdEntry n w (booleanTableThresholdInput n w a f e) = e := by
  funext j
  have h1 : ¬22*(w+1)+2*n+j.val < 22*(w+1) := by omega
  have h2 : ¬22*(w+1)+2*n+j.val < 22*(w+1)+2*n := by omega
  simp only [booleanTableThresholdEntry,booleanTableThresholdInput,dif_neg h1,dif_neg h2,Nat.add_sub_cancel_left]
private theorem table_row_id (i k : Fin 2 × Fin 2) :
    booleanSelectFourRow (q1FormedEntryBits i k 0) (q1FormedEntryBits i k 1) =
      (⟨2*i.1.val+i.2.val,by have := i.1.isLt; have := i.2.isLt; omega⟩ : Fin 4) := by
  rcases i with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> rfl
private theorem table_col_id (i k : Fin 2 × Fin 2) :
    booleanSelectFourRow (q1FormedEntryBits i k 2) (q1FormedEntryBits i k 3) =
      (⟨2*k.1.val+k.2.val,by have := k.1.isLt; have := k.2.isLt; omega⟩ : Fin 4) := by
  rcases k with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> rfl

private theorem table_rows (K : ℤ) (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ)
    (W : Matrix (Fin 3) (Fin 3) ℤ) (i : Fin 2 × Fin 2) (c : Fin 3) :
    q1FormingTableCoefficients K L W
      ⟨3*(2*i.1.val+i.2.val)+c.val,by have := i.1.isLt; have := i.2.isLt; have := c.isLt; omega⟩ = L i c := by
  rcases i with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl


private def tableSlot (i k : Fin 2 × Fin 2) (s : Fin 16) : Fin 22 :=
  ⟨if s.val<3 then 3*(2*i.1.val+i.2.val)+s.val
    else if s.val<12 then s.val+9
    else if s.val<15 then 3*(2*k.1.val+k.2.val)+(s.val-12) else 21,by
      have hi := i.1.isLt; have hj := i.2.isLt
      have hk := k.1.isLt; have hl := k.2.isLt
      split_ifs <;> omega⟩
private theorem table_coeff (K : ℤ) (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ)
    (W : Matrix (Fin 3) (Fin 3) ℤ) (i k : Fin 2 × Fin 2) (s : Fin 16) :
    q1FormingTableCoefficients K L W (tableSlot i k s) = q1FormingCoefficients K L W i k s := by
  fin_cases s
  · exact table_rows K L W i 0
  · exact table_rows K L W i 1
  · exact table_rows K L W i 2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact table_rows K L W k 0
  · exact table_rows K L W k 1
  · exact table_rows K L W k 2
  · rfl

attribute [local irreducible] tableSlot booleanTableSelectedInput booleanTableThresholdInput
  booleanWordCoarseInput q1FormedEntryBits

private theorem table_routing (n w : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n))
    (i k : Fin 2 × Fin 2) (s : Fin 16) (t : Fin (w+1)) :
    booleanTableSelectedInput n w (booleanTableThresholdInput n w a f (q1FormedEntryBits i k))
      ⟨s.val*(w+1)+t.val,by have := s.isLt; have := t.isLt; dsimp only [booleanWordCoarseInputWidth]; nlinarith⟩ =
      a ⟨(tableSlot i k s).val*(w+1)+t.val,by have := (tableSlot i k s).isLt; have := t.isLt; nlinarith⟩ := by
  have ht := t.isLt
  have hi := i.1.isLt; have hj := i.2.isLt
  have hk := k.1.isLt; have hl := k.2.isLt
  have hri : 2*i.1.val+i.2.val ≤ 3 := by omega
  have hrk : 2*k.1.val+k.2.val ≤ 3 := by omega
  have hmi := Nat.mul_le_mul_right (3*(w+1)) hri
  have hmk := Nat.mul_le_mul_right (3*(w+1)) hrk
  unfold booleanTableSelectedInput
  simp only [table_entry_view,table_row_id,table_col_id]
  by_cases hs3 : s.val < 3
  · have hj3 : s.val*(w+1)+t.val < 3*(w+1) := by
      have hm := Nat.mul_le_mul_right (w+1) (show s.val ≤ 2 by omega)
      omega
    have hx : (2*i.1.val+i.2.val)*(3*(w+1))+(s.val*(w+1)+t.val) < 22*(w+1) := by omega
    simp only [tableSlot,Fin.val_mk,if_pos hs3,dif_pos hj3]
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
      simp only [tableSlot,Fin.val_mk,if_neg hs3,if_pos hs12,dif_neg hj3,dif_pos hj12]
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
        simp only [tableSlot,Fin.val_mk,if_neg hs3,if_neg hs12,if_pos hs15,dif_neg hj3,dif_neg hj12,dif_pos hj15]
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
        simp only [tableSlot,Fin.val_mk,if_neg hs3,if_neg hs12,if_neg hs15,dif_neg hj3,dif_neg hj12,dif_neg hj15,dif_pos hj16]
        rw [booleanTableThresholdInput,dif_pos hx]
        congr 1
        apply Fin.ext
        dsimp only
        rw [hs]
        omega

private theorem selected_at (n w : ℕ) (K : ℤ) (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ)
    (W : Matrix (Fin 3) (Fin 3) ℤ) (f : Reg (2*n)) (i k : Fin 2 × Fin 2)
    (s : Fin 16) (t : Fin (w+1)) :
    booleanTableSelectedInput n w (booleanTableThresholdInput n w (q1FormingTableInput w K L W) f (q1FormedEntryBits i k))
      ⟨s.val*(w+1)+t.val,by have := s.isLt; have := t.isLt; dsimp only [booleanWordCoarseInputWidth]; nlinarith⟩ =
      tableWord w (q1FormingCoefficients K L W i k s) t := by
  rw [table_routing,table_at,table_coeff]


private theorem selected_tail (n w : ℕ) (a : Reg (22*(w+1))) (g : Reg (16*(w+1)))
    (f : Reg (2*n)) (e : Reg 4) (j : Fin (booleanWordCoarseInputWidth n w))
    (hj : ¬j.val < 16*(w+1)) :
    booleanTableSelectedInput n w (booleanTableThresholdInput n w a f e) j =
      booleanWordCoarseInput n w g f e j := by
  have h1 : ¬j.val < 3*(w+1) := by omega
  have h2 : ¬j.val < 12*(w+1) := by omega
  have h3 : ¬j.val < 15*(w+1) := by omega
  unfold booleanTableSelectedInput
  rw [dif_neg h1,dif_neg h2,dif_neg h3,dif_neg hj]
  simp (disch := omega) only [booleanTableThresholdInput,booleanWordCoarseInput,dif_neg hj]
  split_ifs <;> first | rfl | omega | (congr 1; apply Fin.ext; dsimp only; omega)

theorem q1_table_selected_input (n w : ℕ) (K : ℤ)
    (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ) (W : Matrix (Fin 3) (Fin 3) ℤ)
    (f : Reg (2*n)) (i k : Fin 2 × Fin 2) :
    booleanTableSelectedInput n w (booleanTableThresholdInput n w
      (q1FormingTableInput w K L W) f (q1FormedEntryBits i k)) =
      booleanWordCoarseInput n w (q1FormedQuotientInput w K L W i k) f (q1FormedEntryBits i k) := by
  funext j
  by_cases hj : j.val < 16*(w+1)
  · let s : Fin 16 := ⟨j.val/(w+1),(Nat.div_lt_iff_lt_mul (by omega)).mpr hj⟩
    let t : Fin (w+1) := ⟨j.val%(w+1),Nat.mod_lt _ (by omega)⟩
    have hc : s.val*(w+1)+t.val < 16*(w+1) := by have := s.isLt; have := t.isLt; nlinarith
    have he : (⟨s.val*(w+1)+t.val,by dsimp only [booleanWordCoarseInputWidth]; omega⟩ :
        Fin (booleanWordCoarseInputWidth n w)) = j := by
      apply Fin.ext
      simpa only [s,t,Nat.mul_comm] using Nat.div_add_mod j.val (w+1)
    have hl := selected_at n w K L W f i k s t
    have hr : booleanWordCoarseInput n w (q1FormedQuotientInput w K L W i k) f (q1FormedEntryBits i k)
        ⟨s.val*(w+1)+t.val,by dsimp only [booleanWordCoarseInputWidth]; omega⟩ =
        tableWord w (q1FormingCoefficients K L W i k s) t := by
      rw [booleanWordCoarseInput,dif_pos hc,formed_at]
    simpa only [he] using hl.trans hr.symm
  · exact selected_tail n w _ _ f _ j hj

private theorem all_table_word_eq (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    q1AllTableThresholdWord N j l B d b i k = q1AllFormedThresholdWord N j l B d b i k := by
  rw [q1AllTableThresholdWord,boolean_table_threshold_value]
  have he : booleanTableSelectedInput N.size (q1AngleFormingWidth N B d)
      (q1AllTableThresholdInput N j l B d i k) = q1AllFormedQuotientInput N j l B d i k := by
    simp only [q1AllTableThresholdInput,q1AllFormedQuotientInput,q1_table_selected_input]
  rw [he]
  rfl

theorem q1_all_table_threshold_word (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    q1AllTableThresholdWord N j l B d b i k =
      q1SignedThresholdWord b ((q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k) := by
  rw [all_table_word_eq,q1_all_retained_threshold_word]

theorem q1_all_table_computed_mean (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    let p := booleanTableThresholdProgram N.size (q1AngleFormingWidth N B d) b d
    let x := q1AllTableThresholdInput N j l B d i k
    ((q1ComputedMeanFrame p)ᴴ * reflectionProgramMatrix (q1ComputedMeanSteps p) * q1ComputedMeanFrame p) x x =
      ((((q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k : ℝ)/(32*(2:ℝ)^b) : ℝ) : ℂ) := by
  dsimp only
  rw [q1_computed_mean_corner,Matrix.diagonal_apply,if_pos rfl]
  have hv := (q1_all_retained_threshold_kernel N j l B d b i k).1
  change (q1ComparisonValue (b+6) (q1AllTableThresholdWord N j l B d b i k) : ℂ) = _
  rw [all_table_word_eq,hv]

theorem q1_all_table_computed_mean_resources (N B d b : ℕ) :
    let w := q1AngleFormingWidth N B d
    let V := booleanWordBilinearQuotientWidth w b d
    let p := booleanTableThresholdProgram N.size w b d
    let gs := q1ComputedMeanSteps p
    reflectionLegal gs ∧
      gs.length ≤ 2400*V^2+4080*V+14520*w^2+57240*w+360*N.size+16*(b+6)^2+30*b+48361 ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) = gs.length ∧
      q1ComputedMeanWires p ≤ 40*V^2+68*V+242*w^2+976*w+8*N.size+4*b+854 ∧
      reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1ComputedMeanWires p)) ℂ ∧
      Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1ComputedMeanFrame p) := by
  let w := q1AngleFormingWidth N B d
  let V := booleanWordBilinearQuotientWidth w b d
  let p := booleanTableThresholdProgram N.size w b d
  have ht := boolean_table_threshold_resources N.size w b d
  have hg := q1_computed_mean_resources _ _ p
  refine ⟨hg.1,?_,hg.2.2.2.1,hg.2.2.2.2.1,?_,hg.2.2.2.2.2,q1_computed_mean_frame_isometry _ _ p⟩
  · change (q1ComputedMeanSteps p).length ≤
      2400*V^2+4080*V+14520*w^2+57240*w+360*N.size+16*(b+6)^2+30*b+48361
    have hf := ht.2.2.1
    change (booleanDAGSteps p.graph p.output).length ≤
      1200*V^2+2040*V+7260*w^2+28620*w+180*N.size+b+24096 at hf
    rw [hg.2.1]
    omega
  · have hw := ht.2.2.2.2.2
    change booleanTableThresholdInputWidth N.size w+p.nodes+(b+6) ≤
      40*V^2+68*V+242*w^2+976*w+8*N.size+b+835 at hw
    change booleanTableThresholdInputWidth N.size w+p.nodes+(4*(b+6)+1) ≤
      40*V^2+68*V+242*w^2+976*w+8*N.size+4*b+854
    omega

end QuantumAlgorithmResearch.RitzQuantumAccess
