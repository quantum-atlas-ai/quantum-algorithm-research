import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TableMatrixData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1EntryMatrix
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TableThreshold
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGBilinearQuotientData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContext
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.BlockEncoding

/-!
# Actual matrix access for the supplied complete coefficient table

The diagonal-entry premise is discharged from the existing real raw-input
circuit. The same physical program then supplies a four-by-four block.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] booleanTableThresholdProgram

private abbrev tmP (n w b d : ℕ) := booleanTableThresholdProgram n w b d
private abbrev tmE (n w b d : ℕ) := q1TableMatrixLabelInject n w b d
private def tmX (n w : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n))
    (j : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : Reg (booleanTableThresholdInputWidth n w) :=
  booleanTableThresholdInput n w a f (q1FormedEntryBits j.1 j.2)

private theorem tm_at (n w b d : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n))
    (i k : Fin 2 × Fin 2) (j : Fin 4) :
    q1ComputedMeanInput (tmP n w b d) (booleanTableThresholdInput n w a f (q1FormedEntryBits i k))
      ((tmE n w b d) j) = q1FormedEntryBits i k j := by
  change (if hj : 22*(w+1)+2*n+j.val < booleanTableThresholdInputWidth n w then
    booleanTableThresholdInput n w a f (q1FormedEntryBits i k) ⟨22*(w+1)+2*n+j.val,hj⟩ else false) = _
  have hj := j.isLt
  have hn : ¬22*(w+1)+2*n+j.val < 22*(w+1) := by omega
  simp (disch := omega) [booleanTableThresholdInput,booleanTableThresholdInputWidth,hn]

private theorem tm_input (n w b d : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) (i k : Fin 2 × Fin 2) :
    q1EntryLabelInput (tmE n w b d) (q1TableMatrixBackground n w b d a f) i k =
      q1ComputedMeanInput (tmP n w b d) (booleanTableThresholdInput n w a f (q1FormedEntryBits i k)) := by
  funext j
  by_cases hj : ∃ t, (tmE n w b d) t=j
  · obtain ⟨t,rfl⟩ := hj
    rw [q1EntryLabelInput,(wire_context_extend _ _ _ _).1,tm_at]
  · rw [q1EntryLabelInput,(wire_context_extend _ _ _ _).2.1 _ j hj]
    by_cases hm : j.val < booleanTableThresholdInputWidth n w
    · have hb : j.val < 22*(w+1)+2*n := by
        by_contra hn
        let t : Fin 4 := ⟨j.val-(22*(w+1)+2*n),by dsimp only [booleanTableThresholdInputWidth] at hm; omega⟩
        apply hj
        refine ⟨t,?_⟩
        apply Fin.ext
        change 22*(w+1)+2*n+(j.val-(22*(w+1)+2*n)) = j.val
        omega
      simp (disch := omega) [q1TableMatrixBackground,q1ComputedMeanInput,booleanTableThresholdInput,hm,hb]
    · simp [q1TableMatrixBackground,q1ComputedMeanInput,hm]
private theorem tm_inj (n w b d : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) :
    Function.Injective (tmX n w a f) := by
  intro j k h
  apply @q1_entry_label_input_injective (q1ComputedMeanWires (tmP n w b d)) (tmE n w b d)
    (q1TableMatrixBackground n w b d a f) j k
  simp only [tm_input]
  exact congrArg (q1ComputedMeanInput (tmP n w b d)) h

theorem q1_table_entry_corner (n w b d : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) :
    let p := booleanTableThresholdProgram n w b d
    let e := q1TableMatrixLabelInject n w b d
    let s := q1TableMatrixBackground n w b d a f
    (q1EntryLabelFrame e s)ᴴ * reflectionProgramMatrix (q1ComputedMeanSteps p) * q1EntryLabelFrame e s =
      Matrix.diagonal (fun j => q1TableEntrySignal n w b d a f j.1 j.2) := by
  dsimp only
  ext j k
  have hr := congrFun (congrFun (q1_computed_mean_corner _ _ (tmP n w b d)) (tmX n w a f j)) (tmX n w a f k)
  simp only [Matrix.diagonal_apply,(tm_inj n w b d a f).eq_iff] at hr
  have hword (x : Reg (booleanTableThresholdInputWidth n w)) :
      q1ComputedMeanWord (tmP n w b d) x = booleanTableThresholdResult n w b d x := by
    rfl
  simp only [hword] at hr
  simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,q1EntryLabelFrame,tm_input,q1ComputedMeanFrame,
    Matrix.diagonal_apply,q1TableEntrySignal,tmX,tmP] using hr

theorem q1_table_matrix_corner (n w b d : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) :
    (q1TableMatrixFrame n w b d a f)ᴴ * reflectionProgramMatrix (q1TableMatrixSteps n w b d) *
      q1TableMatrixFrame n w b d a f = (fun i k => q1TableEntrySignal n w b d a f i k/4) :=
  q1_entry_matrix_corner _ _ _ _ _ (q1_table_entry_corner n w b d a f)

theorem q1_table_matrix_resources (n w b d : ℕ) :
    let V := booleanWordBilinearQuotientWidth w b d
    let p := booleanTableThresholdProgram n w b d
    let gs := q1TableMatrixSteps n w b d
    reflectionLegal gs ∧ gs.length=(q1ComputedMeanSteps p).length+10 ∧
      gs.length ≤ 2400*V^2+4080*V+14520*w^2+57240*w+360*n+16*(b+6)^2+30*b+48371 ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      q1ComputedMeanWires p ≤ 40*V^2+68*V+242*w^2+976*w+8*n+4*b+854 ∧
      reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1ComputedMeanWires p)) ℂ := by
  let V := booleanWordBilinearQuotientWidth w b d
  let p := tmP n w b d
  have ht := boolean_table_threshold_resources n w b d
  have hg := q1_computed_mean_resources _ _ p
  have hw := q1_entry_matrix_resources _ (tmE n w b d) (q1ComputedMeanSteps p) hg.1
  refine ⟨hw.1,hw.2.1,?_,hw.2.2.1,hw.2.2.2.1,?_,hw.2.2.2.2⟩
  · change (q1EntryMatrixSteps (tmE n w b d) (q1ComputedMeanSteps p)).length ≤
      2400*V^2+4080*V+14520*w^2+57240*w+360*n+16*(b+6)^2+30*b+48371
    have hf := ht.2.2.1
    change (booleanDAGSteps p.graph p.output).length ≤
      1200*V^2+2040*V+7260*w^2+28620*w+180*n+b+24096 at hf
    rw [hw.2.1,hg.2.1]
    omega
  · have hs := ht.2.2.2.2.2
    change booleanTableThresholdInputWidth n w+p.nodes+(b+6) ≤
      40*V^2+68*V+242*w^2+976*w+8*n+b+835 at hs
    change booleanTableThresholdInputWidth n w+p.nodes+(4*(b+6)+1) ≤
      40*V^2+68*V+242*w^2+976*w+8*n+4*b+854
    omega

theorem q1_table_matrix_block_encoding (n w b d : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1TableEntrySignal n w b d a f)
      (reflectionProgramMatrix (q1TableMatrixSteps n w b d))
      (q1TableMatrixFrame n w b d a f) (q1TableMatrixFrame n w b d a f) 4 0 := by
  have hr := q1_table_matrix_resources n w b d
  have hi := (q1_entry_frames_isometry _ (tmE n w b d) (q1TableMatrixBackground n w b d a f)).2
  have hc := q1_table_matrix_corner n w b d a f
  refine ⟨hr.2.2.2.2.2.2,hi,hi,by norm_num,le_rfl,?_⟩
  have he : (4:ℝ) • Qatlib.Concepts.Execution.WorkspaceCP.compress (q1TableMatrixFrame n w b d a f)
      (reflectionProgramMatrix (q1TableMatrixSteps n w b d)) (q1TableMatrixFrame n w b d a f) =
      q1TableEntrySignal n w b d a f := by
    rw [Qatlib.Concepts.Execution.WorkspaceCP.compress,hc]
    ext i k
    simp
    ring
  rw [he,sub_self,norm_zero]

end QuantumAlgorithmResearch.RitzQuantumAccess
