import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassAmplitudeAccessData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassAmplitude
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComputedMean
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncoding
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.BlockEncoding

namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1MassAmplitudeProgram q1MassAmplitudeRootProgram
  q1MassAmplitudeNumeratorProgram q1NodalGreenEntryPrefix q1CosWordProgram

private theorem ma_word_resources_core (N p : ℕ) :
    reflectionLegal (q1MassAmplitudeAccessSteps N p) ∧
    QueryCount (reflectionCompile (q1MassAmplitudeAccessSteps N p))=0 ∧
    GateCount (reflectionCompile (q1MassAmplitudeAccessSteps N p))=
      (q1MassAmplitudeAccessSteps N p).length ∧
    (q1MassAmplitudeAccessSteps N p).length ≤
      60*(q1MassAmplitudeProgram N p).nodes+16*(q1MassAmplitudeThresholdBits p)^2+
        30*q1MassAmplitudeThresholdBits p+1 ∧
    reflectionProgramMatrix (q1MassAmplitudeAccessSteps N p) ∈
      Matrix.unitaryGroup (Reg (q1MassAmplitudeAccessWidth N p)) ℂ := by
  have h := q1_computed_mean_resources (q1NodalGreenInputWidth N.size)
    (q1MassAmplitudeThresholdBits p) (q1MassAmplitudeProgram N p)
  exact ⟨h.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.1,h.2.2.2.2.2⟩

private theorem ma_valid_frequency (N : ℕ) (j l : Fin N) (e : Fin 2 × Fin 2) (i : Fin 2) :
    q1NodalGreenFrequency N.size (q1NodalGreenInput N j l e) i =
      (![booleanWordEncode N.size j.val,booleanWordEncode N.size l.val] : Fin 2 → Reg N.size) i := by
  fin_cases i
  · change q1NodalGreenFrequency N.size (q1NodalGreenInput N j l e) 0=booleanWordEncode N.size j.val
    funext t
    simp only [q1NodalGreenFrequency,Fin.val_zero,zero_mul,zero_add,q1NodalGreenInput,dif_pos t.isLt]
  · change q1NodalGreenFrequency N.size (q1NodalGreenInput N j l e) 1=booleanWordEncode N.size l.val
    funext t
    have h0 : N.size+t.val<2*N.size := by have := t.isLt; omega
    have h1 : ¬N.size+t.val<N.size := by omega
    simp only [q1NodalGreenFrequency,Fin.val_one,one_mul,q1NodalGreenInput,dif_pos h0,dif_neg h1,
      Nat.add_sub_cancel_left]

private theorem ma_valid_alias (N : ℕ) (j l : Fin N) (e : Fin 2 × Fin 2) (i : Fin 2) :
    q1NodalGreenAlias N.size (q1NodalGreenInput N j l e) i =
      decide ((![e.1,e.2] : Fin 2 → Fin 2) i=1) := by
  fin_cases i
  · change q1NodalGreenAlias N.size (q1NodalGreenInput N j l e) 0=decide (e.1=1)
    have h0 : ¬2*N.size<N.size := by omega
    simp only [q1NodalGreenAlias,Fin.val_zero,add_zero,q1NodalGreenInput,dif_neg h0,
      dif_neg (show ¬2*N.size<2*N.size by omega),ite_true]
  · change q1NodalGreenAlias N.size (q1NodalGreenInput N j l e) 1=decide (e.2=1)
    have h0 : ¬2*N.size+1<N.size := by omega
    have h1 : ¬2*N.size+1<2*N.size := by omega
    have h2 : ¬2*N.size+1=2*N.size := by omega
    simp only [q1NodalGreenAlias,Fin.val_one,q1NodalGreenInput,dif_neg h0,dif_neg h1,
      if_neg h2]


private theorem ma_fin2_injective (u v : Fin 2) (he : decide (u=1)=decide (v=1)) : u=v := by
  fin_cases u <;> fin_cases v <;> simp_all

private theorem ma_raw_injective (N : ℕ) : Function.Injective
    (fun a : Q1AliasCoords N => q1NodalGreenInput N a.2.1 a.2.2 a.1) := by
  intro a b h
  have hj : a.2.1=b.2.1 := by
    apply Fin.ext
    have ht := congrArg (fun x => booleanWordLSBValue N.size (q1NodalGreenFrequency N.size x 0)) h
    simpa [ma_valid_frequency,boolean_word_encode_value,
      Nat.mod_eq_of_lt (a.2.1.isLt.trans (Nat.lt_size_self N)),
      Nat.mod_eq_of_lt (b.2.1.isLt.trans (Nat.lt_size_self N))] using ht
  have hl : a.2.2=b.2.2 := by
    apply Fin.ext
    have ht := congrArg (fun x => booleanWordLSBValue N.size (q1NodalGreenFrequency N.size x 1)) h
    simpa [ma_valid_frequency,boolean_word_encode_value,
      Nat.mod_eq_of_lt (a.2.2.isLt.trans (Nat.lt_size_self N)),
      Nat.mod_eq_of_lt (b.2.2.isLt.trans (Nat.lt_size_self N))] using ht
  have he1 : a.1.1=b.1.1 := by
    apply ma_fin2_injective
    have ht := congrArg (fun x => q1NodalGreenAlias N.size x 0) h
    simpa only [ma_valid_alias,Matrix.cons_val_zero] using ht
  have he2 : a.1.2=b.1.2 := by
    apply ma_fin2_injective
    have ht := congrArg (fun x => q1NodalGreenAlias N.size x 1) h
    simpa only [ma_valid_alias,Matrix.cons_val_one,Matrix.cons_val_zero] using ht
  exact Prod.ext (Prod.ext he1 he2) (Prod.ext hj hl)

private theorem ma_frame_isometry (N p : ℕ) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1MassAmplitudeAccessFrame N p) := by
  have h := q1_computed_mean_frame_isometry (q1NodalGreenInputWidth N.size)
    (q1MassAmplitudeThresholdBits p) (q1MassAmplitudeProgram N p)
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry at h ⊢
  change (((q1ComputedMeanFrame (q1MassAmplitudeProgram N p))ᴴ *
    q1ComputedMeanFrame (q1MassAmplitudeProgram N p)).submatrix
      (fun a : Q1AliasCoords N => q1NodalGreenInput N a.2.1 a.2.2 a.1)
      (fun a : Q1AliasCoords N => q1NodalGreenInput N a.2.1 a.2.2 a.1)) = 1
  rw [h,Matrix.submatrix_one _ (ma_raw_injective N)]

private theorem ma_corner (N p : ℕ) :
    Qatlib.Concepts.Execution.WorkspaceCP.compress (q1MassAmplitudeAccessFrame N p)
      (reflectionProgramMatrix (q1MassAmplitudeAccessSteps N p))
      (q1MassAmplitudeAccessFrame N p) =
    Matrix.diagonal (fun a : Q1AliasCoords N =>
      (q1ComparisonValue (q1MassAmplitudeThresholdBits p)
        (q1MassAmplitudeResult N p (q1NodalGreenInput N a.2.1 a.2.2 a.1)) : ℂ)) := by
  change (((q1ComputedMeanFrame (q1MassAmplitudeProgram N p))ᴴ *
    reflectionProgramMatrix (q1ComputedMeanSteps (q1MassAmplitudeProgram N p)) *
    q1ComputedMeanFrame (q1MassAmplitudeProgram N p)).submatrix
      (fun a : Q1AliasCoords N => q1NodalGreenInput N a.2.1 a.2.2 a.1)
      (fun a : Q1AliasCoords N => q1NodalGreenInput N a.2.1 a.2.2 a.1)) = _
  rw [q1_computed_mean_corner]
  ext a b
  simp only [Matrix.submatrix_apply,Matrix.diagonal_apply]
  by_cases h : a=b
  · subst b
    simp only [ite_true]
    unfold q1ComputedMeanWord q1MassAmplitudeResult
    rfl
  · simp only [if_neg h]
    split_ifs with he
    · exact False.elim (h (ma_raw_injective N he))
    · rfl

private theorem ma_diagonal_error {A : Type*} [Fintype A] [DecidableEq A]
    (f g : A → ℝ) (ε : ℝ) (hε : 0≤ε) (h : ∀ a, |f a-g a|≤ε) :
    ‖Matrix.diagonal (fun a => (f a : ℂ))-
      Matrix.diagonal (fun a => (g a : ℂ))‖≤ε := by
  rw [Matrix.diagonal_sub,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg hε).mpr
  intro a
  simpa only [Pi.sub_apply,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using h a

/-- Literal valid-input ports of the actual arithmetic/mean/uncompute word. -/
theorem q1_mass_amplitude_access_ports :
    ∀ (N : ℕ) [NeZero N] (p : ℕ),
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1MassAmplitudeAccessFrame N p) ∧
    (q1MassAmplitudeAccessFrame N p)ᴴ *
      reflectionProgramMatrix (q1MassAmplitudeAccessSteps N p) *
        q1MassAmplitudeAccessFrame N p =
      Matrix.diagonal (fun a : Q1AliasCoords N =>
        (q1ComparisonValue (q1MassAmplitudeThresholdBits p)
          (q1MassAmplitudeResult N p (q1NodalGreenInput N a.2.1 a.2.2 a.1)) : ℂ)) := by
  intro N _ p
  exact ⟨ma_frame_isometry N p,ma_corner N p⟩

/-- The original mass-amplitude diagonal is accessed with normalization one. -/
theorem q1_mass_amplitude_access_block_encoding :
    ∀ (N : ℕ) [NeZero N] (p : ℕ),
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassAmplitudeFamily N)
      (reflectionProgramMatrix (q1MassAmplitudeAccessSteps N p))
      (q1MassAmplitudeAccessFrame N p) (q1MassAmplitudeAccessFrame N p)
      1 (1/(2 : ℝ)^p) := by
  intro N _ p
  have hr := ma_word_resources_core N p
  have hi := ma_frame_isometry N p
  refine ⟨hr.2.2.2.2,hi,hi,by norm_num,by positivity,?_⟩
  simp only [one_smul]
  rw [ma_corner]
  unfold q1MassAmplitudeFamily
  apply ma_diagonal_error _ _ _ (by positivity)
  intro a
  have he := (q1_mass_amplitude_signal_error N p a.2.1 a.2.2 a.1).2.2.2.2
  simpa only [abs_sub_comm] using he

/-- Every arithmetic and mean gate and every physical work wire is charged. -/
theorem q1_mass_amplitude_access_resources :
    ∀ (N p : ℕ),
    let C := q1MassAmplitudeNodeBound N p
    let m := q1MassAmplitudeThresholdBits p
    let gs := q1MassAmplitudeAccessSteps N p
    reflectionLegal gs ∧
      reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1MassAmplitudeAccessWidth N p)) ℂ ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      gs.length ≤ 60*C+16*m^2+30*m+1 ∧
      q1MassAmplitudeAccessWidth N p ≤ 2*N.size+2+C+(4*m+1) := by
  intro N p
  dsimp only
  have hr := ma_word_resources_core N p
  have hn := (q1_mass_amplitude_resources N p).1
  refine ⟨hr.1,hr.2.2.2.2,hr.2.1,hr.2.2.1,hr.2.2.2.1.trans ?_,?_⟩
  · omega
  · change (2*N.size+2)+(q1MassAmplitudeProgram N p).nodes+
      (4*q1MassAmplitudeThresholdBits p+1) ≤ _
    omega

end QuantumAlgorithmResearch.RitzQuantumAccess
