import QuantumAlgorithmResearch.DenseHistory.ClockCoefficientSharedFrame
import QuantumAlgorithmResearch.DenseHistory.PaidKnownHadamard
import QuantumAlgorithmResearch.DenseHistory.PauliFiniteEnvironmentEvolution
import Qatlib.Concepts.QftPreparation.LocalQFTImplementation
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ReferenceError.MixturePaths
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-!
Paid preparation from an explicit finite word on the original data and its
purifier. Actual chronology is the renamed supplied word, then 2q actual
Hadamards on the passive clock. The seed is the complete physical ZeroStr.
All shared work, predicate/control bits and coefficient auxiliaries remain
zero. No purification existence theorem produces a word or an input state.

The logical state is the actual prepared data/purifier vector tensor the
uniform clock, written in data/clock/purifier coordinates. Its coordinate
relabeling is a proof object, not an executed permutation. The exact output
identity and normalization permit data and purifier to be entangled. This
module defines no arbitrary density matrix, signal, readout or AE routine.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PaidClockPurifierPreparation

open Matrix Qatlib TaylorFiniteInstructions
open TaylorInstructionEmbedding FiniteKnownControlWord
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator

abbrev Logical (n q e : ℕ) := (Reg n × Reg (2*q)) × Reg e
abbrev baseWidth (P n q : ℕ) : ℕ := ClockCoefficientSharedFrame.baseWidth P n q
abbrev oldWidth (P n q A : ℕ) : ℕ := baseWidth P n q+A
abbrev totalWidth (P n q A e : ℕ) : ℕ := oldWidth P n q A+e

/-- Source data/env coordinates with the independent clock inserted between. -/
def logicalEquiv (n q e : ℕ) : Reg (n+e) × Reg (2*q) ≃ Logical n q e where
  toFun x := (((regAppendEquiv n e x.1).1,x.2),(regAppendEquiv n e x.1).2)
  invFun y := ((regAppendEquiv n e).symm (y.1.1,y.2),y.1.2)
  left_inv x := by
    rcases x with ⟨x,c⟩
    change ((regAppendEquiv n e).symm (regAppendEquiv n e x),c)=(x,c)
    rw [Equiv.symm_apply_apply]
  right_inv y := by
    rcases y with ⟨⟨d,c⟩,r⟩
    simp only [Equiv.apply_symm_apply]

noncomputable def localState {N : ℕ} (Pprep : List (Instruction N)) :
    Qatlib.Foundations.PureStateMath.QState (Reg N) := PaidKnownHadamard.preparedState Pprep (ZeroStr N)

noncomputable def logicalState {n e : ℕ} (q : ℕ) (Pprep : List (Instruction (n+e))) :
    Qatlib.Foundations.PureStateMath.QState (Logical n q e) :=
  relabelState (logicalEquiv n q e) (TensorState (localState Pprep) (Uniform (Reg (2*q))))

theorem logicalState_apply {n e : ℕ} (q : ℕ) (Pprep : List (Instruction (n+e)))
    (d : Reg n) (c : Reg (2*q)) (r : Reg e) :
    logicalState q Pprep ((d,c),r)=
      localState Pprep ((regAppendEquiv n e).symm (d,r))*Uniform (Reg (2*q)) c := rfl

/-- Physical input frame, with identity on the uninitialized purifier. -/
noncomputable def fenv (P n q A e : ℕ) :
    Matrix (Reg (totalWidth P n q A e)) (Logical n q e) ℂ :=
  PauliFiniteEnvironmentEvolution.rowRelabel (regAppendEquiv (oldWidth P n q A) e).symm
    (ClockCoefficientSharedFrame.frame P n q A ⊗ₖ (1 : Matrix (Reg e) (Reg e) ℂ))

theorem fenv_isometry (P n q A e : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (fenv P n q A e) :=
  PauliFiniteEnvironmentEvolution.rowRelabel_isometry _ _
    (PauliFiniteEnvironmentEvolution.tensor_frame_isometry _
      (ClockCoefficientSharedFrame.frame_isometry P n q A))

def point (P n q A e : ℕ) (v : Logical n q e) : Reg (totalWidth P n q A e) :=
  (regAppendEquiv (oldWidth P n q A) e).symm
    (ClockCoefficientSharedFrame.point P n q A v.1,v.2)

theorem point_prefix (P n q A e : ℕ) (v : Logical n q e) (i : Fin (oldWidth P n q A)) :
    point P n q A e v (Fin.castAdd e i)=ClockCoefficientSharedFrame.point P n q A v.1 i := by
  change (regAppendEquiv (oldWidth P n q A) e (point P n q A e v)).1 i=_
  rw [point,Equiv.apply_symm_apply]

theorem point_env (P n q A e : ℕ) (v : Logical n q e) (i : Fin e) :
    point P n q A e v (Fin.natAdd (oldWidth P n q A) i)=v.2 i := by
  change (regAppendEquiv (oldWidth P n q A) e (point P n q A e v)).2 i=_
  rw [point,Equiv.apply_symm_apply]

def dataWire (P n q A e : ℕ) (i : Fin n) : Fin (totalWidth P n q A e) :=
  Fin.castAdd e (Fin.castAdd A (Fin.castAdd 2 (Fin.castAdd (2*q) (Fin.natAdd P i))))

def clockEmbedding (P n q A e : ℕ) : Fin (2*q) ↪ Fin (totalWidth P n q A e) where
  toFun j := Fin.castAdd e (Fin.castAdd A (Fin.castAdd 2 (Fin.natAdd (P+n) j)))
  inj' := by
    intro i j he
    apply Fin.ext
    have hv := congrArg Fin.val he
    change P+n+i.val=P+n+j.val at hv
    omega

def prepEmbedding (P n q A e : ℕ) : Fin (n+e) ↪ Fin (totalWidth P n q A e) where
  toFun i := if hi : i.val < n then
      ⟨P+i.val,by dsimp [totalWidth,oldWidth,baseWidth,ClockCoefficientSharedFrame.baseWidth]; omega⟩
    else ⟨oldWidth P n q A+(i.val-n),by
      have := i.isLt
      dsimp [totalWidth]
      omega⟩
  inj' := by
    intro i j he
    have hi := i.isLt
    have hj := j.isLt
    have hv := congrArg Fin.val he
    by_cases hni : i.val < n <;> by_cases hnj : j.val < n <;>
      simp [hni,hnj,oldWidth,baseWidth,ClockCoefficientSharedFrame.baseWidth] at hv <;>
      apply Fin.ext <;> omega

theorem prepEmbedding_data (P n q A e : ℕ) (i : Fin n) :
    prepEmbedding P n q A e (Fin.castAdd e i)=dataWire P n q A e i := by
  apply Fin.ext
  simp [prepEmbedding,dataWire,i.isLt]

theorem prepEmbedding_env (P n q A e : ℕ) (i : Fin e) :
    prepEmbedding P n q A e (Fin.natAdd n i)=Fin.natAdd (oldWidth P n q A) i := by
  apply Fin.ext
  have hn : ¬n+i.val<n := by omega
  simp [prepEmbedding,hn]

theorem point_data (P n q A e : ℕ) (v : Logical n q e) (i : Fin n) :
    point P n q A e v (dataWire P n q A e i)=v.1.1 i := by
  rw [dataWire,point_prefix]
  erw [ClockCoefficientSharedFrame.point_prefix]
  exact PredicatePauliSharedFrame.globalPoint_data P n (2*q) v.1.1 v.1.2 i

theorem point_clock (P n q A e : ℕ) (v : Logical n q e) (i : Fin (2*q)) :
    point P n q A e v (clockEmbedding P n q A e i)=v.1.2 i := by
  change point P n q A e v
    (Fin.castAdd e (Fin.castAdd A (Fin.castAdd 2 (Fin.natAdd (P+n) i))))=v.1.2 i
  rw [point_prefix]
  erw [ClockCoefficientSharedFrame.point_clock]

theorem point_work (P n q A e : ℕ) (v : Logical n q e) (i : Fin P) :
    point P n q A e v
      (Fin.castAdd e (Fin.castAdd A (Fin.castAdd 2 (Fin.castAdd (2*q) (Fin.castAdd n i)))))=false := by
  rw [point_prefix]
  erw [ClockCoefficientSharedFrame.point_prefix,
    PredicatePauliSharedFrame.globalPoint_work]

theorem point_tail (P n q A e : ℕ) (v : Logical n q e) (i : Fin 2) :
    point P n q A e v (Fin.castAdd e (Fin.castAdd A (Fin.natAdd (P+n+2*q) i)))=false := by
  rw [point_prefix]
  erw [ClockCoefficientSharedFrame.point_prefix,
    PredicatePauliSharedFrame.globalPoint_tail]

theorem point_coefficient (P n q A e : ℕ) (v : Logical n q e) (i : Fin A) :
    point P n q A e v (Fin.castAdd e (Fin.natAdd (baseWidth P n q) i))=false := by
  rw [point_prefix]
  erw [ClockCoefficientSharedFrame.point_aux]

/-- Every zero seed coordinate, including data and purifier, is truly zero. -/
theorem seed_transport (P n q A e : ℕ) :
    wireContextExtend (prepEmbedding P n q A e) (ZeroStr (totalWidth P n q A e))
      (ZeroStr (n+e))=ZeroStr (totalWidth P n q A e) := by
  funext r
  by_cases hr : ∃ i,prepEmbedding P n q A e i=r
  · obtain ⟨i,rfl⟩ := hr
    simpa only [ZeroStr] using
      (wire_context_extend _ _ (prepEmbedding P n q A e)
        (ZeroStr (totalWidth P n q A e))).1 (ZeroStr (n+e)) i
  · exact (wire_context_extend _ _ (prepEmbedding P n q A e)
      (ZeroStr (totalWidth P n q A e))).2.1 (ZeroStr (n+e)) r hr

theorem point_read_prep (P n q A e : ℕ) (x : Reg (n+e)) (c : Reg (2*q)) (i : Fin (n+e)) :
    point P n q A e (logicalEquiv n q e (x,c)) (prepEmbedding P n q A e i)=x i := by
  refine Fin.addCases (fun j : Fin n => ?_) (fun j : Fin e => ?_) i
  · rw [prepEmbedding_data]
    exact point_data P n q A e _ j
  · rw [prepEmbedding_env]
    exact point_env P n q A e _ j

private theorem zero_clock_outside (P n q A e : ℕ) (x : Reg (n+e))
    (r : Fin (totalWidth P n q A e)) (hr : ¬∃ i,prepEmbedding P n q A e i=r) :
    point P n q A e (logicalEquiv n q e (x,ZeroStr (2*q))) r=false := by
  revert hr
  refine Fin.addCases (fun b : Fin (oldWidth P n q A) => ?_) (fun j : Fin e => ?_) r
  · intro hb
    revert hb
    refine Fin.addCases (fun b : Fin (baseWidth P n q) => ?_) (fun j : Fin A => ?_) b
    · intro hb
      revert hb
      refine Fin.addCases (fun b : Fin (P+n+2*q) => ?_) (fun t : Fin 2 => ?_) b
      · intro hb
        revert hb
        refine Fin.addCases (fun b : Fin (P+n) => ?_) (fun j : Fin (2*q) => ?_) b
        · intro hb
          revert hb
          refine Fin.addCases (fun a : Fin P => ?_) (fun i : Fin n => ?_) b
          · intro _
            exact point_work P n q A e _ a
          · intro hi
            exact False.elim (hi ⟨Fin.castAdd e i,prepEmbedding_data P n q A e i⟩)
        · intro _
          exact point_clock P n q A e _ j
      · intro _
        exact point_tail P n q A e _ t
    · intro _
      exact point_coefficient P n q A e _ j
  · intro hj
    exact False.elim (hj ⟨Fin.natAdd n j,prepEmbedding_env P n q A e j⟩)

/-- Exact physical placement of any data/env basis value, with clock zero. -/
theorem prep_point (P n q A e : ℕ) (x : Reg (n+e)) :
    wireContextExtend (prepEmbedding P n q A e) (ZeroStr (totalWidth P n q A e)) x=
      point P n q A e (logicalEquiv n q e (x,ZeroStr (2*q))) := by
  funext r
  by_cases hr : ∃ i,prepEmbedding P n q A e i=r
  · obtain ⟨i,rfl⟩ := hr
    rw [(wire_context_extend _ _ (prepEmbedding P n q A e)
      (ZeroStr (totalWidth P n q A e))).1,point_read_prep]
  · calc
      _ = false := by simpa only [ZeroStr] using
          (wire_context_extend _ _ (prepEmbedding P n q A e)
            (ZeroStr (totalWidth P n q A e))).2.1 x r hr
      _ = _ := (zero_clock_outside P n q A e x r hr).symm

private theorem same_outside_clock (P n q A e : ℕ) (x : Reg (n+e)) (c : Reg (2*q))
    (r : Fin (totalWidth P n q A e)) (hr : ¬∃ i,clockEmbedding P n q A e i=r) :
    point P n q A e (logicalEquiv n q e (x,c)) r=
      point P n q A e (logicalEquiv n q e (x,ZeroStr (2*q))) r := by
  revert hr
  refine Fin.addCases (fun b : Fin (oldWidth P n q A) => ?_) (fun j : Fin e => ?_) r
  · intro hb
    revert hb
    refine Fin.addCases (fun b : Fin (baseWidth P n q) => ?_) (fun j : Fin A => ?_) b
    · intro hb
      revert hb
      refine Fin.addCases (fun b : Fin (P+n+2*q) => ?_) (fun t : Fin 2 => ?_) b
      · intro hb
        revert hb
        refine Fin.addCases (fun b : Fin (P+n) => ?_) (fun j : Fin (2*q) => ?_) b
        · intro hb
          revert hb
          refine Fin.addCases (fun a : Fin P => ?_) (fun i : Fin n => ?_) b
          · intro _; rw [point_work,point_work]
          · intro _
            exact (point_data P n q A e (logicalEquiv n q e (x,c)) i).trans
              (point_data P n q A e (logicalEquiv n q e (x,ZeroStr (2*q))) i).symm
        · intro hj
          exact False.elim (hj ⟨j,rfl⟩)
      · intro _; rw [point_tail,point_tail]
    · intro _; rw [point_coefficient,point_coefficient]
  · intro _
    exact (point_env P n q A e (logicalEquiv n q e (x,c)) j).trans
      (point_env P n q A e (logicalEquiv n q e (x,ZeroStr (2*q))) j).symm

theorem clock_point (P n q A e : ℕ) (x : Reg (n+e)) (c : Reg (2*q)) :
    wireContextExtend (clockEmbedding P n q A e)
      (point P n q A e (logicalEquiv n q e (x,ZeroStr (2*q)))) c=
        point P n q A e (logicalEquiv n q e (x,c)) := by
  funext r
  by_cases hr : ∃ i,clockEmbedding P n q A e i=r
  · obtain ⟨i,rfl⟩ := hr
    rw [(wire_context_extend _ _ (clockEmbedding P n q A e)
      (point P n q A e (logicalEquiv n q e (x,ZeroStr (2*q))))).1]
    exact (point_clock P n q A e (logicalEquiv n q e (x,c)) i).symm
  · rw [(wire_context_extend _ _ (clockEmbedding P n q A e)
      (point P n q A e (logicalEquiv n q e (x,ZeroStr (2*q))))).2.1 c r hr]
    exact (same_outside_clock P n q A e x c r hr).symm

private theorem coefficient_column (P n q A : ℕ) (v : Reg n × Reg (2*q))
    (x : Reg (oldWidth P n q A)) :
    ClockCoefficientSharedFrame.frame P n q A x v=
      Qatlib.Foundations.PureStateMath.Ket (ClockCoefficientSharedFrame.point P n q A v) x := by
  have hh := congrFun (ClockCoefficientSharedFrame.frame_ket P n q A v) x
  simpa [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using hh

theorem fenv_ket (P n q A e : ℕ) (v : Logical n q e) :
    fenv P n q A e *ᵥ Qatlib.Foundations.PureStateMath.Ket v=Qatlib.Foundations.PureStateMath.Ket (point P n q A e v) := by
  funext x
  have hh : (fenv P n q A e*ᵥQatlib.Foundations.PureStateMath.Ket v) x=fenv P n q A e x v := by
    simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
  rw [hh]
  have he : x=point P n q A e v ↔
      (regAppendEquiv (oldWidth P n q A) e x).1=ClockCoefficientSharedFrame.point P n q A v.1 ∧
        (regAppendEquiv (oldWidth P n q A) e x).2=v.2 := by
    constructor
    · rintro rfl; simp [point]
    · intro h
      apply (regAppendEquiv (oldWidth P n q A) e).injective
      simpa only [point,Equiv.apply_symm_apply] using Prod.ext h.1 h.2
  change ClockCoefficientSharedFrame.frame P n q A
      (regAppendEquiv (oldWidth P n q A) e x).1 v.1 *
    (1 : Matrix (Reg e) (Reg e) ℂ) (regAppendEquiv (oldWidth P n q A) e x).2 v.2 = _
  rw [coefficient_column]
  simp only [Qatlib.Foundations.PureStateMath.Ket,Matrix.one_apply,he]
  split_ifs <;> simp_all

def rawHadamards (k : ℕ) : List (Instruction k) := (List.finRange k).map Instruction.h

private theorem rawHadamards_legal (k : ℕ) : reflectionLegal ((rawHadamards k).map interpret) := by
  intro g hg
  obtain ⟨tag,ht,rfl⟩ := List.mem_map.mp hg
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  exact hadamard_unitary

private theorem reflection_hadamards_local {k : ℕ} (ws : List (Fin k)) :
    reflectionProgramMatrix (ws.map (fun i => Sum.inl (i,Hadamard)))=
      localProgramMatrix (ws.map Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum.LocalQFTGate.h) := by
  induction ws with
  | nil => rfl
  | cons i ws ih =>
    simp only [List.map_cons,reflectionProgramMatrix,localProgramMatrix_cons,ih]
    congr 1
    ext x y
    rw [reflectionGateMatrix,wireGate_apply,localGateMatrix_h]

theorem rawHadamards_prepare (k : ℕ) : matrix (rawHadamards k)*ᵥQatlib.Foundations.PureStateMath.Ket (ZeroStr k)=Uniform (Reg k) := by
  have hm : (rawHadamards k).map interpret=
      (List.finRange k).map (fun i => Sum.inl (i,Hadamard)) := by
    simp [rawHadamards,List.map_map,Function.comp_def,interpret]
  rw [matrix,hm,reflection_hadamards_local]
  change ApplyGate (localProgramMatrix (localHadamard k)) (Qatlib.Foundations.PureStateMath.Ket (ZeroStr k))=_
  rw [localProgramMatrix_localHadamard,applyGate_hadamardN_ket_zero]

def prepare {n e : ℕ} (P q A : ℕ) (Pprep : List (Instruction (n+e))) :
    List (Instruction (totalWidth P n q A e)) :=
  renameWord (prepEmbedding P n q A e) Pprep ++
    renameWord (clockEmbedding P n q A e) (rawHadamards (2*q))

theorem prepare_legal {n e : ℕ} (P q A : ℕ) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((prepare P q A Pprep).map interpret) := by
  rw [prepare,List.map_append,reflectionLegal_append]
  exact ⟨renameWord_legal _ _ hP,renameWord_legal _ _ (rawHadamards_legal (2*q))⟩

theorem prepare_length {n e : ℕ} (P q A : ℕ) (Pprep : List (Instruction (n+e))) :
    (prepare P q A Pprep).length=Pprep.length+2*q := by
  simp [prepare,renameWord_length,rawHadamards]

theorem prepare_unitary {n e : ℕ} (P q A : ℕ) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    matrix (prepare P q A Pprep) ∈ Matrix.unitaryGroup (Reg (totalWidth P n q A e)) ℂ :=
  reflectionProgramMatrix_unitary _ (prepare_legal P q A Pprep hP)

private theorem run_clock_background (P n q A e : ℕ) (x : Reg (n+e)) :
    matrix (renameWord (clockEmbedding P n q A e) (rawHadamards (2*q))) *ᵥ
        Qatlib.Foundations.PureStateMath.Ket (point P n q A e (logicalEquiv n q e (x,ZeroStr (2*q)))) =
      wireContextEmbed (clockEmbedding P n q A e)
        (point P n q A e (logicalEquiv n q e (x,ZeroStr (2*q)))) (Uniform (Reg (2*q))) := by
  have hh := context_program (clockEmbedding P n q A e)
    (point P n q A e (logicalEquiv n q e (x,ZeroStr (2*q))))
    (rawHadamards (2*q)) (rawHadamards_legal (2*q)) (Qatlib.Foundations.PureStateMath.Ket (ZeroStr (2*q)))
  rw [wire_context_ket,clock_point,run_reflectionCompile,run_reflectionCompile] at hh
  simp only [ApplyGate] at hh
  change matrix (renameWord (clockEmbedding P n q A e) (rawHadamards (2*q))) *ᵥ
    Qatlib.Foundations.PureStateMath.Ket (point P n q A e (logicalEquiv n q e (x,ZeroStr (2*q)))) =
      wireContextEmbed (clockEmbedding P n q A e)
        (point P n q A e (logicalEquiv n q e (x,ZeroStr (2*q))))
        (matrix (rawHadamards (2*q))*ᵥQatlib.Foundations.PureStateMath.Ket (ZeroStr (2*q))) at hh
  rw [rawHadamards_prepare] at hh
  exact hh

private theorem frame_expansion (P n q A e : ℕ) (Ψ : Qatlib.Foundations.PureStateMath.QState (Logical n q e)) :
    fenv P n q A e*ᵥΨ=∑ v, Ψ v • Qatlib.Foundations.PureStateMath.Ket (point P n q A e v) := by
  calc
    _ = fenv P n q A e*ᵥ(∑ v, Ψ v • Qatlib.Foundations.PureStateMath.Ket v) := by rw [← state_ket_expansion Ψ]
    _ = _ := by simp only [Matrix.mulVec_sum,Matrix.mulVec_smul,fenv_ket]

theorem logical_frame_expansion {n e : ℕ} (P q A : ℕ) (Pprep : List (Instruction (n+e))) :
    fenv P n q A e*ᵥlogicalState q Pprep=
      ∑ x : Reg (n+e), localState Pprep x •
        wireContextEmbed (clockEmbedding P n q A e)
          (point P n q A e (logicalEquiv n q e (x,ZeroStr (2*q)))) (Uniform (Reg (2*q))) := by
  rw [frame_expansion,← (logicalEquiv n q e).sum_comp]
  simp only [logicalState,relabelState,Function.comp_apply,Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  simp only [TensorState,wireContextEmbed,Finset.smul_sum,smul_smul,clock_point]

/-- Complete exact preparation from the actual full physical zero seed. -/
theorem prepare_output {n e : ℕ} (P q A : ℕ) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    matrix (prepare P q A Pprep)*ᵥQatlib.Foundations.PureStateMath.Ket (ZeroStr (totalWidth P n q A e))=
      fenv P n q A e*ᵥlogicalState q Pprep := by
  have hp := context_program (prepEmbedding P n q A e) (ZeroStr (totalWidth P n q A e))
    Pprep hP (Qatlib.Foundations.PureStateMath.Ket (ZeroStr (n+e)))
  rw [wire_context_ket,seed_transport,run_reflectionCompile,run_reflectionCompile] at hp
  simp only [ApplyGate] at hp
  change matrix (renameWord (prepEmbedding P n q A e) Pprep)*ᵥ
    Qatlib.Foundations.PureStateMath.Ket (ZeroStr (totalWidth P n q A e)) =
      wireContextEmbed (prepEmbedding P n q A e) (ZeroStr (totalWidth P n q A e))
        (localState Pprep) at hp
  rw [prepare,matrix_append,← Matrix.mulVec_mulVec,hp,logical_frame_expansion]
  change matrix (renameWord (clockEmbedding P n q A e) (rawHadamards (2*q))) *ᵥ
      wireContextEmbed (prepEmbedding P n q A e) (ZeroStr (totalWidth P n q A e)) (localState Pprep)=_
  simp only [wireContextEmbed,Matrix.mulVec_sum,Matrix.mulVec_smul,prep_point]
  apply Finset.sum_congr rfl
  intro x _
  rw [run_clock_background]
  rfl

theorem logicalState_normalized {n e : ℕ} (q : ℕ) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) : Qatlib.Foundations.PureStateMath.Normalized (logicalState q Pprep) :=
  normalized_relabelState _ (normalized_tensorState
    (PaidKnownHadamard.preparedState_normalized Pprep (ZeroStr (n+e)) hP)
    (normalized_uniform (by exact Fintype.card_pos)))

theorem prepare_normalized {n e : ℕ} (P q A : ℕ) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    Qatlib.Foundations.PureStateMath.Normalized (matrix (prepare P q A Pprep)*ᵥQatlib.Foundations.PureStateMath.Ket (ZeroStr (totalWidth P n q A e))) :=
  normalized_applyGate (reflectionProgramMatrix_unitary _ (prepare_legal P q A Pprep hP))
    (normalized_ket _)

theorem resources {n e : ℕ} (P q A : ℕ) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((prepare P q A Pprep).map interpret) ∧
      QueryCount (reflectionCompile ((prepare P q A Pprep).map interpret))=0 ∧
      GateCount (reflectionCompile ((prepare P q A Pprep).map interpret))=Pprep.length+2*q := by
  refine ⟨prepare_legal P q A Pprep hP,queryCount_reflectionCompile _,?_⟩
  rw [gateCount_reflectionCompile,List.length_map,prepare_length]

theorem inverse_resources {n e : ℕ} (P q A : ℕ) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((wordAdjoint (prepare P q A Pprep)).map interpret) ∧
      (wordAdjoint (prepare P q A Pprep)).length=(prepare P q A Pprep).length ∧
      QueryCount (reflectionCompile ((wordAdjoint (prepare P q A Pprep)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (prepare P q A Pprep)).map interpret))=Pprep.length+2*q := by
  refine ⟨?_,wordAdjoint_length _,queryCount_reflectionCompile _,?_⟩
  · rw [interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (prepare_legal P q A Pprep hP)
  · rw [gateCount_reflectionCompile,List.length_map,wordAdjoint_length,prepare_length]

theorem inverse_matrix {n e : ℕ} (P q A : ℕ) (Pprep : List (Instruction (n+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    matrix (wordAdjoint (prepare P q A Pprep))=(matrix (prepare P q A Pprep))ᴴ :=
  matrix_wordAdjoint _ (prepare_legal P q A Pprep hP)

end QuantumAlgorithmResearch.DenseHistory.PaidClockPurifierPreparation
