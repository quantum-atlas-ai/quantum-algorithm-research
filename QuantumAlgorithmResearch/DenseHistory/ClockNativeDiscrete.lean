import QuantumAlgorithmResearch.DenseHistory.ClockNativeInstructions
import QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlRotation
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ReferenceError.MixturePaths
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Exact discrete expansion of the fixed clock-comparison rotations. No general
rational rotation compiler is asserted: the total finite transformer leaves
every other GaussianRat rotation unchanged. A separate structural proof below
shows that the actual Boolean-DAG clock word contains only this fixed subset,
so its emitted expansion has no rotate tag at all.

The execution words are Z,X for realRotation(0,1), X,Z for
realRotation(0,-1), and X,Z,X,Z for realRotation(-1,0), where each Z is FOUR
actual T tags. The ten-tag minus identity is valid on both dirty dummy
values, with no new clean ancilla and no projective phase quotient.

All widths, arithmetic and spectator coordinates are the actual native-clock
layout. Only the standard block corner selects a clean auxiliary input. The
literal inverse of the expanded word is charged at the same length. This
does not settle general Taylor/Pauli PREPARE rotations, classical bit-time,
the three physical signal assembly, or amplitude estimation.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.ClockNativeDiscrete

open Matrix
open TaylorFiniteInstructions TaylorInstructionEmbedding
open QuantumAlgorithmResearch.RitzQuantumAccess
open FilteredEvolution.Clock
open scoped Classical BigOperators Matrix.Norms.L2Operator

def zWord {N : ℕ} (t : Fin N) : List (Instruction N) := [.t t,.t t,.t t,.t t]
def positiveWord {N : ℕ} (t : Fin N) : List (Instruction N) := zWord t ++ [.x t]
def negativeWord {N : ℕ} (t : Fin N) : List (Instruction N) := [.x t] ++ zWord t
def minusWord {N : ℕ} (t : Fin N) : List (Instruction N) :=
  [.x t] ++ zWord t ++ [.x t] ++ zWord t

/-- Only literal finite pairs are inspected; all other rotations are retained. -/
def expandSpecialRotation {N : ℕ} : Instruction N → List (Instruction N)
  | .rotate t z =>
      if z=(1,0) then [] else
      if z=(0,1) then positiveWord t else
      if z=(0,-1) then negativeWord t else
      if z=(-1,0) then minusWord t else [.rotate t z]
  | g => [g]

def expandWord {N : ℕ} (w : List (Instruction N)) : List (Instruction N) :=
  w.flatMap expandSpecialRotation

noncomputable def program {N : ℕ} (w : List (Instruction N)) :
    Matrix (Reg N) (Reg N) ℂ := reflectionProgramMatrix (w.map interpret)

private theorem program_append {N : ℕ} (u v : List (Instruction N)) :
    program (u++v)=program v*program u := by
  simp only [program,List.map_append,reflectionProgramMatrix_append]

private theorem program_singleton {N : ℕ} (g : Instruction N) :
    program [g]=reflectionGateMatrix (interpret g) := by
  simp only [program,List.map_cons,List.map_nil,reflectionProgramMatrix,Matrix.one_mul]

private theorem zWord_matrix {N : ℕ} (t : Fin N) :
    program (zWord t)=wireGate N t PauliZ :=
  FiniteKnownControlRotation.signWord_matrix t

private theorem xz_matrix :
    PauliX*PauliZ=TaylorTreeRotation.realRotation (0,1) := by
  ext a b
  cases a <;> cases b <;>
    norm_num [Matrix.mul_apply,PauliX,PauliZ,permMatrix,TaylorTreeRotation.realRotation]

private theorem zx_matrix :
    PauliZ*PauliX=TaylorTreeRotation.realRotation (0,-1) := by
  ext a b
  cases a <;> cases b <;>
    norm_num [Matrix.mul_apply,PauliX,PauliZ,permMatrix,TaylorTreeRotation.realRotation]

private theorem zxzx_matrix :
    PauliZ*(PauliX*(PauliZ*PauliX))=TaylorTreeRotation.realRotation (-1,0) := by
  ext a b
  cases a <;> cases b <;>
    norm_num [Matrix.mul_apply,PauliX,PauliZ,permMatrix,TaylorTreeRotation.realRotation]

private theorem rotation_one :
    TaylorTreeRotation.realRotation (1,0)=(1 : Matrix Bool Bool ℂ) := by
  ext a b
  cases a <;> cases b <;> norm_num [TaylorTreeRotation.realRotation,Matrix.one_apply]

theorem positiveWord_matrix {N : ℕ} (t : Fin N) :
    program (positiveWord t)=wireGate N t (TaylorTreeRotation.realRotation (0,1)) := by
  rw [positiveWord,program_append,program_singleton,zWord_matrix]
  change wireGate N t PauliX*wireGate N t PauliZ=_
  rw [wireGate_mul,xz_matrix]

theorem negativeWord_matrix {N : ℕ} (t : Fin N) :
    program (negativeWord t)=wireGate N t (TaylorTreeRotation.realRotation (0,-1)) := by
  rw [negativeWord,program_append,zWord_matrix,program_singleton]
  change wireGate N t PauliZ*wireGate N t PauliX=_
  rw [wireGate_mul,zx_matrix]

/-- Exact full-space minus identity, including arbitrary dirty target contents. -/
theorem minusWord_matrix {N : ℕ} (t : Fin N) :
    program (minusWord t)=wireGate N t (TaylorTreeRotation.realRotation (-1,0)) := by
  simp only [minusWord,program_append,program_singleton,zWord_matrix,
    interpret,reflectionGateMatrix,wireGate_mul]
  rw [zxzx_matrix]

theorem expandSpecialRotation_matrix {N : ℕ} (g : Instruction N) :
    program (expandSpecialRotation g)=reflectionGateMatrix (interpret g) := by
  cases g with
  | rotate t z =>
    by_cases hi : z=(1,0)
    · subst z
      simp [expandSpecialRotation,program,interpret,reflectionGateMatrix,rotation_one,
        reflectionProgramMatrix,wireGate_one]
    · by_cases hp : z=(0,1)
      · subst z
        simpa [expandSpecialRotation,interpret,reflectionGateMatrix] using positiveWord_matrix t
      · by_cases hn : z=(0,-1)
        · subst z
          simpa [expandSpecialRotation,interpret,reflectionGateMatrix,
            show (-1 : ℚ) ≠ 1 by norm_num] using negativeWord_matrix t
        · by_cases hm : z=(-1,0)
          · subst z
            simpa [expandSpecialRotation,interpret,reflectionGateMatrix,
              show (-1 : ℚ) ≠ 1 by norm_num] using minusWord_matrix t
          · simpa only [expandSpecialRotation,if_neg hi,if_neg hp,if_neg hn,if_neg hm]
              using program_singleton (.rotate t z)
  | cnot c t => exact program_singleton _
  | x t => exact program_singleton _
  | h t => exact program_singleton _
  | t t => exact program_singleton _
  | tadj t => exact program_singleton _

@[simp] theorem expandWord_nil {N : ℕ} : expandWord ([] : List (Instruction N))=[] := rfl

theorem expandWord_append {N : ℕ} (u v : List (Instruction N)) :
    expandWord (u++v)=expandWord u++expandWord v := by
  simp only [expandWord,List.flatMap_append]

theorem expandWord_flatMap {N : ℕ} {I : Type*} (xs : List I)
    (f : I → List (Instruction N)) :
    expandWord (xs.flatMap f)=xs.flatMap (fun i => expandWord (f i)) := by
  simp only [expandWord,List.flatMap_assoc]

/-- All-space matrix equality; no legality or clean-work success law is needed. -/
theorem expandWord_matrix {N : ℕ} (w : List (Instruction N)) :
    program (expandWord w)=program w := by
  induction w with
  | nil => rfl
  | cons g gs ih =>
    change program (expandSpecialRotation g++expandWord gs)=program (g::gs)
    rw [program_append,ih,expandSpecialRotation_matrix]
    rfl

private theorem legal_append {N : ℕ} (u v : List (Instruction N))
    (hu : reflectionLegal (u.map interpret)) (hv : reflectionLegal (v.map interpret)) :
    reflectionLegal ((u++v).map interpret) := by
  rw [List.map_append,reflectionLegal_append]
  exact ⟨hu,hv⟩

private theorem x_legal {N : ℕ} (t : Fin N) : reflectionLegal (([.x t] : List (Instruction N)).map interpret) := by
  intro g hg
  have he : g=Sum.inl (t,PauliX) := by simpa [interpret] using hg
  subst g
  exact pauliX_unitary

private theorem zWord_legal {N : ℕ} (t : Fin N) : reflectionLegal ((zWord t).map interpret) :=
  FiniteKnownControlRotation.signWord_legal t

theorem expandSpecialRotation_legal {N : ℕ} (g : Instruction N)
    (hg : reflectionLegal (([g] : List (Instruction N)).map interpret)) :
    reflectionLegal ((expandSpecialRotation g).map interpret) := by
  cases g with
  | rotate t z =>
    by_cases hi : z=(1,0)
    · subst z
      simp [expandSpecialRotation,reflectionLegal]
    · by_cases hp : z=(0,1)
      · subst z
        simpa [expandSpecialRotation,positiveWord] using
          legal_append (zWord t) [.x t] (zWord_legal t) (x_legal t)
      · by_cases hn : z=(0,-1)
        · subst z
          simpa [expandSpecialRotation,negativeWord,show (-1 : ℚ) ≠ 1 by norm_num] using
            legal_append [.x t] (zWord t) (x_legal t) (zWord_legal t)
        · by_cases hm : z=(-1,0)
          · subst z
            simpa [expandSpecialRotation,minusWord,show (-1 : ℚ) ≠ 1 by norm_num] using
              legal_append _ _ (legal_append _ _
                (legal_append _ _ (x_legal t) (zWord_legal t)) (x_legal t)) (zWord_legal t)
          · simpa only [expandSpecialRotation,if_neg hi,if_neg hp,if_neg hn,if_neg hm] using hg
  | cnot c t => exact hg
  | x t => exact hg
  | h t => exact hg
  | t t => exact hg
  | tadj t => exact hg

theorem expandWord_legal {N : ℕ} (w : List (Instruction N))
    (hw : reflectionLegal (w.map interpret)) : reflectionLegal ((expandWord w).map interpret) := by
  induction w with
  | nil => exact hw
  | cons g gs ih =>
    have hs : reflectionLegal (([g] : List (Instruction N)).map interpret) := by
      intro a ha
      have he : a=interpret g := by simpa using ha
      subst a
      exact hw _ (by simp)
    have ht : reflectionLegal (gs.map interpret) := by
      intro a ha
      exact hw a (List.mem_cons_of_mem _ ha)
    exact legal_append _ _ (expandSpecialRotation_legal g hs) (ih ht)

/-- This predicate excludes the general rotate constructor. -/
def isFixed {N : ℕ} : Instruction N → Prop
  | .rotate _ _ => False
  | _ => True

def Fixed {N : ℕ} (w : List (Instruction N)) : Prop := ∀ g∈w,isFixed g

private theorem fixed_nil {N : ℕ} : Fixed ([] : List (Instruction N)) := by simp [Fixed]

private theorem fixed_append {N : ℕ} {u v : List (Instruction N)}
    (hu : Fixed u) (hv : Fixed v) : Fixed (u++v) := by
  intro g hg
  exact (List.mem_append.mp hg).elim (hu g) (hv g)

private theorem fixed_flatMap {N : ℕ} {I : Type*} (xs : List I)
    (f : I → List (Instruction N)) (hf : ∀ i∈xs,Fixed (f i)) : Fixed (xs.flatMap f) := by
  intro g hg
  obtain ⟨i,hi,hg⟩ := List.mem_flatMap.mp hg
  exact hf i hi g hg

private theorem fixed_adjoint {N : ℕ} {w : List (Instruction N)} (hw : Fixed w) :
    Fixed (wordAdjoint w) := by
  intro g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  have h := hw a (List.mem_reverse.mp ha)
  cases a <;> simp only [instructionAdjoint,isFixed] at h ⊢

private theorem fixed_rename {n N : ℕ} (f : Fin n → Fin N)
    {w : List (Instruction n)} (hw : Fixed w) : Fixed (renameWord f w) := by
  intro g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  have h := hw a ha
  cases a <;> simp only [rename,isFixed] at h ⊢

theorem expandWord_eq_of_fixed {N : ℕ} {w : List (Instruction N)} (hw : Fixed w) :
    expandWord w=w := by
  induction w with
  | nil => rfl
  | cons g gs ih =>
    have hg := hw g (by simp)
    have ht : Fixed gs := fun a ha => hw a (List.mem_cons_of_mem _ ha)
    have he : expandSpecialRotation g=[g] := by
      cases g <;> simp_all [isFixed,expandSpecialRotation]
    change expandSpecialRotation g++expandWord gs=g::gs
    rw [he,ih ht]
    rfl

private theorem toffoli_fixed {N : ℕ} (a b t : Fin N) : Fixed (toffoliInstructions a b t) := by
  simp [Fixed,toffoliInstructions,isFixed]

private theorem fold_fixed {N : ℕ} (f : Fin N) (cs ws : List (Fin N)) :
    Fixed (andFoldInstructions f cs ws) := by
  induction cs generalizing f ws with
  | nil => cases ws <;> exact fixed_nil
  | cons c cs ih =>
    cases ws with
    | nil => exact fixed_nil
    | cons w ws => exact fixed_append (toffoli_fixed f c w) (ih w ws)

private theorem ladder_fixed {N : ℕ} (S ws : List (Fin N)) :
    Fixed (andLadderInstructions S ws) := by
  unfold andLadderInstructions
  cases S with
  | nil => exact fixed_nil
  | cons a S =>
    cases S with
    | nil => exact fixed_nil
    | cons b cs =>
      cases activeWorks (a::b::cs) ws with
      | nil => exact fixed_nil
      | cons w ww => exact fixed_append (toffoli_fixed a b w) (fold_fixed w cs ww)

private theorem flip_fixed {N : ℕ} (ws : List (Fin N)) : Fixed (flipInstructions ws) := by
  intro g hg
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hg
  trivial

private theorem node_fixed {n L : ℕ} (node : BooleanNode n) (h : n<L) :
    Fixed (TaylorBooleanInstructions.nodeInstructions node h) := by
  cases node with
  | constant b => cases b <;> simp [TaylorBooleanInstructions.nodeInstructions,Fixed,isFixed]
  | neg a => simp [TaylorBooleanInstructions.nodeInstructions,Fixed,isFixed]
  | xor a b => simp [TaylorBooleanInstructions.nodeInstructions,Fixed,isFixed]
  | conj a b =>
    by_cases hab : a=b
    · simp [TaylorBooleanInstructions.nodeInstructions,hab,Fixed,isFixed]
    · simpa only [TaylorBooleanInstructions.nodeInstructions,if_neg hab] using toffoli_fixed _ _ _

private theorem computeInto_fixed {m n L : ℕ} (g : BooleanDAG m n) (h : m+n≤L) :
    Fixed (TaylorBooleanInstructions.computeInto g h) := by
  induction g generalizing L with
  | nil => exact fixed_nil
  | @snoc n g node ih => exact fixed_append (ih (by omega)) (node_fixed node (by omega))

private theorem produce_fixed {m n o : ℕ} (g : BooleanDAG m n) (out : Fin o → Fin (m+n)) :
    Fixed (TaylorBooleanInstructions.produce g out) := by
  have hc : Fixed (TaylorBooleanInstructions.compute g o) := computeInto_fixed g (by omega)
  have hp : Fixed (TaylorBooleanInstructions.copy m n o out) := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    trivial
  exact fixed_append (fixed_append hc hp) (fixed_adjoint hc)

private theorem arithmetic_fixed {M b : ℕ} (p : BooleanDAGWord M b) :
    Fixed (ClockNativeInstructions.arithmetic p) := fixed_rename _ (produce_fixed p.graph p.output)

private theorem compute_fixed (b : ℕ) : Fixed (ClockNativeInstructions.comparisonCompute b) := by
  apply fixed_flatMap
  intro i _
  simp [Fixed,isFixed]

private theorem hadamards_fixed (b : ℕ) : Fixed (ClockNativeInstructions.comparisonHadamards b) := by
  intro g hg
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
  trivial

private theorem mask_fixed (b : ℕ) (i : Fin b) : Fixed (ClockNativeInstructions.comparisonMask b i) :=
  flip_fixed _

private theorem expanded_pair_fixed {N : ℕ} (c t : Fin N) :
    Fixed (expandWord (ClockNativeInstructions.pairInstructions c t)) := by
  norm_num [expandWord,ClockNativeInstructions.pairInstructions,expandSpecialRotation,
    positiveWord,negativeWord,zWord,Fixed,isFixed]

private theorem expanded_pair_length {N : ℕ} (c t : Fin N) :
    (expandWord (ClockNativeInstructions.pairInstructions c t)).length=12 := by
  norm_num [expandWord,ClockNativeInstructions.pairInstructions,expandSpecialRotation,
    positiveWord,negativeWord,zWord]

private theorem expanded_subset_fixed {N : ℕ} (S ws : List (Fin N)) (t : Fin N) :
    Fixed (expandWord (ClockNativeInstructions.subsetInstructions S ws t)) := by
  cases S with
  | nil => norm_num [ClockNativeInstructions.subsetInstructions,expandWord,expandSpecialRotation,
      minusWord,zWord,Fixed,isFixed]
  | cons a S =>
    simp only [ClockNativeInstructions.subsetInstructions,expandWord_append,
      expandWord_eq_of_fixed (ladder_fixed (a::S) ws),
      expandWord_eq_of_fixed (fixed_adjoint (ladder_fixed (a::S) ws))]
    exact fixed_append (fixed_append (ladder_fixed _ _) (expanded_pair_fixed _ _))
      (fixed_adjoint (ladder_fixed _ _))

private theorem expanded_term_fixed (b : ℕ) (i : Fin b) :
    Fixed (expandWord (ClockNativeInstructions.comparisonTerm b i)) := by
  simp only [ClockNativeInstructions.comparisonTerm,expandWord_append,
    expandWord_eq_of_fixed (mask_fixed b i),expandWord_eq_of_fixed (fixed_adjoint (mask_fixed b i))]
  exact fixed_append (fixed_append (mask_fixed b i) (expanded_subset_fixed _ _ _))
    (fixed_adjoint (mask_fixed b i))

private theorem expanded_phase_fixed (b : ℕ) :
    Fixed (expandWord (ClockNativeInstructions.comparisonPhase b)) := by
  have hm : Fixed (expandWord ([.rotate (q1ComparisonDummyWire b) (-1,0)] :
      List (Instruction (Q1ComparisonWires b)))) := by
    norm_num [expandWord,expandSpecialRotation,minusWord,zWord,Fixed,isFixed]
  simp only [ClockNativeInstructions.comparisonPhase,expandWord_append,expandWord_flatMap,
    expandWord_eq_of_fixed (compute_fixed b),
    expandWord_eq_of_fixed (fixed_adjoint (compute_fixed b))]
  exact fixed_append (fixed_append (fixed_append (compute_fixed b)
    (fixed_flatMap _ _ (fun i _ => expanded_term_fixed b i))) hm) (fixed_adjoint (compute_fixed b))

theorem comparison_fixed (b : ℕ) : Fixed (expandWord (ClockNativeInstructions.comparisonMean b)) := by
  simp only [ClockNativeInstructions.comparisonMean,expandWord_append,
    expandWord_eq_of_fixed (hadamards_fixed b),
    expandWord_eq_of_fixed (fixed_adjoint (hadamards_fixed b))]
  exact fixed_append (fixed_append (hadamards_fixed b) (expanded_phase_fixed b))
    (fixed_adjoint (hadamards_fixed b))

theorem expandWord_rename {n N : ℕ} (f : Fin n → Fin N) (w : List (Instruction n)) :
    expandWord (renameWord f w)=renameWord f (expandWord w) := by
  have hs (g : Instruction n) :
      expandSpecialRotation (rename f g)=renameWord f (expandSpecialRotation g) := by
    cases g with
    | rotate t z =>
      by_cases hi : z=(1,0) <;> by_cases hp : z=(0,1) <;>
        by_cases hn : z=(0,-1) <;> by_cases hm : z=(-1,0) <;>
        norm_num [rename,expandSpecialRotation,hi,hp,hn,hm,renameWord,positiveWord,negativeWord,minusWord,zWord]
    | cnot c t => rfl
    | x t => rfl
    | h t => rfl
    | t t => rfl
    | tadj t => rfl
  induction w with
  | nil => rfl
  | cons g gs ih =>
    change expandSpecialRotation (rename f g)++expandWord (renameWord f gs)=_
    rw [hs,ih,← renameWord_append]
    rfl

def meanInstructions {M b : ℕ} (p : BooleanDAGWord M b) :
    List (Instruction (q1ComputedMeanWires p)) := expandWord (ClockNativeInstructions.meanInstructions p)

theorem mean_fixed {M b : ℕ} (p : BooleanDAGWord M b) : Fixed (meanInstructions p) := by
  simp only [meanInstructions,ClockNativeInstructions.meanInstructions,expandWord_append,
    expandWord_eq_of_fixed (arithmetic_fixed p),
    expandWord_eq_of_fixed (fixed_adjoint (arithmetic_fixed p)),expandWord_rename]
  exact fixed_append (fixed_append (arithmetic_fixed p) (fixed_rename _ (comparison_fixed b)))
    (fixed_adjoint (arithmetic_fixed p))

private theorem flatMap_length {I J : Type*} (xs : List I) (f : I → List J) :
    (xs.flatMap f).length=(xs.map (fun i => (f i).length)).sum := by
  induction xs with
  | nil => rfl
  | cons i is ih => simp [List.flatMap_cons,ih]

private theorem subset_nonempty {N : ℕ} (S ws : List (Fin N)) (t : Fin N) (h : S≠[]) :
    ClockNativeInstructions.subsetInstructions S ws t=
      andLadderInstructions S ws ++
        ClockNativeInstructions.pairInstructions (TaylorFiniteInstructions.flagWire S t ws) t ++
        wordAdjoint (andLadderInstructions S ws) := by
  cases S <;> simp_all [ClockNativeInstructions.subsetInstructions]

private theorem expanded_term_length (b : ℕ) (i : Fin b) :
    (expandWord (ClockNativeInstructions.comparisonTerm b i)).length=32*i.val+44 := by
  have hs : q1ComparisonControls b i≠[] := by simp [q1ComparisonControls]
  have hbase : (ClockNativeInstructions.comparisonTerm b i).length=32*i.val+38 := by
    have he := congrArg List.length (ClockNativeInstructions.interpret_comparisonTerm b i)
    simp only [List.length_map] at he
    exact he.trans (q1_comparison_term_length b i)
  have hp (c t : Fin (Q1ComparisonWires b)) : (ClockNativeInstructions.pairInstructions c t).length=6 := rfl
  simp only [ClockNativeInstructions.comparisonTerm,subset_nonempty _ _ _ hs,
    List.length_append,wordAdjoint_length,hp] at hbase
  simp only [ClockNativeInstructions.comparisonTerm,subset_nonempty _ _ _ hs,
    expandWord_append,expandWord_eq_of_fixed (mask_fixed b i),
    expandWord_eq_of_fixed (fixed_adjoint (mask_fixed b i)),
    expandWord_eq_of_fixed (ladder_fixed _ _),
    expandWord_eq_of_fixed (fixed_adjoint (ladder_fixed _ _)),
    List.length_append,wordAdjoint_length,expanded_pair_length]
  omega

private theorem term_sum (b : ℕ) : (∑ i : Fin b, (32*i.val+44))=16*b^2+28*b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [ih]
    ring

theorem comparison_length (b : ℕ) :
    (expandWord (ClockNativeInstructions.comparisonMean b)).length=16*b^2+34*b+10 := by
  have hc : (ClockNativeInstructions.comparisonCompute b).length=2*b := by
    rw [ClockNativeInstructions.comparisonCompute,flatMap_length]
    simp [Nat.mul_comm]
  have hh : (ClockNativeInstructions.comparisonHadamards b).length=b := by
    simp [ClockNativeInstructions.comparisonHadamards]
  have ht : ((List.finRange b).flatMap
      (fun i => expandWord (ClockNativeInstructions.comparisonTerm b i))).length=16*b^2+28*b := by
    rw [flatMap_length]
    simp_rw [expanded_term_length]
    rw [← List.ofFn_eq_map,List.sum_ofFn]
    exact term_sum b
  simp only [ClockNativeInstructions.comparisonMean,ClockNativeInstructions.comparisonPhase,
    expandWord_append,expandWord_flatMap,expandWord_eq_of_fixed (compute_fixed b),
    expandWord_eq_of_fixed (fixed_adjoint (compute_fixed b)),
    expandWord_eq_of_fixed (hadamards_fixed b),
    expandWord_eq_of_fixed (fixed_adjoint (hadamards_fixed b)),List.length_append,
    wordAdjoint_length,hc,hh,ht]
  have hm : (expandWord ([.rotate (q1ComparisonDummyWire b) (-1,0)] :
      List (Instruction (Q1ComparisonWires b)))).length=10 := by
    norm_num [expandWord,expandSpecialRotation,minusWord,zWord]
  rw [hm]
  ring

theorem mean_length {M b : ℕ} (p : BooleanDAGWord M b) :
    (meanInstructions p).length=2*(booleanDAGSteps p.graph p.output).length+16*b^2+34*b+10 := by
  have ha : (ClockNativeInstructions.arithmetic p).length=(booleanDAGSteps p.graph p.output).length := by
    rw [ClockNativeInstructions.arithmetic,renameWord_length,TaylorBooleanInstructions.produce_length_eq]
  simp only [meanInstructions,ClockNativeInstructions.meanInstructions,expandWord_append,
    expandWord_eq_of_fixed (arithmetic_fixed p),
    expandWord_eq_of_fixed (fixed_adjoint (arithmetic_fixed p)),expandWord_rename,
    List.length_append,renameWord_length,wordAdjoint_length,comparison_length,ha]
  ring

def physicalInstructions {M b : ℕ} (p : BooleanDAGWord M b) (s : ℕ) :
    List (Instruction (q1ComputedMeanWires p+s)) := TaylorPrefixLift.prefixWord s (meanInstructions p)

theorem physical_fixed {M b : ℕ} (p : BooleanDAGWord M b) (s : ℕ) : Fixed (physicalInstructions p s) :=
  fixed_rename _ (mean_fixed p)

theorem physical_matrix {M b : ℕ} (p : BooleanDAGWord M b) (s : ℕ) :
    program (physicalInstructions p s)=program (ClockNativeInstructions.physicalInstructions p s) := by
  have he : physicalInstructions p s=expandWord (ClockNativeInstructions.physicalInstructions p s) := by
    unfold physicalInstructions ClockNativeInstructions.physicalInstructions
      TaylorPrefixLift.prefixWord meanInstructions
    exact (expandWord_rename _ _).symm
  rw [he,expandWord_matrix]

theorem physical_run {M b : ℕ} (p : BooleanDAGWord M b) (s : ℕ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (q1ComputedMeanWires p+s))) :
    Run 1 (reflectionCompile ((physicalInstructions p s).map interpret)) ψ=
      Run 1 (reflectionCompile ((ClockNativeInstructions.physicalInstructions p s).map interpret)) ψ := by
  simp only [run_reflectionCompile]
  change program (physicalInstructions p s)*ᵥψ=
    program (ClockNativeInstructions.physicalInstructions p s)*ᵥψ
  rw [physical_matrix]

theorem physical_legal {M b : ℕ} (p : BooleanDAGWord M b) (s : ℕ) :
    reflectionLegal ((physicalInstructions p s).map interpret) :=
  TaylorInstructionEmbedding.renameWord_legal _ _
    (expandWord_legal _ (ClockNativeInstructions.meanInstructions_legal p))

theorem physical_resources {M b : ℕ} (p : BooleanDAGWord M b) (s : ℕ) :
    Fixed (physicalInstructions p s) ∧ reflectionLegal ((physicalInstructions p s).map interpret) ∧
      (physicalInstructions p s).length≤60*p.nodes+16*b^2+36*b+10 ∧
      QueryCount (reflectionCompile ((physicalInstructions p s).map interpret))=0 ∧
      GateCount (reflectionCompile ((physicalInstructions p s).map interpret))=
        (physicalInstructions p s).length := by
  refine ⟨physical_fixed p s,physical_legal p s,?_,queryCount_reflectionCompile _,?_⟩
  · rw [physicalInstructions,TaylorPrefixLift.prefixWord_length,mean_length]
    have hb := (TaylorBooleanInstructions.resources p.graph p.output).2.1
    rw [TaylorBooleanInstructions.produce_length_eq] at hb
    omega
  · rw [gateCount_reflectionCompile,List.length_map]

theorem physical_inverse {M b : ℕ} (p : BooleanDAGWord M b) (s : ℕ) :
    Fixed (wordAdjoint (physicalInstructions p s)) ∧
      reflectionLegal ((wordAdjoint (physicalInstructions p s)).map interpret) ∧
      (wordAdjoint (physicalInstructions p s)).length=(physicalInstructions p s).length ∧
      QueryCount (reflectionCompile ((wordAdjoint (physicalInstructions p s)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (physicalInstructions p s)).map interpret))=
        (physicalInstructions p s).length ∧
      program (wordAdjoint (physicalInstructions p s))=(program (physicalInstructions p s))ᴴ := by
  refine ⟨fixed_adjoint (physical_fixed p s),?_,wordAdjoint_length _,queryCount_reflectionCompile _,?_,?_⟩
  · rw [interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (physical_legal p s)
  · rw [gateCount_reflectionCompile,List.length_map,wordAdjoint_length]
  · unfold program
    rw [interpret_wordAdjoint,reflectionAdjoint_matrix _ (physical_legal p s)]

def clockInstructions (q m d b : ℕ) (primitive : Bool) (s : ℕ) :
    List (Instruction (q1ComputedMeanWires (clockWeightProgram q m d b primitive)+s)) :=
  physicalInstructions (clockWeightProgram q m d b primitive) s

theorem clock_resources (q m d b : ℕ) (primitive : Bool) (s : ℕ) :
    Fixed (clockInstructions q m d b primitive s) ∧
      reflectionLegal ((clockInstructions q m d b primitive s).map interpret) ∧
      (clockInstructions q m d b primitive s).length≤
        60*clockWeightNodeBound q m d b primitive+16*b^2+36*b+10 ∧
      QueryCount (reflectionCompile ((clockInstructions q m d b primitive s).map interpret))=0 ∧
      GateCount (reflectionCompile ((clockInstructions q m d b primitive s).map interpret))=
        (clockInstructions q m d b primitive s).length := by
  have hr := physical_resources (clockWeightProgram q m d b primitive) s
  have hn := clock_weight_nodes q m d b primitive
  refine ⟨hr.1,hr.2.1,?_,hr.2.2.2.1,hr.2.2.2.2⟩
  have hb := hr.2.2.1
  change (physicalInstructions (clockWeightProgram q m d b primitive) s).length≤_
  omega

theorem clock_no_rotate (q m d b : ℕ) (primitive : Bool) (s : ℕ)
    (t : Fin (q1ComputedMeanWires (clockWeightProgram q m d b primitive)+s)) (z : GaussianRat) :
    Instruction.rotate t z∉clockInstructions q m d b primitive s := by
  intro h
  exact (clock_resources q m d b primitive s).1 (.rotate t z) h

/-- Exact same weighted clock block, now emitted entirely in the discrete alphabet. -/
theorem clock_blockEncoding (q m d b : ℕ) (hd : Odd d) (primitive : Bool) (s : ℕ) :
    let p := clockWeightProgram q m d b primitive
    BlockEncoding
      (TensorGate (Matrix.diagonal (fun x : Reg q =>
        (thresholdWeight b (rationalClockWeight q m d primitive x) : ℂ)))
        (1 : Matrix (Reg s) (Reg s) ℂ))
      (relabelGate (q1ComputedMeanPhysicalToFiber p s)
        (program (clockInstructions q m d b primitive s)))
      (encodingFiber (ZeroStr (q1ComputedMeanAuxWires p)))
      (encodingFiber (ZeroStr (q1ComputedMeanAuxWires p))) 1 0 := by
  dsimp only
  change BlockEncoding _ (relabelGate _
    (program (physicalInstructions (clockWeightProgram q m d b primitive) s))) _ _ 1 0
  rw [physical_matrix]
  exact ClockNativeInstructions.clock_blockEncoding q m d b hd primitive s

end QuantumAlgorithmResearch.DenseHistory.ClockNativeDiscrete
