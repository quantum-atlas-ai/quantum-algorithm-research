import QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlWhole
import QuantumAlgorithmResearch.DenseHistory.TaylorPrefixLift
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
open Qatlib.Concepts.BlockEncoding.EncodingCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Finite predicate control of an actual known word, with arbitrary coherent
source/passive input. The body is placed on the low N of N+k old wires.
The outer wire is the predicate flag, initially zero; the one new AND scratch
is the existing Whole scratch. The finite compute word is X, CNOT, or the
literal fifteen-tag Toffoli. Aliased double controls use one real CNOT.

The selected matrix below is a proof object, never an executed constructor.
The full output estimate includes any error in the outer flag. Only the
ideal body is used to prove exact predicate uncomputation. The real inverse
compute propagates the complete Whole residual by its actual unitarity.
No reset of an approximately evolved wire is performed or assumed.

All zero-time/empty-body cases retain the actual compute and inverse compute
words and their charges. This file does not build a Pauli source, common
workspace, pulse list, variable-time signal, or a fixed-alphabet compiler.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.FinitePredicateControl

open Matrix TaylorFiniteInstructions
open scoped Classical BigOperators Matrix.Norms.L2Operator

inductive Guard (k : ℕ) where
  | always
  | bit (i : Fin k)
  | both (i j : Fin k)
  deriving DecidableEq, Repr

def Guard.enabled {k : ℕ} : Guard k → Reg k → Bool
  | .always, _ => true
  | .bit i, x => x i
  | .both i j, x => x i && x j

def Guard.computeCost {k : ℕ} : Guard k → ℕ
  | .always => 1
  | .bit _ => 1
  | .both i j => if i = j then 1 else 15

def sourceRead (N k : ℕ) (x : Reg (N+k)) : Reg N := (regAppendEquiv N k x).1
def passiveRead (N k : ℕ) (x : Reg (N+k)) : Reg k := (regAppendEquiv N k x).2

/-- The actual old passive address, before adding the outer and AND wires. -/
def passiveWire (N : ℕ) {k : ℕ} (i : Fin k) : Fin (N+k) := Fin.natAdd N i

@[simp] theorem passiveRead_wire (N : ℕ) {k : ℕ} (x : Reg (N+k)) (i : Fin k) :
    passiveRead N k x i = x (passiveWire N i) := rfl

private theorem passiveWire_injective (N k : ℕ) :
    Function.Injective (passiveWire N : Fin k → Fin (N+k)) := by
  intro i j hij
  apply Fin.ext
  have hv := congrArg Fin.val hij
  change N+i.val=N+j.val at hv
  omega

/-- Computation on outer+old; its last prefix spectator will be the new AND. -/
def computePrefix (N : ℕ) {k : ℕ} : Guard k → List (Instruction (N+k+1))
  | .always => [.x 0]
  | .bit i => [.cnot (passiveWire N i).succ 0]
  | .both i j => if i=j then [.cnot (passiveWire N i).succ 0]
      else toffoliInstructions (passiveWire N i).succ (passiveWire N j).succ 0

def computeWord (N : ℕ) {k : ℕ} (g : Guard k) : List (Instruction (N+k+2)) :=
  TaylorPrefixLift.prefixWord 1 (computePrefix N g)

def prefixBody {N : ℕ} (k : ℕ) (word : List (Instruction N)) :
    List (Instruction (N+k)) := TaylorPrefixLift.prefixWord k word

/-- All executed components read only the finite guard, word and precision. -/
def guardedWord {N k : ℕ} (g : Guard k) (word : List (Instruction N)) (b : ℕ) :
    List (Instruction (N+k+2)) :=
  computeWord N g ++ FiniteKnownControlWord.controlWord (prefixBody k word) b ++
    wordAdjoint (computeWord N g)

def inverseWord {N k : ℕ} (g : Guard k) (word : List (Instruction N)) (b : ℕ) :
    List (Instruction (N+k+2)) := wordAdjoint (guardedWord g word b)

private theorem x_single_legal (L : ℕ) (t : Fin L) :
    reflectionLegal (([.x t] : List (Instruction L)).map interpret) := by
  intro a ha
  have he : a=Sum.inl (t,PauliX) := by simpa [interpret] using ha
  subst a
  exact pauliX_unitary

private theorem cnot_single_legal (L : ℕ) (c t : Fin L) (hct : c≠t) :
    reflectionLegal (([.cnot c t] : List (Instruction L)).map interpret) := by
  intro a ha
  have he : a=Sum.inr (c,t) := by simpa [interpret] using ha
  subst a
  exact hct

theorem computePrefix_legal (N : ℕ) {k : ℕ} (g : Guard k) :
    reflectionLegal ((computePrefix N g).map interpret) := by
  cases g with
  | always => exact x_single_legal _ _
  | bit i => exact cnot_single_legal _ _ _ (Fin.succ_ne_zero _)
  | both i j =>
    by_cases hij : i=j
    · simpa only [computePrefix,if_pos hij] using
        cnot_single_legal (N+k+1) (passiveWire N i).succ 0 (Fin.succ_ne_zero _)
    · have hc : (passiveWire N i).succ ≠ (passiveWire N j).succ := by
        intro h
        exact hij (passiveWire_injective N k (Fin.succ_injective _ h))
      rw [computePrefix,if_neg hij,interpret_toffoliInstructions]
      exact (local_toffoli_fifteen_exact (N+k+1) _ _ 0 hc
        (Fin.succ_ne_zero _) (Fin.succ_ne_zero _)).2.1

theorem computePrefix_length (N : ℕ) {k : ℕ} (g : Guard k) :
    (computePrefix N g).length = g.computeCost := by
  cases g with
  | always => rfl
  | bit i => rfl
  | both i j =>
    by_cases hij : i=j <;>
      simp [computePrefix,Guard.computeCost,hij,toffoliInstructions_length]

theorem computeWord_legal (N : ℕ) {k : ℕ} (g : Guard k) :
    reflectionLegal ((computeWord N g).map interpret) :=
  (TaylorPrefixLift.prefixWord_resources 1 _ (computePrefix_legal N g)).1

theorem computeWord_length (N : ℕ) {k : ℕ} (g : Guard k) :
    (computeWord N g).length = g.computeCost := by
  rw [computeWord,TaylorPrefixLift.prefixWord_length,computePrefix_length]

private theorem prefix_body_legal {N : ℕ} (k : ℕ) (word : List (Instruction N))
    (hw : reflectionLegal (word.map interpret)) :
    reflectionLegal ((prefixBody k word).map interpret) :=
  (TaylorPrefixLift.prefixWord_resources k word hw).1

private theorem legal_append {L : ℕ} (u v : List (Instruction L))
    (hu : reflectionLegal (u.map interpret)) (hv : reflectionLegal (v.map interpret)) :
    reflectionLegal ((u++v).map interpret) := by
  rw [List.map_append,reflectionLegal_append]
  exact ⟨hu,hv⟩

theorem guardedWord_legal {N k : ℕ} (g : Guard k) (word : List (Instruction N)) (b : ℕ) :
    reflectionLegal ((guardedWord g word b).map interpret) := by
  have hi : reflectionLegal ((wordAdjoint (computeWord N g)).map interpret) := by
    rw [interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (computeWord_legal N g)
  exact legal_append _ _ (legal_append _ _ (computeWord_legal N g)
    (FiniteKnownControlWord.controlWord_legal _ b)) hi

private theorem wire_x_basis (L : ℕ) (t : Fin L) (x : Reg L) :
    ApplyGate (wireGate L t PauliX) (Qatlib.Foundations.PureStateMath.Ket x)=Qatlib.Foundations.PureStateMath.Ket (Function.update x t (!(x t))) := by
  rw [applyGate_wireGate_ket]
  cases ht : x t <;> simp [PauliX,permMatrix]

/-- Literal finite predicate computation, on every dirty outer+old basis state. -/
theorem computePrefix_basis (N : ℕ) {k : ℕ} (g : Guard k) (x : Reg (N+k+1)) :
    FiniteKnownControlWord.matrix (computePrefix N g) *ᵥ Qatlib.Foundations.PureStateMath.Ket x =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x 0
        (x 0 ^^ g.enabled (passiveRead N k (FiniteKnownControlReference.oldRead (N+k) x)))) := by
  cases g with
  | always =>
    simpa [ApplyGate,FiniteKnownControlWord.matrix,computePrefix,reflectionProgramMatrix,interpret,
      reflectionGateMatrix,Guard.enabled] using wire_x_basis (N+k+1) 0 x
  | bit i =>
    simpa [ApplyGate,FiniteKnownControlWord.matrix,computePrefix,reflectionProgramMatrix,interpret,
      reflectionGateMatrix,Guard.enabled,passiveRead_wire,passiveWire,
      FiniteKnownControlReference.oldRead] using
      applyGate_cnotGate_ket (N+k+1) (passiveWire N i).succ 0 (Fin.succ_ne_zero _) x
  | both i j =>
    by_cases hij : i=j
    · subst j
      simpa [ApplyGate,FiniteKnownControlWord.matrix,computePrefix,reflectionProgramMatrix,interpret,
        reflectionGateMatrix,Guard.enabled,passiveRead_wire,passiveWire,
        FiniteKnownControlReference.oldRead] using
        applyGate_cnotGate_ket (N+k+1) (passiveWire N i).succ 0 (Fin.succ_ne_zero _) x
    · have hc : (passiveWire N i).succ ≠ (passiveWire N j).succ := by
        intro h
        exact hij (passiveWire_injective N k (Fin.succ_injective _ h))
      simpa only [ApplyGate,FiniteKnownControlWord.matrix,computePrefix,if_neg hij,
        interpret_toffoliInstructions,run_reflectionCompile,Guard.enabled,
        passiveRead_wire,FiniteKnownControlReference.oldRead] using
        (local_toffoli_fifteen_exact (N+k+1) _ _ 0 hc
          (Fin.succ_ne_zero _) (Fin.succ_ne_zero _)).2.2 x

/-- Proof-side embedding of a complete old register with its actual outer bit. -/
noncomputable def flagFrame (G : ℕ) (f : Reg G → Bool) :
    Matrix (Reg (G+1)) (Reg G) ℂ :=
  fun x d => if x=FiniteKnownControlReference.join G (f d) d then 1 else 0

theorem flagFrame_entry (G : ℕ) (f : Reg G → Bool) (x : Reg (G+1)) (d : Reg G) :
    flagFrame G f x d =
      if FiniteKnownControlReference.oldRead G x=d then (if x 0=f d then 1 else 0) else 0 := by
  simp only [flagFrame,FiniteKnownControlReference.eq_join_iff]
  split_ifs <;> simp_all

theorem flagFrame_ket (G : ℕ) (f : Reg G → Bool) (d : Reg G) :
    flagFrame G f *ᵥ Qatlib.Foundations.PureStateMath.Ket d = Qatlib.Foundations.PureStateMath.Ket (FiniteKnownControlReference.join G (f d) d) := by
  funext x
  simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,flagFrame]

theorem flagFrame_isometry (G : ℕ) (f : Reg G → Bool) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (flagFrame G f) := by
  have hinj : Function.Injective (fun d => FiniteKnownControlReference.join G (f d) d) := by
    intro d e he
    simpa only [FiniteKnownControlReference.oldRead_join] using
      congrArg (FiniteKnownControlReference.oldRead G) he
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry
  ext d e
  by_cases hde : d=e
  · subst e
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,flagFrame]
  · have hn : FiniteKnownControlReference.join G (f d) d ≠
        FiniteKnownControlReference.join G (f e) e := fun he => hde (hinj he)
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,flagFrame,Ne.symm hn,hde]

noncomputable def filledFrame (N : ℕ) {k : ℕ} (g : Guard k) :
    Matrix (Reg (N+k+1)) (Reg (N+k)) ℂ :=
  flagFrame (N+k) (fun d => g.enabled (passiveRead N k d))

/-- Both additional physical wires start at zero. All N+k old bits are free. -/
noncomputable def inputFrame (N k : ℕ) : Matrix (Reg (N+k+2)) (Reg (N+k)) ℂ :=
  FiniteKnownControlWord.cleanFrame (N+k) * flagFrame (N+k) (fun _ => false)

theorem inputFrame_isometry (N k : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (inputFrame N k) := by
  have hJ : (FiniteKnownControlWord.cleanFrame (N+k))ᴴ *
      FiniteKnownControlWord.cleanFrame (N+k)=1 :=
    FiniteKnownControlWord.cleanFrame_isometry (N+k)
  have hF : (flagFrame (N+k) (fun _ => false))ᴴ * flagFrame (N+k) (fun _ => false)=1 :=
    flagFrame_isometry (N+k) _
  change (FiniteKnownControlWord.cleanFrame (N+k) * flagFrame (N+k) (fun _ => false))ᴴ *
    (FiniteKnownControlWord.cleanFrame (N+k) * flagFrame (N+k) (fun _ => false))=1
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (FiniteKnownControlWord.cleanFrame (N+k))ᴴ,
    hJ,Matrix.one_mul,hF]

/-- The physical two-zero input point; all original and passive wires remain free. -/
noncomputable def inputPoint (N k : ℕ) (d : Reg (N+k)) : Reg (N+k+2) :=
  FiniteKnownControlWord.cleanPoint (N+k) (FiniteKnownControlReference.join (N+k) false d)

theorem inputFrame_ket (N k : ℕ) (d : Reg (N+k)) :
    inputFrame N k *ᵥ Qatlib.Foundations.PureStateMath.Ket d=Qatlib.Foundations.PureStateMath.Ket (inputPoint N k d) := by
  rw [inputFrame,← Matrix.mulVec_mulVec,flagFrame_ket,FiniteKnownControlWord.cleanFrame_ket]
  rfl

theorem inputPoint_outer (N k : ℕ) (d : Reg (N+k)) :
    inputPoint N k d (FiniteKnownControlWord.outer (N+k))=false := by
  change FiniteKnownControlWord.cleanPoint (N+k)
    (FiniteKnownControlReference.join (N+k) false d) (Fin.castAdd 1 (0 : Fin (N+k+1)))=false
  rw [FiniteKnownControlWord.cleanPoint_prefix,FiniteKnownControlReference.join_zero]

theorem inputPoint_old (N k : ℕ) (d : Reg (N+k)) (i : Fin (N+k)) :
    inputPoint N k d (FiniteKnownControlWord.oldWire i)=d i := by
  change FiniteKnownControlWord.cleanPoint (N+k)
    (FiniteKnownControlReference.join (N+k) false d) (Fin.castAdd 1 i.succ)=d i
  rw [FiniteKnownControlWord.cleanPoint_prefix,FiniteKnownControlReference.join_succ]

theorem inputPoint_work (N k : ℕ) (d : Reg (N+k)) :
    inputPoint N k d (FiniteKnownControlWord.work (N+k))=false :=
  FiniteKnownControlWord.cleanPoint_work _ _

private theorem matrix_eq_of_kets {O I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix O I ℂ) (h : ∀ d, A *ᵥ Qatlib.Foundations.PureStateMath.Ket d=B *ᵥ Qatlib.Foundations.PureStateMath.Ket d) : A=B := by
  ext x d
  have hh := congrFun (h d) x
  simpa [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using hh

theorem computePrefix_frame (N : ℕ) {k : ℕ} (g : Guard k) :
    FiniteKnownControlWord.matrix (computePrefix N g) *
      flagFrame (N+k) (fun _ => false) = filledFrame N g := by
  apply matrix_eq_of_kets
  intro d
  rw [← Matrix.mulVec_mulVec,flagFrame_ket,computePrefix_basis,filledFrame,flagFrame_ket]
  congr 1
  apply (FiniteKnownControlReference.physical_eq_iff (N+k) _ _).mpr
  constructor
  · simp
  · funext i
    simp [FiniteKnownControlReference.oldRead]

theorem compute_frame (N : ℕ) {k : ℕ} (g : Guard k) :
    FiniteKnownControlWord.matrix (computeWord N g) * inputFrame N k =
      FiniteKnownControlWord.cleanFrame (N+k) * filledFrame N g := by
  have hc := FiniteKnownControlWord.prefix_intertwining (computePrefix N g)
    (computePrefix_legal N g)
  change FiniteKnownControlWord.matrix (computeWord N g) *
    FiniteKnownControlWord.cleanFrame (N+k) =
    FiniteKnownControlWord.cleanFrame (N+k) *
      FiniteKnownControlWord.matrix (computePrefix N g) at hc
  change FiniteKnownControlWord.matrix (computeWord N g) *
    (FiniteKnownControlWord.cleanFrame (N+k) * flagFrame (N+k) (fun _ => false))=_
  rw [← Matrix.mul_assoc,hc,Matrix.mul_assoc,computePrefix_frame]

theorem uncompute_frame (N : ℕ) {k : ℕ} (g : Guard k) :
    FiniteKnownControlWord.matrix (wordAdjoint (computeWord N g)) *
      (FiniteKnownControlWord.cleanFrame (N+k) * filledFrame N g) = inputFrame N k := by
  have hu := reflectionProgramMatrix_unitary _ (computeWord_legal N g)
  rw [FiniteKnownControlWord.matrix_wordAdjoint _ (computeWord_legal N g),
    ← compute_frame N g,← Matrix.mul_assoc]
  change (FiniteKnownControlWord.matrix (computeWord N g))ᴴ *
    FiniteKnownControlWord.matrix (computeWord N g) * inputFrame N k=_
  rw [show (FiniteKnownControlWord.matrix (computeWord N g))ᴴ *
    FiniteKnownControlWord.matrix (computeWord N g)=1 from hu.1,Matrix.one_mul]

/-- Complete prefix-body entry: every passive coordinate is a spectator. -/
theorem prefixBody_entry {N : ℕ} (k : ℕ) (word : List (Instruction N))
    (hw : reflectionLegal (word.map interpret)) (x y : Reg (N+k)) :
    FiniteKnownControlWord.matrix (prefixBody k word) x y =
      if passiveRead N k x=passiveRead N k y then
        FiniteKnownControlWord.matrix word (sourceRead N k x) (sourceRead N k y) else 0 := by
  rw [FiniteKnownControlWord.matrix,prefixBody,TaylorPrefixLift.prefixWord_matrix k word hw]
  change FiniteKnownControlWord.matrix word (sourceRead N k x) (sourceRead N k y) *
    (1 : Matrix (Reg k) (Reg k) ℂ) (passiveRead N k x) (passiveRead N k y)=_
  simp only [Matrix.one_apply]
  split_ifs <;> simp

/-- Semantic predicate SELECT on the same physical old reader; never executed. -/
noncomputable def selectedMatrix {N k : ℕ} (g : Guard k) (word : List (Instruction N)) :
    Matrix (Reg (N+k)) (Reg (N+k)) ℂ :=
  fun x y => if g.enabled (passiveRead N k y) then
    FiniteKnownControlWord.matrix (prefixBody k word) x y else
    (1 : Matrix (Reg (N+k)) (Reg (N+k)) ℂ) x y

theorem selectedMatrix_enabled {N k : ℕ} (g : Guard k) (word : List (Instruction N))
    (x y : Reg (N+k)) (hy : g.enabled (passiveRead N k y)=true) :
    selectedMatrix g word x y=FiniteKnownControlWord.matrix (prefixBody k word) x y := by
  simp [selectedMatrix,hy]

theorem selectedMatrix_disabled {N k : ℕ} (g : Guard k) (word : List (Instruction N))
    (x y : Reg (N+k)) (hy : g.enabled (passiveRead N k y)=false) :
    selectedMatrix g word x y=(1 : Matrix (Reg (N+k)) (Reg (N+k)) ℂ) x y := by
  simp [selectedMatrix,hy]

theorem selectedMatrix_passive {N k : ℕ} (g : Guard k) (word : List (Instruction N))
    (hw : reflectionLegal (word.map interpret)) (x y : Reg (N+k))
    (hxy : passiveRead N k x≠passiveRead N k y) : selectedMatrix g word x y=0 := by
  have hn : x≠y := fun he => hxy (congrArg (passiveRead N k) he)
  simp [selectedMatrix,prefixBody_entry k word hw x y,hxy,hn]

private theorem mul_flagFrame_entry (G : ℕ) (A : Matrix (Reg (G+1)) (Reg (G+1)) ℂ)
    (f : Reg G → Bool) (x : Reg (G+1)) (d : Reg G) :
    (A * flagFrame G f) x d=A x (FiniteKnownControlReference.join G (f d) d) := by
  simp [Matrix.mul_apply,flagFrame,mul_ite]

private theorem flagFrame_mul_entry (G : ℕ) (f : Reg G → Bool)
    (B : Matrix (Reg G) (Reg G) ℂ) (x : Reg (G+1)) (d : Reg G) :
    (flagFrame G f * B) x d =
      if x 0=f (FiniteKnownControlReference.oldRead G x) then
        B (FiniteKnownControlReference.oldRead G x) d else 0 := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (FiniteKnownControlReference.oldRead G x)]
  · rw [flagFrame_entry]
    split_ifs <;> simp_all
  · intro z _ hz
    simp [flagFrame_entry,Ne.symm hz]
  · simp

/-- Strong ideal law: only proven passive preservation is used to keep the
computed predicate label consistent with the output source amplitudes. -/
theorem controlled_filled {N k : ℕ} (g : Guard k) (word : List (Instruction N))
    (hw : reflectionLegal (word.map interpret)) :
    FiniteKnownControlReference.controlLift (N+k)
        (FiniteKnownControlWord.matrix (prefixBody k word)) * filledFrame N g =
      filledFrame N g * selectedMatrix g word := by
  ext x y
  rw [filledFrame,mul_flagFrame_entry,flagFrame_mul_entry,
    FiniteKnownControlReference.controlLift_entry,
    FiniteKnownControlReference.join_zero,FiniteKnownControlReference.oldRead_join]
  by_cases hg : g.enabled (passiveRead N k (FiniteKnownControlReference.oldRead (N+k) x)) =
      g.enabled (passiveRead N k y)
  · simp only [hg,selectedMatrix]
  · have hp : passiveRead N k (FiniteKnownControlReference.oldRead (N+k) x) ≠
        passiveRead N k y := fun he => hg (congrArg g.enabled he)
    have ho : FiniteKnownControlReference.oldRead (N+k) x ≠ y := by
      intro he
      exact hp (congrArg (passiveRead N k) he)
    have hz : FiniteKnownControlWord.matrix (prefixBody k word)
        (FiniteKnownControlReference.oldRead (N+k) x) y=0 := by
      rw [prefixBody_entry k word hw,if_neg hp]
    simp [selectedMatrix,hz,ho]

theorem selectedMatrix_unitary {N k : ℕ} (g : Guard k) (word : List (Instruction N))
    (hw : reflectionLegal (word.map interpret)) :
    selectedMatrix g word ∈ Matrix.unitaryGroup (Reg (N+k)) ℂ :=
  FiniteKnownControlWord.reference_unitary_of_intertwining _ _ _
    (FiniteKnownControlReference.controlLift_unitary (N+k) _
      (reflectionProgramMatrix_unitary _ (prefix_body_legal k word hw)))
    (flagFrame_isometry (N+k) _) (controlled_filled g word hw)

theorem ideal_uncompute {N k : ℕ} (g : Guard k) (word : List (Instruction N))
    (hw : reflectionLegal (word.map interpret)) :
    FiniteKnownControlWord.matrix (wordAdjoint (computeWord N g)) *
        (FiniteKnownControlWord.cleanFrame (N+k) *
          (FiniteKnownControlReference.controlLift (N+k)
            (FiniteKnownControlWord.matrix (prefixBody k word)) * filledFrame N g)) =
      inputFrame N k * selectedMatrix g word := by
  rw [controlled_filled g word hw]
  calc
    _ = (FiniteKnownControlWord.matrix (wordAdjoint (computeWord N g)) *
        (FiniteKnownControlWord.cleanFrame (N+k) * filledFrame N g)) *
          selectedMatrix g word := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [uncompute_frame]

private theorem actual_product {N k : ℕ} (g : Guard k) (word : List (Instruction N)) (b : ℕ) :
    FiniteKnownControlWord.matrix (guardedWord g word b) * inputFrame N k =
      FiniteKnownControlWord.matrix (wordAdjoint (computeWord N g)) *
        (FiniteKnownControlWord.matrix (FiniteKnownControlWord.controlWord (prefixBody k word) b) *
          (FiniteKnownControlWord.cleanFrame (N+k) * filledFrame N g)) := by
  rw [guardedWord,FiniteKnownControlWord.matrix_append,FiniteKnownControlWord.matrix_append]
  simp only [Matrix.mul_assoc]
  rw [compute_frame]

/-- Exact restoration of the added AND scratch, on arbitrary outer+old input.
The reference is the actual finite-precision Whole reference; it is not the
ideal selectedMatrix. In particular this does not assert exact flag reset. -/
theorem guarded_clean_intertwining {N k : ℕ} (g : Guard k)
    (word : List (Instruction N)) (b : ℕ) (hw : reflectionLegal (word.map interpret)) :
    FiniteKnownControlWord.matrix (guardedWord g word b) *
        FiniteKnownControlWord.cleanFrame (N+k) =
      FiniteKnownControlWord.cleanFrame (N+k) *
        ((FiniteKnownControlWord.matrix (computePrefix N g))ᴴ *
          (FiniteKnownControlWhole.referenceWord (prefixBody k word) b *
            FiniteKnownControlWord.matrix (computePrefix N g))) := by
  have hc := FiniteKnownControlWord.prefix_intertwining (computePrefix N g)
    (computePrefix_legal N g)
  have hb := FiniteKnownControlWhole.controlWord_intertwining (prefixBody k word) b
    (prefix_body_legal k word hw)
  have hi : FiniteKnownControlWord.matrix (wordAdjoint (computeWord N g)) *
      FiniteKnownControlWord.cleanFrame (N+k) =
        FiniteKnownControlWord.cleanFrame (N+k) *
          (FiniteKnownControlWord.matrix (computePrefix N g))ᴴ := by
    rw [FiniteKnownControlWord.matrix_wordAdjoint _ (computeWord_legal N g)]
    exact FiniteKnownControlWord.adjoint_intertwining _ _ _
      (reflectionProgramMatrix_unitary _ (computeWord_legal N g))
      (reflectionProgramMatrix_unitary _ (computePrefix_legal N g)) hc
  have hm := FiniteKnownControlWord.compose_intertwining _ _ _ _ _ hc hb
  have hall := FiniteKnownControlWord.compose_intertwining _ _ _ _ _ hm hi
  simpa only [guardedWord,computeWord,FiniteKnownControlWord.matrix_append,Matrix.mul_assoc] using hall

/-- All physical output coordinates, for arbitrary coherent source+passive
input. Any real outer-flag leakage is included in this norm residual. -/
theorem guarded_output_error {N k : ℕ} (g : Guard k) (word : List (Instruction N)) (b : ℕ)
    (hw : reflectionLegal (word.map interpret)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (N+k))) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (guardedWord g word b) *ᵥ (inputFrame N k *ᵥ ψ) -
        inputFrame N k *ᵥ (selectedMatrix g word *ᵥ ψ))‖ ≤
      (4*(FiniteKnownControlWhole.rotationCount (prefixBody k word) : ℝ)/(2 : ℝ)^b) *
        ‖toEuclidean_fromVec ψ‖ := by
  have he := FiniteKnownControlWhole.controlWord_output_error (prefixBody k word) b
    (prefix_body_legal k word hw) (filledFrame N g *ᵥ ψ)
  have hf : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (filledFrame N g) := flagFrame_isometry (N+k) _
  rw [isometry_mulVec_norm hf] at he
  have hi := congrArg (fun M => M *ᵥ ψ) (ideal_uncompute g word hw)
  have ha := congrArg (fun M => M *ᵥ ψ) (actual_product g word b)
  simp only [← Matrix.mulVec_mulVec] at ha hi
  rw [ha,← hi,← Matrix.mulVec_sub]
  have hu : FiniteKnownControlWord.matrix (wordAdjoint (computeWord N g)) ∈
      Matrix.unitaryGroup (Reg (N+k+2)) ℂ := by
    have hiw : reflectionLegal ((wordAdjoint (computeWord N g)).map interpret) := by
      rw [interpret_wordAdjoint]
      exact reflectionAdjoint_legal _ (computeWord_legal N g)
    exact reflectionProgramMatrix_unitary _ hiw
  change ‖toEuclidean_fromVec
    (ApplyGate (FiniteKnownControlWord.matrix (wordAdjoint (computeWord N g))) _)‖ ≤ _
  rw [norm_applyGate_of_mem_unitaryGroup hu]
  exact he

/-- Physical resource statements do not need any semantic success premise. -/
theorem guarded_length_le {N k : ℕ} (g : Guard k) (word : List (Instruction N)) (b : ℕ) :
    (guardedWord g word b).length ≤ 31*word.length+2*g.computeCost := by
  have hb := FiniteKnownControlWord.controlWord_length_le (prefixBody k word) b
  have hp : (prefixBody k word).length=word.length :=
    TaylorPrefixLift.prefixWord_length k word
  rw [hp] at hb
  simp only [guardedWord,List.length_append,wordAdjoint_length,computeWord_length]
  omega

theorem resources {N k : ℕ} (g : Guard k) (word : List (Instruction N)) (b : ℕ) :
    reflectionLegal ((guardedWord g word b).map interpret) ∧
      QueryCount (reflectionCompile ((guardedWord g word b).map interpret))=0 ∧
      GateCount (reflectionCompile ((guardedWord g word b).map interpret)) ≤
        31*word.length+2*g.computeCost := by
  refine ⟨guardedWord_legal g word b,queryCount_reflectionCompile _,?_⟩
  rw [gateCount_reflectionCompile,List.length_map]
  exact guarded_length_le g word b

theorem single_guard_cost {N k : ℕ} (i : Fin k) (word : List (Instruction N)) (b : ℕ) :
    (guardedWord (.bit i) word b).length ≤ 31*word.length+2 :=
  guarded_length_le (.bit i) word b

theorem always_guard_cost {N k : ℕ} (word : List (Instruction N)) (b : ℕ) :
    (guardedWord (Guard.always : Guard k) word b).length ≤ 31*word.length+2 :=
  guarded_length_le .always word b

theorem double_guard_cost {N k : ℕ} (i j : Fin k) (word : List (Instruction N)) (b : ℕ) :
    (guardedWord (.both i j) word b).length ≤ 31*word.length+30 := by
  have hh := guarded_length_le (.both i j) word b
  by_cases hij : i=j
  · subst j
    simp only [Guard.computeCost,ite_true] at hh
    omega
  · simpa only [Guard.computeCost,if_neg hij] using hh

theorem inverse_resources {N k : ℕ} (g : Guard k) (word : List (Instruction N)) (b : ℕ) :
    reflectionLegal ((inverseWord g word b).map interpret) ∧
      (inverseWord g word b).length=(guardedWord g word b).length ∧
      QueryCount (reflectionCompile ((inverseWord g word b).map interpret))=0 ∧
      GateCount (reflectionCompile ((inverseWord g word b).map interpret)) ≤
        31*word.length+2*g.computeCost := by
  refine ⟨?_,wordAdjoint_length _,queryCount_reflectionCompile _,?_⟩
  · rw [inverseWord,interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (guardedWord_legal g word b)
  · rw [gateCount_reflectionCompile,List.length_map,inverseWord,wordAdjoint_length]
    exact guarded_length_le g word b

theorem inverse_matrix {N k : ℕ} (g : Guard k) (word : List (Instruction N)) (b : ℕ) :
    FiniteKnownControlWord.matrix (inverseWord g word b)=
      (FiniteKnownControlWord.matrix (guardedWord g word b))ᴴ :=
  FiniteKnownControlWord.matrix_wordAdjoint _ (guardedWord_legal g word b)

end QuantumAlgorithmResearch.DenseHistory.FinitePredicateControl
