import QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlCanonicalDiscrete
import QuantumAlgorithmResearch.DenseHistory.FinitePauliControlPrefix
import Qatlib.Concepts.GateVocabulary.GateVocab.GateVocabulary
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.HspRecovery.Reduction.GradientOracle
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Exact paid marking of the actual false readout sector.
The physical order is [AE flag, D old physical bits].  The readout address
is an old bit r, at physical r.succ, and is distinct from the AE flag.
The five literal tags act correctly on the entire physical space, with no
clean old-work premise and no additional scratch or supplied oracle law.
The minus sign on (AE=true, readout=false) is retained exactly.

This bounded component does not construct an AE circuit or a preparation.
Validation is recorded with the source PR.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PaidReadoutMark

open Matrix Qatlib TaylorFiniteInstructions
open FiniteKnownControlWord FiniteKnownControlReference
open scoped Classical BigOperators Matrix.Norms.L2Operator

def aeFlag (D : ℕ) : Fin (D+1) := 0

def readoutWire {D : ℕ} (r : Fin D) : Fin (D+1) := r.succ

theorem aeFlag_ne_readout {D : ℕ} (r : Fin D) : aeFlag D ≠ readoutWire r :=
  Ne.symm (Fin.succ_ne_zero r)

/-- Only finite tags and the actual old readout address enter this producer. -/
def instructions {D : ℕ} (r : Fin D) : List (Instruction (D+1)) :=
  [.x r.succ, .h r.succ, .cnot 0 r.succ, .h r.succ, .x r.succ]

def inverseInstructions {D : ℕ} (r : Fin D) : List (Instruction (D+1)) :=
  wordAdjoint (instructions r)

theorem instructions_length {D : ℕ} (r : Fin D) : (instructions r).length=5 := rfl

theorem inverse_eq {D : ℕ} (r : Fin D) : inverseInstructions r=instructions r := rfl

theorem instructions_legal {D : ℕ} (r : Fin D) :
    reflectionLegal ((instructions r).map interpret) := by
  intro g hg
  have he : g=Sum.inl (r.succ,PauliX) ∨
      g=Sum.inl (r.succ,Hadamard) ∨ g=Sum.inr ((0 : Fin (D+1)),r.succ) := by
    simpa [instructions,interpret,or_assoc,or_left_comm,or_comm] using hg
  rcases he with rfl | rfl | rfl
  · exact pauliX_unitary
  · exact hadamard_unitary
  · exact Ne.symm (Fin.succ_ne_zero r)

theorem instructions_unitary {D : ℕ} (r : Fin D) :
    matrix (instructions r) ∈ Matrix.unitaryGroup (Reg (D+1)) ℂ :=
  reflectionProgramMatrix_unitary _ (instructions_legal r)

/-- Proof specification only.  It is not read by instructions. -/
def phase {D : ℕ} (r : Fin D) (x : Reg (D+1)) : ℂ :=
  if x 0 && !(x r.succ) then -1 else 1

noncomputable def target {D : ℕ} (r : Fin D) :
    Matrix (Reg (D+1)) (Reg (D+1)) ℂ := Matrix.diagonal (phase r)

private def readoutSign (b : Bool) : ℂ := if b then 1 else -1

private noncomputable def oldMark {D : ℕ} (r : Fin D) : Matrix (Reg D) (Reg D) ℂ :=
  Matrix.diagonal (fun x => readoutSign (x r))

private def basisWord {D : ℕ} (r : Fin D) : List (Instruction D) := [.x r,.h r]

private theorem basisWord_legal {D : ℕ} (r : Fin D) :
    reflectionLegal ((basisWord r).map interpret) := by
  intro g hg
  have he : g=Sum.inl (r,PauliX) ∨ g=Sum.inl (r,Hadamard) := by
    simpa [basisWord,interpret] using hg
  rcases he with rfl | rfl
  · exact pauliX_unitary
  · exact hadamard_unitary

private theorem basisWord_matrix {D : ℕ} (r : Fin D) :
    matrix (basisWord r)=wireGate D r (Hadamard*PauliX) := by
  simp only [matrix,basisWord,List.map_cons,List.map_nil,interpret,
    reflectionProgramMatrix,reflectionGateMatrix,Matrix.one_mul]
  exact wireGate_mul D r Hadamard PauliX

private theorem qubit_conjugation :
    (Hadamard*PauliX)ᴴ*PauliX*(Hadamard*PauliX)=
      Matrix.diagonal readoutSign := by
  have hx : PauliXᴴ=PauliX := permMatrix_conjTranspose Bool.not_not
  rw [Matrix.conjTranspose_mul,hx,hadamard_conjTranspose]
  calc
    _ = PauliX*(Hadamard*PauliX*Hadamard)*PauliX := by
      simp only [Matrix.mul_assoc]
    _ = PauliX*PauliZ*PauliX := by rw [Qatlib.Concepts.GateVocabulary.GateVocab.hadamard_x_conjugation]
    _ = _ := by
      ext b c
      cases b <;> cases c <;>
        simp [Matrix.mul_apply,PauliX,PauliZ,permMatrix,readoutSign]

private theorem wire_diagonal {D : ℕ} (r : Fin D) (f : Bool → ℂ) :
    wireGate D r (Matrix.diagonal f)=Matrix.diagonal (fun x : Reg D => f (x r)) := by
  ext x y
  rw [wireGate_apply]
  by_cases hxy : x=y
  · subst y
    simp
  · by_cases hs : ∀ k : Fin D,k≠r → x k=y k
    · have hr : x r≠y r := by
        intro he
        apply hxy
        funext k
        by_cases hk : k=r
        · subst k
          exact he
        · exact hs k hk
      simp [hxy,hr]
    · simp [hxy,hs]

private theorem basisWord_conjugation {D : ℕ} (r : Fin D) :
    (matrix (basisWord r))ᴴ*wireGate D r PauliX*matrix (basisWord r)=oldMark r := by
  rw [basisWord_matrix,wireGate_conjTranspose,wireGate_mul,wireGate_mul,
    qubit_conjugation,wire_diagonal]
  rfl

private theorem instructions_sandwich {D : ℕ} (r : Fin D) :
    instructions r=
      (FinitePauliControlPrefix.prependWord (basisWord r) ++
        FiniteKnownControlDiscrete.oldCtrlXword r) ++
      wordAdjoint (FinitePauliControlPrefix.prependWord (basisWord r)) := rfl

private theorem relabel_adjoint {I J : Type*} (e : I ≃ J) (U : Matrix I I ℂ) :
    relabelGate e Uᴴ=(relabelGate e U)ᴴ := by
  ext x y
  rfl

/-- Complete matrix law in the actual AE-flag/old-register reader. -/
theorem reader_matrix {D : ℕ} (r : Fin D) :
    relabelGate (FinitePauliControlPrefix.readEquiv D) (matrix (instructions r))=
      controlOracle (Matrix.diagonal (fun x : Reg D => if x r then (1:ℂ) else -1)) := by
  let p := FinitePauliControlPrefix.prependWord (basisWord r)
  have hp : reflectionLegal (p.map interpret) :=
    FinitePauliControlPrefix.prependWord_legal _ (basisWord_legal r)
  have hpm : relabelGate (FinitePauliControlPrefix.readEquiv D) (matrix p)=
      parallelOracle (J:=Bool) (matrix (basisWord r)) :=
    FinitePauliControlPrefix.prependWord_matrix _ (basisWord_legal r)
  have hcm : matrix (FiniteKnownControlDiscrete.oldCtrlXword r)=
      controlLift D (wireGate D r PauliX) :=
    FiniteKnownControlCanonicalDiscrete.xReference_eq_gateReference r
  have hcr : relabelGate (FinitePauliControlPrefix.readEquiv D)
      (matrix (FiniteKnownControlDiscrete.oldCtrlXword r))=
      controlOracle (wireGate D r PauliX) := by
    rw [hcm,controlLift_read]
  have hU : matrix (basisWord r) ∈ Matrix.unitaryGroup (Reg D) ℂ :=
    reflectionProgramMatrix_unitary _ (basisWord_legal r)
  calc
    _ = (parallelOracle (J:=Bool) (matrix (basisWord r)))ᴴ*
        controlOracle (wireGate D r PauliX)*
        parallelOracle (J:=Bool) (matrix (basisWord r)) := by
      rw [instructions_sandwich,matrix_append,matrix_append,matrix_wordAdjoint _ hp]
      rw [Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul,Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul,
        relabel_adjoint,hpm,hcr]
      simp only [Matrix.mul_assoc]
    _ = controlOracle (oldMark r) := by
      rw [Qatlib.Concepts.HspRecovery.ReductionCore.controlled_sandwich _ _ hU,basisWord_conjugation]
    _ = _ := rfl

private theorem matrix_controlLift {D : ℕ} (r : Fin D) :
    matrix (instructions r)=controlLift D (oldMark r) := by
  have hh := congrArg (fun U => relabelGate (FinitePauliControlPrefix.readEquiv D).symm U)
    (reader_matrix r)
  simpa only [controlLift,oldMark,readoutSign,relabelGate_relabelGate] using hh

/-- Every matrix entry, without a clean-bit or product-input condition. -/
theorem matrix_eq_target {D : ℕ} (r : Fin D) : matrix (instructions r)=target r := by
  rw [matrix_controlLift]
  ext x y
  rw [controlLift_entry]
  by_cases hxy : x=y
  · subst y
    cases h0 : x 0 <;> cases hr : x r.succ <;>
      simp [oldMark,readoutSign,target,phase,oldRead,h0,hr]
  · by_cases h0 : x 0=y 0
    · have ho : oldRead D x≠oldRead D y := by
        intro he
        exact hxy ((physical_eq_iff D x y).mpr ⟨h0,he⟩)
      simp [oldMark,target,hxy,h0,ho]
    · simp [target,hxy,h0]

theorem matrix_entry {D : ℕ} (r : Fin D) (x y : Reg (D+1)) :
    matrix (instructions r) x y=if x=y then phase r x else 0 := by
  rw [matrix_eq_target]
  rfl

/-- All old physical bits may be dirty or entangled with the AE flag. -/
theorem action {D : ℕ} (r : Fin D) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (D+1))) :
    ApplyGate (matrix (instructions r)) ψ=fun x => phase r x*ψ x := by
  rw [matrix_eq_target]
  funext x
  simp [ApplyGate,target,Matrix.mulVec,dotProduct,Matrix.diagonal_apply]

theorem run_action {D : ℕ} (r : Fin D) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (D+1))) :
    Run 1 (reflectionCompile ((instructions r).map interpret)) ψ=
      fun x => (if x 0 && !(x r.succ) then (-1:ℂ) else 1)*ψ x := by
  rw [run_reflectionCompile]
  exact action r ψ

/-- Joint-state form retains every old coordinate and arbitrary entanglement. -/
theorem run_joint {D : ℕ} (r : Fin D) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × Reg D)) :
    Run 1 (reflectionCompile ((instructions r).map interpret))
        (relabelState (FinitePauliControlPrefix.readEquiv D).symm ψ)=
      relabelState (FinitePauliControlPrefix.readEquiv D).symm
        (fun p => (if p.1 && !(p.2 r) then (-1:ℂ) else 1)*ψ p) := by
  rw [run_action]
  funext x
  rfl

theorem self_adjoint {D : ℕ} (r : Fin D) :
    (matrix (instructions r))ᴴ=matrix (instructions r) := by
  have hh := matrix_wordAdjoint (instructions r) (instructions_legal r)
  have he : wordAdjoint (instructions r)=instructions r := rfl
  rw [he] at hh
  exact hh.symm

theorem inverse_matrix {D : ℕ} (r : Fin D) :
    matrix (inverseInstructions r)=(matrix (instructions r))ᴴ :=
  matrix_wordAdjoint _ (instructions_legal r)

theorem resources {D : ℕ} (r : Fin D) :
    reflectionLegal ((instructions r).map interpret) ∧ (instructions r).length=5 ∧
      QueryCount (reflectionCompile ((instructions r).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions r).map interpret))=5 := by
  refine ⟨instructions_legal r,instructions_length r,queryCount_reflectionCompile _,?_⟩
  rw [gateCount_reflectionCompile,List.length_map,instructions_length]

theorem inverse_resources {D : ℕ} (r : Fin D) :
    reflectionLegal ((inverseInstructions r).map interpret) ∧
      (inverseInstructions r).length=5 ∧
      QueryCount (reflectionCompile ((inverseInstructions r).map interpret))=0 ∧
      GateCount (reflectionCompile ((inverseInstructions r).map interpret))=5 := by
  rw [inverse_eq]
  exact resources r

end QuantumAlgorithmResearch.DenseHistory.PaidReadoutMark
