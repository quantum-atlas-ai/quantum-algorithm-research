import QuantumAlgorithmResearch.RitzQuantumAccess.Q1EntryMatrix
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContext
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

open Matrix QuantumAlgorithmResearch.RitzQuantumAccess
open scoped Classical BigOperators
set_option autoImplicit false

example (q : ℕ) (e : Fin 4 ↪ Fin q) (s : Reg q) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1EntryLabelFrame e s) ∧ Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1EntryMatrixFrame e s) :=
  q1_entry_frames_isometry q e s

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_entry_frames_isometry

example (q : ℕ) (e : Fin 4 ↪ Fin q) (s : Reg q) (k : Fin 2 × Fin 2) :
    Run 1 (reflectionCompile (q1EntryRowSteps e)) (Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s (0,0) k)) =
      (1/2 : ℂ) • ∑ i : Fin 2 × Fin 2, Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s i k) :=
  q1_entry_row_prepare q e s k

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_entry_row_prepare

example (q : ℕ) (e : Fin 4 ↪ Fin q) (s : Reg q) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2 × Fin 2)) :
    Run 1 (reflectionCompile (q1EntryRowSteps e))
      (∑ k, ψ k • Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s (0,0) k)) =
      (1/2 : ℂ) • ∑ p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2), ψ p.2 • Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s p.1 p.2) :=
  q1_entry_row_coherent q e s ψ

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_entry_row_coherent

example (q : ℕ) (e : Fin 4 ↪ Fin q) (s : Reg q) (i k : Fin 2 × Fin 2) :
    Run 1 (reflectionCompile (q1EntrySwapSteps e)) (Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s i k)) =
      Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s k i) :=
  q1_entry_swap_basis q e s i k

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_entry_swap_basis

example (q : ℕ) (e : Fin 4 ↪ Fin q)
    (gs : List (ReflectionGate q)) (hgs : reflectionLegal gs) :
    let ws := q1EntryMatrixSteps e gs
    reflectionLegal ws ∧ ws.length=gs.length+10 ∧ QueryCount (reflectionCompile ws)=0 ∧
      GateCount (reflectionCompile ws)=ws.length ∧ reflectionProgramMatrix ws ∈ Matrix.unitaryGroup (Reg q) ℂ :=
  q1_entry_matrix_resources q e gs hgs

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_entry_matrix_resources

example (q : ℕ) (e : Fin 4 ↪ Fin q) (s : Reg q)
    (gs : List (ReflectionGate q)) (S : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hentry : (q1EntryLabelFrame e s)ᴴ * reflectionProgramMatrix gs * q1EntryLabelFrame e s =
      Matrix.diagonal (fun p => S p.1 p.2)) :
    (q1EntryMatrixFrame e s)ᴴ * reflectionProgramMatrix (q1EntryMatrixSteps e gs) * q1EntryMatrixFrame e s =
      (fun i k => S i k/4) :=
  q1_entry_matrix_corner q e s gs S hentry

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_entry_matrix_corner


private def labels : Fin 4 ↪ Fin 7 :=
  ⟨fun j => ⟨j.val+1+(if j.val<2 then 0 else 1),by have := j.isLt; split_ifs <;> omega⟩,by
    intro i j h
    apply Fin.ext
    have hh := congrArg (fun z : Fin 7 => z.val) h
    dsimp only at hh
    split_ifs at hh <;> omega⟩
private def dirty : Reg 7 := fun _ => true

example : (q1EntryMatrixSteps labels []).length = 10 := by
  have h := (q1_entry_matrix_resources 7 labels [] (by intro g hg; cases hg)).2.1
  simpa using h
example : Run 1 (reflectionCompile (q1EntrySwapSteps labels))
    (Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput labels dirty (0,1) (1,0))) =
    Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput labels dirty (1,0) (0,1)) :=
  q1_entry_swap_basis 7 labels dirty (0,1) (1,0)

private def phase (i : Fin 2 × Fin 2) : ℂ := if i.1=1 then -1 else 1
private theorem phase_basis (q : ℕ) (e : Fin 4 ↪ Fin q) (s : Reg q) (i k : Fin 2 × Fin 2) :
    Run 1 (reflectionCompile [Sum.inl (e 0,PauliZ)]) (Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s i k)) =
      phase i • Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s i k) := by
  change ApplyGate (wireGate q (e 0) PauliZ) (Qatlib.Foundations.PureStateMath.Ket (q1EntryLabelInput e s i k)) = _
  have ha : q1EntryLabelInput e s i k (e 0) = decide (i.1=1) := by
    simpa [q1EntryLabelInput,q1FormedEntryBits] using
      (wire_context_extend 4 q e s).1 (q1FormedEntryBits i k) 0
  rw [applyGate_wireGate_ket]
  by_cases hi : i.1=1
  · have hv : q1EntryLabelInput e s i k (e 0)=true := by simpa [hi] using ha
    have hu : Function.update (q1EntryLabelInput e s i k) (e 0) true = q1EntryLabelInput e s i k := by
      simpa only [hv] using Function.update_eq_self (e 0) (q1EntryLabelInput e s i k)
    simp [PauliZ,hv,hu,phase,hi]
  · have hv : q1EntryLabelInput e s i k (e 0)=false := by simpa [hi] using ha
    have hu : Function.update (q1EntryLabelInput e s i k) (e 0) false = q1EntryLabelInput e s i k := by
      simpa only [hv] using Function.update_eq_self (e 0) (q1EntryLabelInput e s i k)
    simp [PauliZ,hv,hu,phase,hi]
private theorem phase_corner (q : ℕ) (e : Fin 4 ↪ Fin q) (s : Reg q) :
    (q1EntryLabelFrame e s)ᴴ * reflectionProgramMatrix [Sum.inl (e 0,PauliZ)] *q1EntryLabelFrame e s =
      (Matrix.diagonal (fun p => phase p.1) :
        Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ) := by
  have hm : reflectionProgramMatrix [Sum.inl (e 0,PauliZ)] * q1EntryLabelFrame e s =
      q1EntryLabelFrame e s * (Matrix.diagonal (fun p => phase p.1) :
        Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ) := by
    ext x p
    rw [Matrix.mul_diagonal]
    have hb := congrFun (phase_basis q e s p.1 p.2) x
    rw [run_reflectionCompile] at hb
    simpa [Matrix.mul_apply,q1EntryLabelFrame,ApplyGate,Matrix.mulVec,
      dotProduct,Qatlib.Foundations.PureStateMath.Ket,Pi.smul_apply,smul_eq_mul,mul_comm] using hb
  have he : (q1EntryLabelFrame e s)ᴴ*q1EntryLabelFrame e s=1 := (q1_entry_frames_isometry q e s).1
  have hc := congrArg (fun V : Matrix (Reg q) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ =>
    ((q1EntryLabelFrame e s)ᴴ * V :
      Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ)) hm
  simpa only [←Matrix.mul_assoc,he,Matrix.one_mul] using hc

-- A row-dependent phase is nonsymmetric; swapped off-diagonals must differ.
example : ((q1EntryMatrixFrame labels dirty)ᴴ *
    reflectionProgramMatrix (q1EntryMatrixSteps labels [Sum.inl (labels 0,PauliZ)]) *
    q1EntryMatrixFrame labels dirty) (0,0) (1,0) = (1/4 : ℂ) := by
  have h := q1_entry_matrix_corner 7 labels dirty [Sum.inl (labels 0,PauliZ)]
    (fun i _ => phase i) (phase_corner 7 labels dirty)
  have hv := congrFun (congrFun h (0,0)) (1,0)
  norm_num [phase] at hv
  exact hv
example : ((q1EntryMatrixFrame labels dirty)ᴴ *
    reflectionProgramMatrix (q1EntryMatrixSteps labels [Sum.inl (labels 0,PauliZ)]) *
    q1EntryMatrixFrame labels dirty) (1,0) (0,0) = -(1/4 : ℂ) := by
  have h := q1_entry_matrix_corner 7 labels dirty [Sum.inl (labels 0,PauliZ)]
    (fun i _ => phase i) (phase_corner 7 labels dirty)
  have hv := congrFun (congrFun h (1,0)) (0,0)
  norm_num [phase] at hv
  exact hv
