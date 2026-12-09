import QuantumAlgorithmResearch.DenseHistory.FinitePauliCentral
import QuantumAlgorithmResearch.DenseHistory.TaylorInstructionEmbedding
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
Actual three-wire signed-Pauli placement into arbitrary physical registers.
The finite producers rename actual tags through a computable injection.
The complete basis/matrix laws consume the existing context program and the
central basis laws, with arbitrary initial work/data/spectator contents.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.FinitePauliPlacement

open Matrix TaylorFiniteInstructions TaylorInstructionEmbedding

open scoped Classical BigOperators

/-- Three actual distinct physical addresses, not newly allocated wires. -/
def placement {N : ℕ} (c e t : Fin N) (hce : c≠e) (hct : c≠t) (het : e≠t) :
    Fin 3 ↪ Fin N where
  toFun i := ![c,e,t] i
  inj' := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

@[simp] theorem placement_zero {N : ℕ} (c e t : Fin N)
    (hce : c≠e) (hct : c≠t) (het : e≠t) : placement c e t hce hct het 0=c := rfl

@[simp] theorem placement_one {N : ℕ} (c e t : Fin N)
    (hce : c≠e) (hct : c≠t) (het : e≠t) : placement c e t hce hct het 1=e := rfl

@[simp] theorem placement_two {N : ℕ} (c e t : Fin N)
    (hce : c≠e) (hct : c≠t) (het : e≠t) : placement c e t hce hct het 2=t := rfl

/-- The ordinary word has c as a real, untouched spectator. -/
def ordinary {N : ℕ} (c e t : Fin N) (hce : c≠e) (hct : c≠t) (het : e≠t)
    (p : Pauli1) (negative : Bool) : List (Instruction N) :=
  renameWord (placement c e t hce hct het) (FinitePauliCentral.ordinary p negative)

def controlled {N : ℕ} (c e t : Fin N) (hce : c≠e) (hct : c≠t) (het : e≠t)
    (p : Pauli1) (negative : Bool) : List (Instruction N) :=
  renameWord (placement c e t hce hct het) (FinitePauliCentral.controlled p negative)

theorem ordinary_legal {N : ℕ} (c e t : Fin N) (hce : c≠e) (hct : c≠t) (het : e≠t)
    (p : Pauli1) (negative : Bool) :
    reflectionLegal ((ordinary c e t hce hct het p negative).map interpret) :=
  renameWord_legal _ _ (FinitePauliCentral.ordinary_legal p negative)

theorem controlled_legal {N : ℕ} (c e t : Fin N) (hce : c≠e) (hct : c≠t) (het : e≠t)
    (p : Pauli1) (negative : Bool) :
    reflectionLegal ((controlled c e t hce hct het p negative).map interpret) :=
  renameWord_legal _ _ (FinitePauliCentral.controlled_legal p negative)

theorem ordinary_length {N : ℕ} (c e t : Fin N) (hce : c≠e) (hct : c≠t) (het : e≠t)
    (p : Pauli1) (negative : Bool) :
    (ordinary c e t hce hct het p negative).length=
      FinitePauliCentral.pauliCost false p+(if negative then 4 else 0) := by
  rw [ordinary,renameWord_length,FinitePauliCentral.ordinary_length]

theorem controlled_length {N : ℕ} (c e t : Fin N) (hce : c≠e) (hct : c≠t) (het : e≠t)
    (p : Pauli1) (negative : Bool) :
    (controlled c e t hce hct het p negative).length=
      FinitePauliCentral.pauliCost true p+(if negative then 3 else 0) := by
  rw [controlled,renameWord_length,FinitePauliCentral.controlled_length]

theorem controlled_length_le {N : ℕ} (c e t : Fin N)
    (hce : c≠e) (hct : c≠t) (het : e≠t) (p : Pauli1) (negative : Bool) :
    (controlled c e t hce hct het p negative).length≤
      19*FinitePauliCentral.support p+3*(if negative then 1 else 0) := by
  rw [controlled,renameWord_length]
  exact FinitePauliCentral.controlled_length_le p negative

def read {N : ℕ} (c e t : Fin N) (x : Reg N) : Reg 3 :=
  FinitePauliCentral.bits (x c) (x e) (x t)

private theorem context_read_self {N : ℕ} (c e t : Fin N)
    (hce : c≠e) (hct : c≠t) (het : e≠t) (x : Reg N) :
    wireContextExtend (placement c e t hce hct het) x (read c e t x)=x := by
  let f := placement c e t hce hct het
  have hr (i : Fin 3) : read c e t x i=x (f i) := by
    fin_cases i <;> rfl
  funext j
  by_cases hj : ∃ i, f i=j
  · obtain ⟨i,rfl⟩ := hj
    exact ((wire_context_extend 3 N f x).1 (read c e t x) i).trans (hr i)
  · exact (wire_context_extend 3 N f x).2.1 (read c e t x) j hj

private theorem read_target_update {N : ℕ} (c e t : Fin N) (x : Reg N) (b : Bool) :
    FinitePauliCentral.bits (x c) (x e) b=Function.update (read c e t x) 2 b := by
  funext i
  fin_cases i <;> simp [read,FinitePauliCentral.bits,Function.update]

private theorem context_target {N : ℕ} (c e t : Fin N)
    (hce : c≠e) (hct : c≠t) (het : e≠t) (x : Reg N) (b : Bool) :
    wireContextExtend (placement c e t hce hct het) x
      (FinitePauliCentral.bits (x c) (x e) b)=Function.update x t b := by
  rw [read_target_update,← wire_context_update,
    context_read_self,placement_two]

private theorem context_smul {a N : ℕ} (f : Fin a ↪ Fin N) (x : Reg N)
    (z : ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg a)) :
    wireContextEmbed f x (z • ψ)=z • wireContextEmbed f x ψ := by
  simp [wireContextEmbed,Finset.smul_sum,smul_smul]

/-- Exact global ordinary action on every basis register. Only t can change;
all spectator/work bits and both distinct named controls retain their values. -/
theorem ordinary_basis {N : ℕ} (c e t : Fin N)
    (hce : c≠e) (hct : c≠t) (het : e≠t) (p : Pauli1) (negative : Bool) (x : Reg N) :
    Run 1 (reflectionCompile ((ordinary c e t hce hct het p negative).map interpret)) (Qatlib.Foundations.PureStateMath.Ket x)=
      FinitePauliCentral.signedPhase p negative (x e) (x t) •
        Qatlib.Foundations.PureStateMath.Ket (Function.update x t (FinitePauliCentral.selectedBit p (x e) (x t))) := by
  have h := context_program (placement c e t hce hct het) x
    (FinitePauliCentral.ordinary p negative) (FinitePauliCentral.ordinary_legal p negative)
    (Qatlib.Foundations.PureStateMath.Ket (read c e t x))
  have hl :
      Run 1 (reflectionCompile ((FinitePauliCentral.ordinary p negative).map interpret))
        (Qatlib.Foundations.PureStateMath.Ket (read c e t x))=
      FinitePauliCentral.signedPhase p negative (x e) (x t) •
        Qatlib.Foundations.PureStateMath.Ket (FinitePauliCentral.bits (x c) (x e)
          (FinitePauliCentral.selectedBit p (x e) (x t))) := by
    simpa only [run_reflectionCompile,read,FinitePauliCentral.act,
      FinitePauliCentral.wordMatrix] using
      FinitePauliCentral.ordinary_basis p negative (x c) (x e) (x t)
  rw [hl,context_smul] at h
  simp only [wire_context_ket] at h
  rw [context_read_self,context_target] at h
  exact h

/-- Exact global controlled action on arbitrary dirty/entangled input sectors. -/
theorem controlled_basis {N : ℕ} (c e t : Fin N)
    (hce : c≠e) (hct : c≠t) (het : e≠t) (p : Pauli1) (negative : Bool) (x : Reg N) :
    Run 1 (reflectionCompile ((controlled c e t hce hct het p negative).map interpret)) (Qatlib.Foundations.PureStateMath.Ket x)=
      FinitePauliCentral.signedPhase p negative (x c && x e) (x t) •
        Qatlib.Foundations.PureStateMath.Ket (Function.update x t (FinitePauliCentral.selectedBit p (x c && x e) (x t))) := by
  have h := context_program (placement c e t hce hct het) x
    (FinitePauliCentral.controlled p negative) (FinitePauliCentral.controlled_legal p negative)
    (Qatlib.Foundations.PureStateMath.Ket (read c e t x))
  have hl :
      Run 1 (reflectionCompile ((FinitePauliCentral.controlled p negative).map interpret))
        (Qatlib.Foundations.PureStateMath.Ket (read c e t x))=
      FinitePauliCentral.signedPhase p negative (x c && x e) (x t) •
        Qatlib.Foundations.PureStateMath.Ket (FinitePauliCentral.bits (x c) (x e)
          (FinitePauliCentral.selectedBit p (x c && x e) (x t))) := by
    simpa only [run_reflectionCompile,read,FinitePauliCentral.act,
      FinitePauliCentral.wordMatrix] using
      FinitePauliCentral.controlled_basis p negative (x c) (x e) (x t)
  rw [hl,context_smul] at h
  simp only [wire_context_ket] at h
  rw [context_read_self,context_target] at h
  exact h

theorem controlled_false_basis {N : ℕ} (c e t : Fin N)
    (hce : c≠e) (hct : c≠t) (het : e≠t) (p : Pauli1) (negative : Bool)
    (x : Reg N) (hc : x c=false) :
    Run 1 (reflectionCompile ((controlled c e t hce hct het p negative).map interpret)) (Qatlib.Foundations.PureStateMath.Ket x)=
      Qatlib.Foundations.PureStateMath.Ket x := by
  rw [controlled_basis]
  simp [hc,FinitePauliCentral.signedPhase,FinitePauliCentral.selectedBit]

theorem controlled_true_basis {N : ℕ} (c e t : Fin N)
    (hce : c≠e) (hct : c≠t) (het : e≠t) (p : Pauli1) (negative : Bool)
    (x : Reg N) (hc : x c=true) :
    Run 1 (reflectionCompile ((controlled c e t hce hct het p negative).map interpret)) (Qatlib.Foundations.PureStateMath.Ket x)=
      Run 1 (reflectionCompile ((ordinary c e t hce hct het p negative).map interpret)) (Qatlib.Foundations.PureStateMath.Ket x) := by
  rw [controlled_basis,ordinary_basis]
  simp [hc]

noncomputable def wordMatrix {N : ℕ} (w : List (Instruction N)) : Matrix (Reg N) (Reg N) ℂ :=
  reflectionProgramMatrix (w.map interpret)

private theorem run_ket_apply {N : ℕ} (w : List (Instruction N)) (x y : Reg N) :
    Run 1 (reflectionCompile (w.map interpret)) (Qatlib.Foundations.PureStateMath.Ket y) x=wordMatrix w x y := by
  simp [run_reflectionCompile,wordMatrix,ApplyGate,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

/-- A full matrix law, hence a coherent sector law without a product-state
or clean-work premise. No outside physical coordinate is dropped. -/
theorem controlled_matrix_entry {N : ℕ} (c e t : Fin N)
    (hce : c≠e) (hct : c≠t) (het : e≠t) (p : Pauli1) (negative : Bool) (x y : Reg N) :
    wordMatrix (controlled c e t hce hct het p negative) x y=
      if y c then wordMatrix (ordinary c e t hce hct het p negative) x y
      else (1 : Matrix (Reg N) (Reg N) ℂ) x y := by
  cases hc : y c
  · have h := congrFun (controlled_false_basis c e t hce hct het p negative y hc) x
    rw [run_ket_apply] at h
    simpa [hc,Qatlib.Foundations.PureStateMath.Ket,Matrix.one_apply] using h
  · have h := congrFun (controlled_true_basis c e t hce hct het p negative y hc) x
    rw [run_ket_apply,run_ket_apply] at h
    simpa only [hc,if_true] using h

theorem ordinary_resources {N : ℕ} (c e t : Fin N)
    (hce : c≠e) (hct : c≠t) (het : e≠t) (p : Pauli1) (negative : Bool) :
    QueryCount (reflectionCompile ((ordinary c e t hce hct het p negative).map interpret))=0 ∧
      GateCount (reflectionCompile ((ordinary c e t hce hct het p negative).map interpret))=
        (ordinary c e t hce hct het p negative).length := by
  exact ⟨queryCount_reflectionCompile _,by rw [gateCount_reflectionCompile,List.length_map]⟩

theorem controlled_resources {N : ℕ} (c e t : Fin N)
    (hce : c≠e) (hct : c≠t) (het : e≠t) (p : Pauli1) (negative : Bool) :
    QueryCount (reflectionCompile ((controlled c e t hce hct het p negative).map interpret))=0 ∧
      GateCount (reflectionCompile ((controlled c e t hce hct het p negative).map interpret))=
        (controlled c e t hce hct het p negative).length := by
  exact ⟨queryCount_reflectionCompile _,by rw [gateCount_reflectionCompile,List.length_map]⟩

end QuantumAlgorithmResearch.DenseHistory.FinitePauliPlacement
