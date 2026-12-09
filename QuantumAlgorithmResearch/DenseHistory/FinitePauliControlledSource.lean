import QuantumAlgorithmResearch.DenseHistory.FinitePauliSourceWord
import QuantumAlgorithmResearch.DenseHistory.FinitePauliControlPrefix
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.HspRecovery.Reduction.GradientOracle
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.LCU
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Full controlled semantics of the actual cached finite Pauli source word.
The central proof consumes actual placed basis laws. Comparisons and PREPARE
are unconditional shifted actual words, and their full unitary sandwiches
consume Frozen controlled_sandwich. The actual zipIdx/flatMap order is kept.
No clean-work, source-success, corner, or dirty-SELECT Hermiticity law is an
input. This file adds no source constructor, clean corner, or port theorem.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.FinitePauliControlledSource

open Matrix TaylorFiniteInstructions TaylorInstructionEmbedding

open FinitePauliSourceWord
open PauliDyadicWeights hiding labelWidth
open scoped Classical BigOperators

/-- Proof interpretation of the actual supplied finite tag list. -/
noncomputable def matrix {N : ℕ} (w : List (Instruction N)) : Matrix (Reg N) (Reg N) ℂ :=
  reflectionProgramMatrix (w.map interpret)

private theorem matrix_append {N : ℕ} (u v : List (Instruction N)) :
    matrix (u++v)=matrix v*matrix u := by
  unfold matrix
  rw [List.map_append,reflectionProgramMatrix_append]

private theorem matrix_nil (N : ℕ) : matrix ([] : List (Instruction N))=1 := rfl

private theorem matrix_adjoint {N : ℕ} (w : List (Instruction N))
    (hw : reflectionLegal (w.map interpret)) : matrix (wordAdjoint w)=(matrix w)ᴴ := by
  unfold matrix
  rw [interpret_wordAdjoint,reflectionAdjoint_matrix _ hw]

private theorem relabel_adjoint {I J : Type} (e : I ≃ J) (A : Matrix I I ℂ) :
    relabelGate e Aᴴ=(relabelGate e A)ᴴ := by
  ext i j
  rfl

private theorem control_append {N : ℕ}
    (u v : List (Instruction N)) (U V : List (Instruction (N+1)))
    (hu : relabelGate (FinitePauliControlPrefix.readEquiv N) (matrix U)=controlOracle (matrix u))
    (hv : relabelGate (FinitePauliControlPrefix.readEquiv N) (matrix V)=controlOracle (matrix v)) :
    relabelGate (FinitePauliControlPrefix.readEquiv N) (matrix (U++V))=
      controlOracle (matrix (u++v)) := by
  rw [matrix_append,matrix_append,Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul,hu,hv,controlOracle_mul]

private theorem control_sandwich_word {N : ℕ}
    (C D : List (Instruction N)) (C' D' : List (Instruction (N+1)))
    (hC : reflectionLegal (C.map interpret)) (hC' : reflectionLegal (C'.map interpret))
    (hc : relabelGate (FinitePauliControlPrefix.readEquiv N) (matrix C')=
      parallelOracle (J := Bool) (matrix C))
    (hd : relabelGate (FinitePauliControlPrefix.readEquiv N) (matrix D')=controlOracle (matrix D)) :
    relabelGate (FinitePauliControlPrefix.readEquiv N) (matrix (C'++D'++wordAdjoint C'))=
      controlOracle (matrix (C++D++wordAdjoint C)) := by
  simp only [matrix_append,matrix_adjoint _ hC,matrix_adjoint _ hC',
    Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul,relabel_adjoint,hc,hd]
  simpa only [Matrix.mul_assoc] using Qatlib.Concepts.HspRecovery.ReductionCore.controlled_sandwich
    (matrix C) (matrix D) (reflectionProgramMatrix_unitary _ hC)

private theorem shift_eq (N : ℕ) :
    FinitePauliSourceWord.shift N=FinitePauliControlPrefix.shiftEmbedding N := by
  ext i
  rfl

private theorem join_outer (N : ℕ) (b : Bool) (y : Reg N) :
    (FinitePauliControlPrefix.readEquiv N).symm (b,y) (outerWire N)=b := rfl

private theorem join_shift (N : ℕ) (b : Bool) (y : Reg N) (i : Fin N) :
    (FinitePauliControlPrefix.readEquiv N).symm (b,y) (shift N i)=y i := rfl

private theorem join_update (N : ℕ) (b : Bool) (y : Reg N) (t : Fin N) (v : Bool) :
    Function.update ((FinitePauliControlPrefix.readEquiv N).symm (b,y)) (shift N t) v=
      (FinitePauliControlPrefix.readEquiv N).symm (b,Function.update y t v) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · change Function.update _ t.succ v 0 = _
    rw [Function.update_of_ne (Fin.succ_ne_zero t).symm]
    rfl
  · by_cases hi : i=t
    · subst i
      simp [shift,Function.update]
    · simp [shift,Function.update,hi]

private theorem join_eq (N : ℕ) (b c : Bool) (x y : Reg N) :
    (FinitePauliControlPrefix.readEquiv N).symm (b,x)=
        (FinitePauliControlPrefix.readEquiv N).symm (c,y) ↔ b=c ∧ x=y := by
  constructor
  · intro h
    have h' := (FinitePauliControlPrefix.readEquiv N).symm.injective h
    exact ⟨congrArg Prod.fst h',congrArg Prod.snd h'⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem ordinaryCentral_basis (q n : ℕ) (t : Option (Fin n))
    (p : Pauli1) (neg : Bool) (y : Reg (wireCount q n)) :
    Run 1 (reflectionCompile ((ordinaryCentral q n t p neg).map interpret)) (Qatlib.Foundations.PureStateMath.Ket y)=
      FinitePauliCentral.signedPhase p neg (y (flagWire q n)) (y (targetWire q n t)) •
        Qatlib.Foundations.PureStateMath.Ket (Function.update y (targetWire q n t)
          (FinitePauliCentral.selectedBit p (y (flagWire q n)) (y (targetWire q n t)))) := by
  exact FinitePauliPlacement.ordinary_basis _ _ _ _ _ _ _ _ _

private theorem ordinaryCentral_entry (q n : ℕ) (t : Option (Fin n))
    (p : Pauli1) (neg : Bool) (x y : Reg (wireCount q n)) :
    matrix (ordinaryCentral q n t p neg) x y=
      FinitePauliCentral.signedPhase p neg (y (flagWire q n)) (y (targetWire q n t))*
        (if x=Function.update y (targetWire q n t)
          (FinitePauliCentral.selectedBit p (y (flagWire q n)) (y (targetWire q n t)))
          then (1:ℂ) else 0) := by
  have h := congrFun (ordinaryCentral_basis q n t p neg y) x
  simpa [run_reflectionCompile,matrix,ApplyGate,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,
    Pi.smul_apply,smul_eq_mul] using h

private theorem controlledCentral_entry (q n : ℕ) (t : Option (Fin n))
    (p : Pauli1) (neg : Bool) (x y : Reg (controlledWireCount q n)) :
    matrix (controlledCentral q n t p neg) x y=
      FinitePauliCentral.signedPhase p neg
        (y (outerWire (wireCount q n)) && y (shift (wireCount q n) (flagWire q n)))
        (y (shift (wireCount q n) (targetWire q n t)))*
        (if x=Function.update y (shift (wireCount q n) (targetWire q n t))
          (FinitePauliCentral.selectedBit p
            (y (outerWire (wireCount q n)) && y (shift (wireCount q n) (flagWire q n)))
            (y (shift (wireCount q n) (targetWire q n t)))) then (1:ℂ) else 0) := by
  have hb :
      Run 1 (reflectionCompile ((controlledCentral q n t p neg).map interpret)) (Qatlib.Foundations.PureStateMath.Ket y)=
      FinitePauliCentral.signedPhase p neg
        (y (outerWire (wireCount q n)) && y (shift (wireCount q n) (flagWire q n)))
        (y (shift (wireCount q n) (targetWire q n t))) •
        Qatlib.Foundations.PureStateMath.Ket (Function.update y (shift (wireCount q n) (targetWire q n t))
          (FinitePauliCentral.selectedBit p
            (y (outerWire (wireCount q n)) && y (shift (wireCount q n) (flagWire q n)))
            (y (shift (wireCount q n) (targetWire q n t))))) := by
    exact FinitePauliPlacement.controlled_basis _ _ _ _ _ _ _ _ _
  have h := congrFun hb x
  simpa [run_reflectionCompile,matrix,ApplyGate,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,
    Pi.smul_apply,smul_eq_mul] using h

/-- The ordinary dummy c is irrelevant by the actual ordinary basis formula.
The controlled c is the real new outer wire, even on arbitrary dirty e/data. -/
theorem central_matrix (q n : ℕ) (t : Option (Fin n)) (p : Pauli1) (neg : Bool) :
    relabelGate (FinitePauliControlPrefix.readEquiv (wireCount q n))
      (matrix (controlledCentral q n t p neg))=
      controlOracle (matrix (ordinaryCentral q n t p neg)) := by
  ext l r
  rcases l with ⟨b,x⟩
  rcases r with ⟨c,y⟩
  change matrix (controlledCentral q n t p neg)
    ((FinitePauliControlPrefix.readEquiv (wireCount q n)).symm (b,x))
    ((FinitePauliControlPrefix.readEquiv (wireCount q n)).symm (c,y))=
      controlOracle (matrix (ordinaryCentral q n t p neg)) (b,x) (c,y)
  simp only [controlledCentral_entry,join_outer,join_shift]
  erw [join_update (wireCount q n) c y (targetWire q n t)]
  have he := join_eq (wireCount q n) b c x
    (Function.update y (targetWire q n t)
      (FinitePauliCentral.selectedBit p (c && y (flagWire q n)) (y (targetWire q n t))))
  have hi :
      (if (FinitePauliControlPrefix.readEquiv (wireCount q n)).symm (b,x)=
        (FinitePauliControlPrefix.readEquiv (wireCount q n)).symm
          (c,Function.update y (targetWire q n t)
            (FinitePauliCentral.selectedBit p (c && y (flagWire q n)) (y (targetWire q n t))))
        then (1:ℂ) else 0)=
      (if b=c ∧ x=Function.update y (targetWire q n t)
        (FinitePauliCentral.selectedBit p (c && y (flagWire q n)) (y (targetWire q n t)))
        then (1:ℂ) else 0) := ite_cond_congr (propext he)
  erw [hi]
  cases b <;> cases c <;>
    simp [controlOracle,Qatlib.Concepts.BlockEncoding.LCU.select,ordinaryCentral_entry,
      FinitePauliCentral.signedPhase,FinitePauliCentral.selectedBit,Matrix.one_apply]

theorem pauliTerm_matrix (q n : ℕ) (tag : TermTag n) :
    relabelGate (FinitePauliControlPrefix.readEquiv (wireCount q n))
      (matrix (controlledPauliTerm q n tag))=
      controlOracle (matrix (ordinaryPauliTerm q n tag)) := by
  cases tag with
  | inl j => exact central_matrix q n (some j) .X false
  | inr j =>
    exact control_append _ _ _ _
      (central_matrix q n (some (bondLeft j)) .Z false)
      (central_matrix q n (some (bondRight j)) .Z false)

theorem entryCentral_matrix (q n : ℕ) (e : Entry n) :
    relabelGate (FinitePauliControlPrefix.readEquiv (wireCount q n))
      (matrix (controlledEntryCentral q n e))=
      controlOracle (matrix (ordinaryEntryCentral q n e)) := by
  exact control_append _ _ _ _ (pauliTerm_matrix q n e.tag)
    (central_matrix q n none .I (negative e))

theorem comparator_matrix (q n j : ℕ) :
    relabelGate (FinitePauliControlPrefix.readEquiv (wireCount q n))
      (matrix (controlledComparator q n j))=
      parallelOracle (J := Bool) (matrix (comparator q n j)) := by
  simpa only [matrix,controlledComparator,shift_eq,FinitePauliControlPrefix.prependWord] using
    FinitePauliControlPrefix.prependWord_matrix (comparator q n j) (comparator_legal q n j)

/-- Unconditional compute/uncompute controls the actual central matrix on
the whole space. No Boolean predicate correctness or cleanliness is used. -/
theorem entry_matrix (q n j : ℕ) (e : Entry n) :
    relabelGate (FinitePauliControlPrefix.readEquiv (wireCount q n))
      (matrix (controlledEntry q n j e))=
      controlOracle (matrix (ordinaryEntry q n j e)) := by
  exact control_sandwich_word _ _ _ _ (comparator_legal q n j)
    (controlledComparator_legal q n j) (comparator_matrix q n j) (entryCentral_matrix q n e)

private theorem entryList_matrix (q n : ℕ) (xs : List (Entry n × ℕ)) :
    relabelGate (FinitePauliControlPrefix.readEquiv (wireCount q n))
      (matrix (xs.flatMap (fun ej => controlledEntry q n ej.2 ej.1)))=
      controlOracle (matrix (xs.flatMap (fun ej => ordinaryEntry q n ej.2 ej.1))) := by
  induction xs with
  | nil => simp only [List.flatMap_nil,matrix_nil,Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one,controlOracle_one]
  | cons ej xs ih =>
    exact control_append _ _ _ _ (entry_matrix q n ej.2 ej.1) ih

/-- The cached list's exact zipIdx/flatMap order, with no term commutation. -/
theorem select_matrix {n : ℕ} (p : Packet n) :
    relabelGate (FinitePauliControlPrefix.readEquiv (wireCount (labelWidth p) n))
      (matrix (controlledSelect p))=controlOracle (matrix (ordinarySelect p)) :=
  entryList_matrix (labelWidth p) n p.entries.zipIdx

theorem prepare_matrix {n : ℕ} (p : Packet n) (kH : ℕ) :
    relabelGate (FinitePauliControlPrefix.readEquiv (wireCount (labelWidth p) n))
      (matrix (controlledPrepare p kH))=
      parallelOracle (J := Bool) (matrix (prepare p kH)) := by
  simpa only [matrix,controlledPrepare,shift_eq,FinitePauliControlPrefix.prependWord] using
    FinitePauliControlPrefix.prependWord_matrix (prepare p kH) (prepare_legal p kH)

/-- The complete actual controlled word equals the controlled complete
ordinary source, for every cached packet and every old dirty work state. -/
theorem controlled_source_matrix {n : ℕ} (p : Packet n) (kH : ℕ) :
    relabelGate (FinitePauliControlPrefix.readEquiv (wireCount (labelWidth p) n))
      (reflectionProgramMatrix ((FinitePauliSourceWord.controlled p kH).map interpret))=
      controlOracle
        (reflectionProgramMatrix ((FinitePauliSourceWord.ordinary p kH).map interpret)) := by
  change relabelGate (FinitePauliControlPrefix.readEquiv (wireCount (labelWidth p) n))
    (matrix (FinitePauliSourceWord.controlled p kH))=
      controlOracle (matrix (FinitePauliSourceWord.ordinary p kH))
  exact control_sandwich_word _ _ _ _ (prepare_legal p kH)
    (controlledPrepare_legal p kH) (prepare_matrix p kH) (select_matrix p)

/-- The same complete identity on arbitrary joint outer/old input vectors. -/
theorem controlled_source_run_joint {n : ℕ} (p : Packet n) (kH : ℕ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × Reg (wireCount (labelWidth p) n))) :
    Run 1 (reflectionCompile ((FinitePauliSourceWord.controlled p kH).map interpret))
      (relabelState (FinitePauliControlPrefix.readEquiv (wireCount (labelWidth p) n)).symm ψ)=
      relabelState (FinitePauliControlPrefix.readEquiv (wireCount (labelWidth p) n)).symm
        (ApplyGate (controlOracle
          (reflectionProgramMatrix ((FinitePauliSourceWord.ordinary p kH).map interpret))) ψ) := by
  have hm := congrArg
    (fun M => relabelGate (FinitePauliControlPrefix.readEquiv (wireCount (labelWidth p) n)).symm M)
    (controlled_source_matrix p kH)
  have hphys : reflectionProgramMatrix ((FinitePauliSourceWord.controlled p kH).map interpret)=
      relabelGate (FinitePauliControlPrefix.readEquiv (wireCount (labelWidth p) n)).symm
        (controlOracle
          (reflectionProgramMatrix ((FinitePauliSourceWord.ordinary p kH).map interpret))) := by
    simpa only [relabelGate_relabelGate] using hm
  rw [run_reflectionCompile,hphys]
  exact applyGate_relabelGate _ _ _

end QuantumAlgorithmResearch.DenseHistory.FinitePauliControlledSource
