import QuantumAlgorithmResearch.DenseHistory.FinitePauliSelectAction
import Qatlib.Concepts.CopyEvolution.Discriminate.ParallelQSVT
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.BlockEncoding.LCU
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Unique-hit normal form for the actual cached entries.zipIdx SELECT fold.
The proof is an offset-list induction, not a commutation argument. The raw
LSB integer indexes the real entry list; a missing entry gives identity.

The resulting data blocks are the actual decoded signed Pauli matrices and
are proved Hermitian. A label-diagonal matrix retaining an explicit PREPARE
spare factor is defined below and proved Hermitian as well. The actual clean
basis theorem identifies the same block's phase/output, with every physical
auxiliary background retained. No dirty-space SELECT Hermiticity is claimed.

No PREPARE/source corner, source-bias, or port result is asserted here.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.FinitePauliSelectDiagonal

open Matrix Qatlib TaylorFiniteInstructions

open FinitePauliSourceWord FinitePauliComparisonAction FinitePauliSelectAction
open PauliDyadicWeights hiding labelWidth
open scoped Classical BigOperators

/-- Generic actual-list lookup for a zipIdx segment starting at start. -/
def picked {n : ℕ} (es : List (Entry n)) (start label : ℕ) : Option (Entry n) :=
  if start≤label then es[label-start]? else none

noncomputable def pickedPhase (q n : ℕ) : Option (Entry n) → Reg (wireCount q n) → ℂ
  | none, _ => 1
  | some e, s => (if negative e then -1 else 1)*PauliSparseSemantics.phase e.tag (dataRead q n s)

def pickedOutput (q n : ℕ) : Option (Entry n) → Reg (wireCount q n) → Reg (wireCount q n)
  | none, s => s
  | some e, s => pauliOutput q n e.tag s

/-- The two actual folds have exactly one possible hit in a zipIdx segment.
This handles labels before the offset, labels inside it, and padding. -/
theorem folds_zipIdx (q n : ℕ) (es : List (Entry n)) (start : ℕ)
    (x : Reg q) (s : Reg (wireCount q n)) :
    foldPhase q n (es.zipIdx start) x s=
        pickedPhase q n (picked es start (booleanWordLSBValue q x)) s ∧
      foldOutput q n (es.zipIdx start) x s=
        pickedOutput q n (picked es start (booleanWordLSBValue q x)) s := by
  induction es generalizing start s with
  | nil => simp [picked,foldPhase,foldOutput,pickedPhase,pickedOutput]
  | cons e es ih =>
    by_cases heq : booleanWordLSBValue q x=start
    · have hp : picked (e::es) start (booleanWordLSBValue q x)=some e := by
        simp [picked,heq]
      have ht : picked es (start+1) (booleanWordLSBValue q x)=none := by
        simp [picked,heq]
      have hphase : entryPhase q n start e x s=
          (if negative e then (-1:ℂ) else 1)*PauliSparseSemantics.phase e.tag (dataRead q n s) := by
        simp [entryPhase,equalityValue,heq]
      have hout : entryOutput q n start e x s=pauliOutput q n e.tag s := by
        simp [entryOutput,equalityValue,heq]
      have hi := ih (start+1) (pauliOutput q n e.tag s)
      have htailPhase : foldPhase q n (es.zipIdx (start+1)) x (pauliOutput q n e.tag s)=1 := by
        simpa only [ht,pickedPhase] using hi.1
      have htailOutput : foldOutput q n (es.zipIdx (start+1)) x (pauliOutput q n e.tag s)=
          pauliOutput q n e.tag s := by simpa only [ht,pickedOutput] using hi.2
      constructor
      · simp only [List.zipIdx_cons,foldPhase,hphase,hout]
        rw [htailPhase,hp]
        simp [pickedPhase]
      · simp only [List.zipIdx_cons,foldOutput,hout]
        rw [htailOutput,hp]
        rfl
    · have hphase : entryPhase q n start e x s=1 := by simp [entryPhase,equalityValue,heq]
      have hout : entryOutput q n start e x s=s := by simp [entryOutput,equalityValue,heq]
      by_cases hlt : booleanWordLSBValue q x<start
      · have hleft : picked (e::es) start (booleanWordLSBValue q x)=none := by
          simp [picked,show ¬start≤booleanWordLSBValue q x by omega]
        have hright : picked es (start+1) (booleanWordLSBValue q x)=none := by
          simp [picked,show ¬start+1≤booleanWordLSBValue q x by omega]
        simpa only [List.zipIdx_cons,foldPhase,foldOutput,hphase,hout,one_mul,
          hleft,hright] using ih (start+1) s
      · have hle : start≤booleanWordLSBValue q x := by omega
        have hnext : start+1≤booleanWordLSBValue q x := by omega
        have hsub : booleanWordLSBValue q x-start=
            (booleanWordLSBValue q x-(start+1))+1 := by omega
        have hp : picked (e::es) start (booleanWordLSBValue q x)=
            picked es (start+1) (booleanWordLSBValue q x) := by
          simp only [picked,if_pos hle,if_pos hnext,hsub,List.getElem?_cons_succ]
        simpa only [List.zipIdx_cons,foldPhase,foldOutput,hphase,hout,one_mul,hp]
          using ih (start+1) s

theorem picked_zero {n : ℕ} (es : List (Entry n)) (label : ℕ) : picked es 0 label=es[label]? := by
  simp [picked]

/-- The real packet's unique lookup, including empty/default-I sectors. -/
theorem packet_folds {n : ℕ} (p : Packet n) (x : Reg (labelWidth p))
    (s : Reg (wireCount (labelWidth p) n)) :
    foldPhase (labelWidth p) n p.entries.zipIdx x s=
        pickedPhase (labelWidth p) n p.entries[booleanWordLSBValue (labelWidth p) x]? s ∧
      foldOutput (labelWidth p) n p.entries.zipIdx x s=
        pickedOutput (labelWidth p) n p.entries[booleanWordLSBValue (labelWidth p) x]? s := by
  simpa only [picked_zero] using folds_zipIdx (labelWidth p) n p.entries 0 x s

/-- Actual whole SELECT in unique-get? normal form. The label and every old
PREPARE spare bit retain their values; only selected Pauli data can change. -/
theorem select_lookup_basis {n : ℕ} (p : Packet n) (x : Reg (labelWidth p))
    (s : Reg (wireCount (labelWidth p) n)) :
    runWord (ordinarySelect p) (Qatlib.Foundations.PureStateMath.Ket (cleanInput (labelWidth p) n s x))=
      pickedPhase (labelWidth p) n p.entries[booleanWordLSBValue (labelWidth p) x]? s •
        Qatlib.Foundations.PureStateMath.Ket (cleanInput (labelWidth p) n
          (pickedOutput (labelWidth p) n
            p.entries[booleanWordLSBValue (labelWidth p) x]? s) x) := by
  rw [select_basis,(packet_folds p x s).1,(packet_folds p x s).2]

theorem select_get_none {n : ℕ} (p : Packet n) (x : Reg (labelWidth p))
    (s : Reg (wireCount (labelWidth p) n))
    (hget : p.entries[booleanWordLSBValue (labelWidth p) x]?=none) :
    runWord (ordinarySelect p) (Qatlib.Foundations.PureStateMath.Ket (cleanInput (labelWidth p) n s x))=
      Qatlib.Foundations.PureStateMath.Ket (cleanInput (labelWidth p) n s x) := by
  rw [select_lookup_basis,hget]
  simp [pickedPhase,pickedOutput]

theorem select_get_some {n : ℕ} (p : Packet n) (x : Reg (labelWidth p))
    (s : Reg (wireCount (labelWidth p) n)) (e : Entry n)
    (hget : p.entries[booleanWordLSBValue (labelWidth p) x]?=some e) :
    runWord (ordinarySelect p) (Qatlib.Foundations.PureStateMath.Ket (cleanInput (labelWidth p) n s x))=
      ((if negative e then (-1:ℂ) else 1)*PauliSparseSemantics.phase e.tag (dataRead (labelWidth p) n s)) •
        Qatlib.Foundations.PureStateMath.Ket (cleanInput (labelWidth p) n (pauliOutput (labelWidth p) n e.tag s) x) := by
  rw [select_lookup_basis,hget]
  rfl

theorem pickedOutput_aux (q n : ℕ) (oe : Option (Entry n)) (s : Reg (wireCount q n))
    (w : Fin (wireCount q n)) (hw : w.val<auxWidth q) : pickedOutput q n oe s w=s w := by
  cases oe with
  | none => rfl
  | some e => exact pauliOutput_aux q n e.tag s w hw

theorem pickedOutput_involution (q n : ℕ) (oe : Option (Entry n)) (s : Reg (wireCount q n)) :
    pickedOutput q n oe (pickedOutput q n oe s)=s := by
  cases oe with
  | none => rfl
  | some e =>
    cases ht : e.tag with
    | inl j =>
      funext w
      by_cases hw : w=dataWire q n j
      · subst w
        simp [pickedOutput,pauliOutput,ht,dataRead]
      · simp [pickedOutput,pauliOutput,ht,dataRead,Function.update_of_ne hw]
    | inr j => simp [pickedOutput,pauliOutput,ht]

theorem pickedPhase_involution (q n : ℕ) (oe : Option (Entry n)) (s : Reg (wireCount q n)) :
    pickedPhase q n oe s*pickedPhase q n oe (pickedOutput q n oe s)=1 := by
  cases oe with
  | none => simp [pickedPhase]
  | some e =>
    cases ht : e.tag with
    | inl j =>
      cases hn : negative e <;> simp [pickedPhase,ht,PauliSparseSemantics.phase,hn]
    | inr j =>
      cases hl : dataRead q n s (PauliSparseSemantics.left j) <;>
        cases hr : dataRead q n s (PauliSparseSemantics.right j) <;>
        cases hn : negative e <;>
        norm_num [pickedPhase,pickedOutput,pauliOutput,ht,PauliSparseSemantics.phase,
          FinitePauliCentral.pauliPhase,hl,hr,hn]

private theorem runWord_smul {N : ℕ} (w : List (Instruction N)) (c : ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    runWord w (c • ψ)=c • runWord w ψ := run_reflectionCompile_smul _ _ _

/-- The actual SELECT is an involution on its clean-comparison subspace.
No statement is made about its action on dirty comparison-node inputs. -/
theorem select_clean_square {n : ℕ} (p : Packet n) (x : Reg (labelWidth p))
    (s : Reg (wireCount (labelWidth p) n)) :
    runWord (ordinarySelect p)
      (runWord (ordinarySelect p) (Qatlib.Foundations.PureStateMath.Ket (cleanInput (labelWidth p) n s x)))=
      Qatlib.Foundations.PureStateMath.Ket (cleanInput (labelWidth p) n s x) := by
  rw [select_lookup_basis,runWord_smul,select_lookup_basis,smul_smul,
    pickedPhase_involution,pickedOutput_involution,one_smul]

noncomputable def selectMatrix {n : ℕ} (p : Packet n) :
    Matrix (Reg (wireCount (labelWidth p) n)) (Reg (wireCount (labelWidth p) n)) ℂ :=
  reflectionProgramMatrix ((ordinarySelect p).map interpret)

/-- Genuine Hermitian-restriction action of the actual full physical matrix:
on every clean-comparison basis vector, S and S-adjoint agree. This derives
from the real unique-hit involution and actual finite-gate unitarity. -/
theorem select_clean_selfAdjoint {n : ℕ} (p : Packet n) (x : Reg (labelWidth p))
    (s : Reg (wireCount (labelWidth p) n)) :
    ApplyGate (selectMatrix p) (Qatlib.Foundations.PureStateMath.Ket (cleanInput (labelWidth p) n s x))=
      ApplyGate (selectMatrix p)ᴴ (Qatlib.Foundations.PureStateMath.Ket (cleanInput (labelWidth p) n s x)) := by
  have hs : ApplyGate (selectMatrix p)
      (ApplyGate (selectMatrix p) (Qatlib.Foundations.PureStateMath.Ket (cleanInput (labelWidth p) n s x)))=
      Qatlib.Foundations.PureStateMath.Ket (cleanInput (labelWidth p) n s x) := by
    simpa only [runWord,run_reflectionCompile,selectMatrix] using select_clean_square p x s
  have hu := Matrix.mem_unitaryGroup_iff'.mp
    (reflectionProgramMatrix_unitary _ (ordinarySelect_legal p))
  simp only [Matrix.star_eq_conjTranspose] at hu
  change (selectMatrix p)ᴴ * selectMatrix p=1 at hu
  have hh := congrArg (fun ψ => ApplyGate (selectMatrix p)ᴴ ψ) hs
  change ApplyGate (selectMatrix p)ᴴ
    (ApplyGate (selectMatrix p) (ApplyGate (selectMatrix p)
      (Qatlib.Foundations.PureStateMath.Ket (cleanInput (labelWidth p) n s x))))=
    ApplyGate (selectMatrix p)ᴴ (Qatlib.Foundations.PureStateMath.Ket (cleanInput (labelWidth p) n s x)) at hh
  rw [← applyGate_mul,hu,applyGate_one] at hh
  exact hh

/-- Coherent whole-subspace form, with arbitrary label/spare/data entanglement. -/
theorem select_clean_selfAdjoint_coherent {n : ℕ} (p : Packet n) (S : Type) [Fintype S]
    (x : S → Reg (labelWidth p)) (s : S → Reg (wireCount (labelWidth p) n)) (c : S → ℂ) :
    ApplyGate (selectMatrix p) (∑ t,c t • Qatlib.Foundations.PureStateMath.Ket (cleanInput (labelWidth p) n (s t) (x t)))=
      ApplyGate (selectMatrix p)ᴴ (∑ t,c t • Qatlib.Foundations.PureStateMath.Ket (cleanInput (labelWidth p) n (s t) (x t))) := by
  simp only [ApplyGate,Matrix.mulVec_sum,Matrix.mulVec_smul]
  apply Finset.sum_congr rfl
  intro t _
  exact congrArg (fun ψ => c t • ψ) (select_clean_selfAdjoint p (x t) (s t))

/-- Each block is the actual decoded signed Pauli, not a supplied Hermitian
matrix. The absent-entry block is genuinely identity. -/
noncomputable def pickedMatrix {n : ℕ} : Option (Entry n) → Matrix (Reg n) (Reg n) ℂ
  | none => 1
  | some e => (if negative e then (-1:ℂ) else 1) • pauliWordOp n (PauliDyadicWeights.word e.tag)

theorem pickedMatrix_hermitian {n : ℕ} (oe : Option (Entry n)) : (pickedMatrix oe).IsHermitian := by
  change (pickedMatrix oe)ᴴ=pickedMatrix oe
  cases oe with
  | none => simp [pickedMatrix]
  | some e =>
    cases hn : negative e <;> simp [pickedMatrix,hn,pauliWordOp_herm]

/-- Identifies each normal-form physical block's phase/output with the actual
original-n Pauli column, using the concrete sparse decoder theorem. -/
theorem pickedMatrix_column (q n : ℕ) (oe : Option (Entry n)) (s : Reg (wireCount q n)) :
    ApplyGate (pickedMatrix oe) (Qatlib.Foundations.PureStateMath.Ket (dataRead q n s))=
      pickedPhase q n oe s • Qatlib.Foundations.PureStateMath.Ket (dataRead q n (pickedOutput q n oe s)) := by
  cases oe with
  | none => simp [pickedMatrix,pickedPhase,pickedOutput,ApplyGate]
  | some e => exact signed_data_column q n e s

/-- Canonical data matrix of the clean-comparison, label-diagonal restriction. -/
noncomputable def dataDiagonal {n : ℕ} (p : Packet n) :
    Matrix (Reg (labelWidth p) × Reg n) (Reg (labelWidth p) × Reg n) ℂ :=
  Qatlib.Concepts.BlockEncoding.LCU.select (fun x : Reg (labelWidth p) =>
    pickedMatrix p.entries[booleanWordLSBValue (labelWidth p) x]?)

theorem dataDiagonal_hermitian {n : ℕ} (p : Packet n) : (dataDiagonal p).IsHermitian := by
  change (dataDiagonal p)ᴴ=dataDiagonal p
  unfold dataDiagonal
  rw [parallel_select_adjoint]
  congr 1
  funext x
  exact pickedMatrix_hermitian _

/-- PREPARE spare is a genuine retained tensor factor in the canonical clean
restriction. It is not initialized, discarded or treated as free workspace. -/
noncomputable def spareDiagonal {n : ℕ} (p : Packet n) :
    Matrix (Reg (labelWidth p) × (Reg (labelWidth p-2) × Reg n))
      (Reg (labelWidth p) × (Reg (labelWidth p-2) × Reg n)) ℂ :=
  Qatlib.Concepts.BlockEncoding.LCU.select (fun x : Reg (labelWidth p) =>
    TensorGate (1 : Matrix (Reg (labelWidth p-2)) (Reg (labelWidth p-2)) ℂ)
      (pickedMatrix p.entries[booleanWordLSBValue (labelWidth p) x]?))

theorem spareDiagonal_hermitian {n : ℕ} (p : Packet n) : (spareDiagonal p).IsHermitian := by
  change (spareDiagonal p)ᴴ=spareDiagonal p
  unfold spareDiagonal
  rw [parallel_select_adjoint]
  congr 1
  funext x
  rw [tensorGate_conjTranspose,Matrix.conjTranspose_one]
  have h : (pickedMatrix p.entries[booleanWordLSBValue (labelWidth p) x]?)ᴴ=
    pickedMatrix p.entries[booleanWordLSBValue (labelWidth p) x]? :=
    pickedMatrix_hermitian _
  rw [h]

end QuantumAlgorithmResearch.DenseHistory.FinitePauliSelectDiagonal
