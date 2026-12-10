import QuantumAlgorithmResearch.DenseHistory.FinitePauliComparisonAction
import QuantumAlgorithmResearch.DenseHistory.PauliSparseSemantics
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContext
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.ReferenceError.MixturePaths
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
Clean-comparison action of the actual finite Pauli SELECT. Only comparison
capacity/flag is initialized; every PREPARE spare and original data wire has
an arbitrary background. The actual raw LSB label is retained. Single-entry
uncomputation consumes the inverse theorem of the same actual comparator.

The complete SELECT theorem follows the cached entries.zipIdx order, with
an explicit phase/output fold. No term commutation or assumed SELECT law is
used. Sparse phase/output are connected to the actual Pauli decoder's full
data column. No PREPARE/source corner, bias or port result is asserted here.

-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.FinitePauliSelectAction

open Matrix TaylorFiniteInstructions TaylorLengthFlags

open FinitePauliSourceWord FinitePauliComparisonAction
open PauliDyadicWeights hiding labelWidth
open scoped Classical BigOperators

noncomputable def runWord {N : ℕ} (w : List (Instruction N)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) : Qatlib.Foundations.PureStateMath.QState (Reg N) :=
  Run 1 (reflectionCompile (w.map interpret)) ψ

private theorem runWord_append {N : ℕ} (u v : List (Instruction N)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    runWord (u++v) ψ=runWord v (runWord u ψ) := by
  simp only [runWord,List.map_append,reflectionCompile_append,run_append]

private theorem runWord_smul {N : ℕ} (w : List (Instruction N)) (c : ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    runWord w (c • ψ)=c • runWord w ψ := run_reflectionCompile_smul _ _ _

private theorem runWord_sum {N : ℕ} {S : Type} [Fintype S]
    (w : List (Instruction N)) (ψ : S → Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    runWord w (∑ s,ψ s)=∑ s,runWord w (ψ s) := run_reflectionCompile_sum _ _

def dataWire (q n : ℕ) (i : Fin n) : Fin (wireCount q n) := targetWire q n (some i)

theorem dataWire_tail (q n : ℕ) (i : Fin n) : prefixWidth q≤(dataWire q n i).val := by
  change prefixWidth q≤auxWidth q+i.val
  dsimp [prefixWidth,auxWidth,TaylorPreparationPlacement.bankOffset,TaylorPreparationPlacement.compareWidth]
  omega

theorem dataWire_injective (q n : ℕ) : Function.Injective (dataWire q n) := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  change auxWidth q+i.val=auxWidth q+j.val at hv
  omega

def dataRead (q n : ℕ) (s : Reg (wireCount q n)) : Reg n := fun i => s (dataWire q n i)

theorem filledInput_data (q n : ℕ) (s : Reg (wireCount q n)) (x : Reg q) (b : Bool) (i : Fin n) :
    filledInput q n s x b (dataWire q n i)=dataRead q n s i :=
  filledInput_tail q n s x b _ (dataWire_tail q n i)

/-- Background updates outside comparison commute with its actual context.
No suffix coordinate is discarded in this full register equality. -/
theorem filledInput_update_tail (q n : ℕ) (s : Reg (wireCount q n)) (x : Reg q) (b : Bool)
    (w : Fin (wireCount q n)) (hw : prefixWidth q≤w.val) (v : Bool) :
    filledInput q n (Function.update s w v) x b=Function.update (filledInput q n s x b) w v := by
  funext u
  by_cases hu : ∃ i : Fin (prefixWidth q), comparisonPlacement q n i=u
  · obtain ⟨i,rfl⟩ := hu
    have hne : comparisonPlacement q n i≠w := by
      intro h
      have hv := congrArg Fin.val h
      change i.val=w.val at hv
      have hi := i.isLt
      omega
    rw [Function.update_of_ne hne,filledInput_prefix,filledInput_prefix]
  · have hl := (wire_context_extend (prefixWidth q) (wireCount q n) (comparisonPlacement q n)
      (Function.update s w v)).2.1 (prefixBits q x b) u hu
    have hr := (wire_context_extend (prefixWidth q) (wireCount q n) (comparisonPlacement q n)
      s).2.1 (prefixBits q x b) u hu
    change filledInput q n (Function.update s w v) x b u=Function.update s w v u at hl
    change filledInput q n s x b u=s u at hr
    rw [hl]
    by_cases huw : u=w <;> simp [Function.update,huw,hr]

/-- Only a field term changes a data bit. Bonds are diagonal on the original
data register, and all PREPARE spare coordinates remain background values. -/
def pauliOutput (q n : ℕ) : TermTag n → Reg (wireCount q n) → Reg (wireCount q n)
  | .inl j, s => Function.update s (dataWire q n j) (!(dataRead q n s j))
  | .inr _, s => s

theorem dataRead_pauliOutput (q n : ℕ) (tag : TermTag n) (s : Reg (wireCount q n)) :
    dataRead q n (pauliOutput q n tag s)=PauliSparseSemantics.output tag (dataRead q n s) := by
  cases tag with
  | inl j =>
    funext i
    by_cases hij : i=j
    · subst i
      simp [dataRead,pauliOutput,PauliSparseSemantics.output]
    · have hne : dataWire q n i≠dataWire q n j := fun h => hij (dataWire_injective q n h)
      simp [dataRead,pauliOutput,PauliSparseSemantics.output,Function.update_of_ne hij,
        Function.update_of_ne hne]
  | inr j => rfl

theorem pauliOutput_aux (q n : ℕ) (tag : TermTag n) (s : Reg (wireCount q n))
    (w : Fin (wireCount q n)) (hw : w.val<auxWidth q) : pauliOutput q n tag s w=s w := by
  cases tag with
  | inl j =>
    have hne : w≠dataWire q n j := by
      intro h
      have hv := congrArg Fin.val h
      change w.val=auxWidth q+j.val at hv
      omega
    exact Function.update_of_ne hne _ _
  | inr j => rfl

/-- Connect the same phase/output used below to the actual decoded data
Pauli matrix, rather than a separately assumed semantic oracle. -/
theorem signed_data_column (q n : ℕ) (e : Entry n) (s : Reg (wireCount q n)) :
    ApplyGate ((if negative e then (-1:ℂ) else 1) • pauliWordOp n (PauliDyadicWeights.word e.tag))
      (Qatlib.Foundations.PureStateMath.Ket (dataRead q n s))=
      ((if negative e then (-1:ℂ) else 1)*PauliSparseSemantics.phase e.tag (dataRead q n s)) •
        Qatlib.Foundations.PureStateMath.Ket (dataRead q n (pauliOutput q n e.tag s)) := by
  have h := congrArg (fun ψ => (if negative e then (-1:ℂ) else 1) • ψ)
    (PauliSparseSemantics.word_basis e.tag (dataRead q n s))
  simpa only [ApplyGate,Matrix.smul_mulVec,smul_smul,dataRead_pauliOutput] using h

private theorem central_basis (q n : ℕ) (t : Option (Fin n)) (p : Pauli1) (neg : Bool)
    (s : Reg (wireCount q n)) :
    runWord (ordinaryCentral q n t p neg) (Qatlib.Foundations.PureStateMath.Ket s)=
      FinitePauliCentral.signedPhase p neg (s (flagWire q n)) (s (targetWire q n t)) •
        Qatlib.Foundations.PureStateMath.Ket (Function.update s (targetWire q n t)
          (FinitePauliCentral.selectedBit p (s (flagWire q n)) (s (targetWire q n t)))) :=
  FinitePauliPlacement.ordinary_basis _ _ _ _ _ _ _ _ _

theorem x_filled (q n : ℕ) (i : Fin n) (s : Reg (wireCount q n)) (x : Reg q) (b : Bool) :
    runWord (ordinaryCentral q n (some i) .X false) (Qatlib.Foundations.PureStateMath.Ket (filledInput q n s x b))=
      Qatlib.Foundations.PureStateMath.Ket (filledInput q n (if b then pauliOutput q n (.inl i) s else s) x b) := by
  rw [central_basis,filledInput_flag]
  change FinitePauliCentral.signedPhase .X false b (filledInput q n s x b (dataWire q n i)) •
    Qatlib.Foundations.PureStateMath.Ket (Function.update (filledInput q n s x b) (dataWire q n i)
      (FinitePauliCentral.selectedBit .X b (filledInput q n s x b (dataWire q n i))))=_
  rw [filledInput_data]
  cases b
  · simp [FinitePauliCentral.signedPhase,FinitePauliCentral.selectedBit,
      ← filledInput_data q n s x false i]
  · simp only [FinitePauliCentral.signedPhase,FinitePauliCentral.selectedBit,
      FinitePauliCentral.pauliPhase,FinitePauliCentral.pauliBit,if_true, Bool.false_eq_true,
      if_false,one_mul,one_smul]
    rw [pauliOutput,filledInput_update_tail q n s x true _ (dataWire_tail q n i)]

theorem z_filled (q n : ℕ) (i : Fin n) (s : Reg (wireCount q n)) (x : Reg q) (b : Bool) :
    runWord (ordinaryCentral q n (some i) .Z false) (Qatlib.Foundations.PureStateMath.Ket (filledInput q n s x b))=
      (if b then FinitePauliCentral.pauliPhase .Z (dataRead q n s i) else 1) •
        Qatlib.Foundations.PureStateMath.Ket (filledInput q n s x b) := by
  rw [central_basis,filledInput_flag]
  change FinitePauliCentral.signedPhase .Z false b (filledInput q n s x b (dataWire q n i)) •
    Qatlib.Foundations.PureStateMath.Ket (Function.update (filledInput q n s x b) (dataWire q n i)
      (FinitePauliCentral.selectedBit .Z b (filledInput q n s x b (dataWire q n i))))=_
  rw [filledInput_data]
  cases b with
  | false =>
    simp [FinitePauliCentral.signedPhase,FinitePauliCentral.selectedBit,
      ← filledInput_data q n s x false i]
  | true =>
    simp [FinitePauliCentral.signedPhase,FinitePauliCentral.selectedBit,
      FinitePauliCentral.pauliBit,← filledInput_data q n s x true i]

theorem sign_filled (q n : ℕ) (neg : Bool) (s : Reg (wireCount q n)) (x : Reg q) (b : Bool) :
    runWord (ordinaryCentral q n none .I neg) (Qatlib.Foundations.PureStateMath.Ket (filledInput q n s x b))=
      (if b then (if neg then (-1:ℂ) else 1) else 1) • Qatlib.Foundations.PureStateMath.Ket (filledInput q n s x b) := by
  rw [central_basis,filledInput_flag]
  cases b <;> cases neg <;>
    simp [FinitePauliCentral.signedPhase,FinitePauliCentral.selectedBit,
      FinitePauliCentral.pauliPhase,FinitePauliCentral.pauliBit]

/-- The actual central Pauli portion on both flag values, including the
exact scalar of its real original-n Pauli column. -/
theorem pauliTerm_filled (q n : ℕ) (tag : TermTag n) (s : Reg (wireCount q n))
    (x : Reg q) (b : Bool) :
    runWord (ordinaryPauliTerm q n tag) (Qatlib.Foundations.PureStateMath.Ket (filledInput q n s x b))=
      (if b then PauliSparseSemantics.phase tag (dataRead q n s) else 1) •
        Qatlib.Foundations.PureStateMath.Ket (filledInput q n (if b then pauliOutput q n tag s else s) x b) := by
  cases tag with
  | inl j =>
    rw [ordinaryPauliTerm,x_filled]
    cases b <;> simp [PauliSparseSemantics.phase]
  | inr j =>
    rw [ordinaryPauliTerm,runWord_append,z_filled,runWord_smul,z_filled,smul_smul]
    cases b <;> simp [PauliSparseSemantics.phase,pauliOutput,
      PauliSparseSemantics.left,PauliSparseSemantics.right,bondLeft,bondRight]

/-- Pauli and the separately emitted negative-I word act on that same
filled comparison flag. Only data may change between compute/uncompute. -/
theorem entryCentral_filled (q n : ℕ) (e : Entry n) (s : Reg (wireCount q n))
    (x : Reg q) (b : Bool) :
    runWord (ordinaryEntryCentral q n e) (Qatlib.Foundations.PureStateMath.Ket (filledInput q n s x b))=
      (if b then (if negative e then (-1:ℂ) else 1)*
        PauliSparseSemantics.phase e.tag (dataRead q n s) else 1) •
        Qatlib.Foundations.PureStateMath.Ket (filledInput q n (if b then pauliOutput q n e.tag s else s) x b) := by
  rw [ordinaryEntryCentral,runWord_append,pauliTerm_filled,runWord_smul,sign_filled,smul_smul]
  cases b <;> simp [mul_comm]

noncomputable def entryPhase (q n j : ℕ) (e : Entry n) (x : Reg q) (s : Reg (wireCount q n)) : ℂ :=
  if equalityValue q j x then (if negative e then -1 else 1)*
    PauliSparseSemantics.phase e.tag (dataRead q n s) else 1

def entryOutput (q n j : ℕ) (e : Entry n) (x : Reg q) (s : Reg (wireCount q n)) : Reg (wireCount q n) :=
  if equalityValue q j x then pauliOutput q n e.tag s else s

theorem entryOutput_aux (q n j : ℕ) (e : Entry n) (x : Reg q) (s : Reg (wireCount q n))
    (w : Fin (wireCount q n)) (hw : w.val<auxWidth q) : entryOutput q n j e x s w=s w := by
  unfold entryOutput
  split
  · exact pauliOutput_aux q n e.tag s w hw
  · rfl

/-- Complete single-entry compute/actual-Pauli/literal-inverse action. The
node capacity and flag are truly restored; all PREPARE spare is arbitrary. -/
theorem entry_basis (q n j : ℕ) (e : Entry n) (s : Reg (wireCount q n)) (x : Reg q) :
    runWord (ordinaryEntry q n j e) (Qatlib.Foundations.PureStateMath.Ket (cleanInput q n s x))=
      entryPhase q n j e x s • Qatlib.Foundations.PureStateMath.Ket (cleanInput q n (entryOutput q n j e x s) x) := by
  simp only [ordinaryEntry,runWord_append]
  rw [show runWord (comparator q n j) (Qatlib.Foundations.PureStateMath.Ket (cleanInput q n s x))=
    Qatlib.Foundations.PureStateMath.Ket (filledInput q n s x (equalityValue q j x)) from comparator_basis q n j s x,
    entryCentral_filled,runWord_smul]
  change entryPhase q n j e x s • runWord (wordAdjoint (comparator q n j))
    (Qatlib.Foundations.PureStateMath.Ket (filledInput q n (entryOutput q n j e x s) x (equalityValue q j x))) = _
  rw [show runWord (wordAdjoint (comparator q n j))
    (Qatlib.Foundations.PureStateMath.Ket (filledInput q n (entryOutput q n j e x s) x (equalityValue q j x)))=
    Qatlib.Foundations.PureStateMath.Ket (cleanInput q n (entryOutput q n j e x s) x) from
    comparator_inverse_basis q n j (entryOutput q n j e x s) x]

theorem entry_inactive (q n j : ℕ) (e : Entry n) (s : Reg (wireCount q n)) (x : Reg q)
    (hne : booleanWordLSBValue q x≠j) :
    runWord (ordinaryEntry q n j e) (Qatlib.Foundations.PureStateMath.Ket (cleanInput q n s x))=Qatlib.Foundations.PureStateMath.Ket (cleanInput q n s x) := by
  rw [entry_basis]
  simp [entryPhase,entryOutput,equalityValue,hne]

/-- Output background in the actual chronological entry order. -/
def foldOutput (q n : ℕ) : List (Entry n × ℕ) → Reg q → Reg (wireCount q n) → Reg (wireCount q n)
  | [], _, s => s
  | ej::xs, x, s => foldOutput q n xs x (entryOutput q n ej.2 ej.1 x s)

noncomputable def foldPhase (q n : ℕ) : List (Entry n × ℕ) → Reg q → Reg (wireCount q n) → ℂ
  | [], _, _ => 1
  | ej::xs, x, s => entryPhase q n ej.2 ej.1 x s *
      foldPhase q n xs x (entryOutput q n ej.2 ej.1 x s)

theorem foldOutput_aux (q n : ℕ) (xs : List (Entry n × ℕ)) (x : Reg q)
    (s : Reg (wireCount q n)) (w : Fin (wireCount q n)) (hw : w.val<auxWidth q) :
    foldOutput q n xs x s w=s w := by
  induction xs generalizing s with
  | nil => rfl
  | cons ej xs ih =>
    rw [foldOutput,ih,entryOutput_aux q n ej.2 ej.1 x s w hw]

theorem entryList_basis (q n : ℕ) (xs : List (Entry n × ℕ))
    (s : Reg (wireCount q n)) (x : Reg q) :
    runWord (xs.flatMap (fun ej => ordinaryEntry q n ej.2 ej.1)) (Qatlib.Foundations.PureStateMath.Ket (cleanInput q n s x))=
      foldPhase q n xs x s • Qatlib.Foundations.PureStateMath.Ket (cleanInput q n (foldOutput q n xs x s) x) := by
  induction xs generalizing s with
  | nil => simp [runWord,reflectionCompile,foldPhase,foldOutput]
  | cons ej xs ih =>
    rw [List.flatMap_cons,runWord_append,entry_basis,runWord_smul,ih,smul_smul]
    rfl

/-- Actual cached whole SELECT, retaining its exact zipIdx/flatMap order. -/
theorem select_basis {n : ℕ} (p : Packet n)
    (s : Reg (wireCount (labelWidth p) n)) (x : Reg (labelWidth p)) :
    runWord (ordinarySelect p) (Qatlib.Foundations.PureStateMath.Ket (cleanInput (labelWidth p) n s x))=
      foldPhase (labelWidth p) n p.entries.zipIdx x s •
        Qatlib.Foundations.PureStateMath.Ket (cleanInput (labelWidth p) n (foldOutput (labelWidth p) n p.entries.zipIdx x s) x) :=
  entryList_basis _ _ _ _ _

private theorem entryList_inactive (q n : ℕ) (xs : List (Entry n × ℕ))
    (s : Reg (wireCount q n)) (x : Reg q) :
    (∀ ej ∈ xs,booleanWordLSBValue q x≠ej.2) →
      runWord (xs.flatMap (fun ej => ordinaryEntry q n ej.2 ej.1)) (Qatlib.Foundations.PureStateMath.Ket (cleanInput q n s x))=
        Qatlib.Foundations.PureStateMath.Ket (cleanInput q n s x) := by
  induction xs with
  | nil => intro _; simp [runWord,reflectionCompile]
  | cons ej xs ih =>
    intro hn
    rw [List.flatMap_cons,runWord_append,
      entry_inactive q n ej.2 ej.1 s x (hn ej (by simp))]
    exact ih (fun d hd => hn d (by simp [hd]))

/-- Padding labels are genuine identity sectors of the actual SELECT.
The raw LSB label is never reduced modulo the actual entry-list length. -/
theorem select_padding {n : ℕ} (p : Packet n)
    (s : Reg (wireCount (labelWidth p) n)) (x : Reg (labelWidth p))
    (hpad : p.entries.length≤booleanWordLSBValue (labelWidth p) x) :
    runWord (ordinarySelect p) (Qatlib.Foundations.PureStateMath.Ket (cleanInput (labelWidth p) n s x))=
      Qatlib.Foundations.PureStateMath.Ket (cleanInput (labelWidth p) n s x) := by
  apply entryList_inactive
  intro ej hej
  have hm : ej.2 ∈ p.entries.zipIdx.map Prod.snd := List.mem_map.mpr ⟨ej,hej,rfl⟩
  rw [List.zipIdx_map_snd] at hm
  obtain ⟨i,hi,hji⟩ := List.mem_range'.mp hm
  simp only [Nat.zero_add,Nat.one_mul] at hji
  omega

/-- Exact coherent action, allowing different labels and arbitrary entangled
suffix backgrounds in the same finite superposition. No norm estimate or
basis-column error is extrapolated here. -/
theorem select_coherent {n : ℕ} (p : Packet n) (S : Type) [Fintype S]
    (s : S → Reg (wireCount (labelWidth p) n)) (x : S → Reg (labelWidth p)) (c : S → ℂ) :
    runWord (ordinarySelect p) (∑ t,c t • Qatlib.Foundations.PureStateMath.Ket (cleanInput (labelWidth p) n (s t) (x t)))=
      ∑ t,(c t*foldPhase (labelWidth p) n p.entries.zipIdx (x t) (s t)) •
        Qatlib.Foundations.PureStateMath.Ket (cleanInput (labelWidth p) n
          (foldOutput (labelWidth p) n p.entries.zipIdx (x t) (s t)) (x t)) := by
  rw [runWord_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [runWord_smul,select_basis,smul_smul]

end QuantumAlgorithmResearch.DenseHistory.FinitePauliSelectAction
