import QuantumAlgorithmResearch.DenseHistory.PauliDyadicWeights
import QuantumAlgorithmResearch.DenseHistory.FinitePauliPlacement
import QuantumAlgorithmResearch.DenseHistory.TaylorPreparationPlacement
import QuantumAlgorithmResearch.DenseHistory.TaylorLengthFlags
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.ReferenceError.MixturePaths

/-!
Actual finite ordinary and controlled Pauli-source words from the cached
dyadic packet. PREPARE is the real placed automatic tree word, with K=a=0
and all original n data wires retained. Each cached entry is selected by
its actual list index using the fixed equality word, its actual central
Pauli tags, and the literal inverse of that same equality word.

The ordinary width is aH+n, aH=PreparationPlacement.bankOffset(q). The
controlled width is (aH+n)+1: outer control 0, every old wire shifted by one.
Both PREPARE and comparison are shifted unconditionally; only the central
known Pauli words are controlled. Renaming gives the actual elementary
wire addresses; no routing operation or oracle is substituted for gates.

Only finite constructors, gate legality and actual lengths are proved here.
No corner, source success law, Hamiltonian approximation or kappa allocation
is assumed or certified.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.FinitePauliSourceWord

open Matrix TaylorFiniteInstructions TaylorInstructionEmbedding

open PauliDyadicWeights TaylorPrefixMasses

def auxWidth (q : ℕ) : ℕ := TaylorPreparationPlacement.bankOffset q
def wireCount (q n : ℕ) : ℕ := auxWidth q+n
def controlledWireCount (q n : ℕ) : ℕ := wireCount q n+1
def labelWidth {n : ℕ} (p : Packet n) : ℕ := width (weights p)

theorem auxWidth_large (q : ℕ) : 11≤auxWidth q := by
  dsimp [auxWidth,TaylorPreparationPlacement.bankOffset,TaylorPreparationPlacement.compareWidth]
  omega

def zeroWire (q n : ℕ) : Fin (wireCount q n) := ⟨0,by
  have h := auxWidth_large q
  dsimp [wireCount]
  omega⟩

def flagWire (q n : ℕ) : Fin (wireCount q n) := ⟨q+(20*q+10),by
  dsimp [wireCount,auxWidth,TaylorPreparationPlacement.bankOffset,TaylorPreparationPlacement.compareWidth]
  omega⟩

/-- None uses real auxiliary wire 1 only as the ignored I-Pauli target.
Some i is always the original data wire aH+i, never a resized data register. -/
def targetWire (q n : ℕ) : Option (Fin n) → Fin (wireCount q n)
  | none => ⟨1,by have h := auxWidth_large q; dsimp [wireCount]; omega⟩
  | some i => ⟨auxWidth q+i.val,by have hi := i.isLt; dsimp [wireCount]; omega⟩

theorem zero_ne_flag (q n : ℕ) : zeroWire q n≠flagWire q n := by
  intro h
  have hv := congrArg Fin.val h
  change 0=q+(20*q+10) at hv
  omega

theorem zero_ne_target (q n : ℕ) (t : Option (Fin n)) : zeroWire q n≠targetWire q n t := by
  intro h
  have hv := congrArg Fin.val h
  cases t with
  | none => change 0=1 at hv; omega
  | some i =>
    change 0=auxWidth q+i.val at hv
    have ha := auxWidth_large q
    omega

theorem flag_ne_target (q n : ℕ) (t : Option (Fin n)) : flagWire q n≠targetWire q n t := by
  intro h
  have hv := congrArg Fin.val h
  cases t with
  | none => change q+(20*q+10)=1 at hv; omega
  | some i =>
    change q+(20*q+10)=auxWidth q+i.val at hv
    dsimp [auxWidth,TaylorPreparationPlacement.bankOffset,TaylorPreparationPlacement.compareWidth] at hv
    omega

/-- The old source wires keep their order behind a newly added first control. -/
def shift (N : ℕ) : Fin N ↪ Fin (N+1) where
  toFun i := i.succ
  inj' := by
    intro i j h
    apply Fin.ext
    have hv := congrArg Fin.val h
    change i.val+1=j.val+1 at hv
    omega

def outerWire (N : ℕ) : Fin (N+1) := ⟨0,by omega⟩

theorem outer_ne_shift {N : ℕ} (i : Fin N) : outerWire N≠shift N i := by
  intro h
  have hv := congrArg Fin.val h
  change 0=i.val+1 at hv
  omega

def ordinaryCentral (q n : ℕ) (t : Option (Fin n)) (p : Pauli1) (negative : Bool) :
    List (Instruction (wireCount q n)) :=
  FinitePauliPlacement.ordinary (zeroWire q n) (flagWire q n) (targetWire q n t)
    (zero_ne_flag q n) (zero_ne_target q n t) (flag_ne_target q n t) p negative

def controlledCentral (q n : ℕ) (t : Option (Fin n)) (p : Pauli1) (negative : Bool) :
    List (Instruction (controlledWireCount q n)) :=
  FinitePauliPlacement.controlled (outerWire (wireCount q n))
    (shift (wireCount q n) (flagWire q n)) (shift (wireCount q n) (targetWire q n t))
    (outer_ne_shift _) (outer_ne_shift _)
    (fun h => flag_ne_target q n t ((shift (wireCount q n)).injective h)) p negative

theorem ordinaryCentral_legal (q n : ℕ) (t : Option (Fin n)) (p : Pauli1) (neg : Bool) :
    reflectionLegal ((ordinaryCentral q n t p neg).map interpret) :=
  FinitePauliPlacement.ordinary_legal _ _ _ _ _ _ _ _

theorem controlledCentral_legal (q n : ℕ) (t : Option (Fin n)) (p : Pauli1) (neg : Bool) :
    reflectionLegal ((controlledCentral q n t p neg).map interpret) :=
  FinitePauliPlacement.controlled_legal _ _ _ _ _ _ _ _

theorem ordinaryCentral_length (q n : ℕ) (t : Option (Fin n)) (p : Pauli1) (neg : Bool) :
    (ordinaryCentral q n t p neg).length=
      FinitePauliCentral.pauliCost false p+(if neg then 4 else 0) :=
  FinitePauliPlacement.ordinary_length _ _ _ _ _ _ _ _

theorem controlledCentral_length (q n : ℕ) (t : Option (Fin n)) (p : Pauli1) (neg : Bool) :
    (controlledCentral q n t p neg).length=
      FinitePauliCentral.pauliCost true p+(if neg then 3 else 0) :=
  FinitePauliPlacement.controlled_length _ _ _ _ _ _ _ _

def bondLeft {n : ℕ} (j : Fin (n-1)) : Fin n := ⟨j.val,by have hj := j.isLt; omega⟩
def bondRight {n : ℕ} (j : Fin (n-1)) : Fin n := ⟨j.val+1,by have hj := j.isLt; omega⟩

def ordinaryPauliTerm (q n : ℕ) : TermTag n → List (Instruction (wireCount q n))
  | .inl j => ordinaryCentral q n (some j) .X false
  | .inr j => ordinaryCentral q n (some (bondLeft j)) .Z false ++
      ordinaryCentral q n (some (bondRight j)) .Z false

def controlledPauliTerm (q n : ℕ) : TermTag n → List (Instruction (controlledWireCount q n))
  | .inl j => controlledCentral q n (some j) .X false
  | .inr j => controlledCentral q n (some (bondLeft j)) .Z false ++
      controlledCentral q n (some (bondRight j)) .Z false

/-- Exactly one sign operation per cached entry, separately from its Pauli support. -/
def ordinaryEntryCentral (q n : ℕ) (e : Entry n) : List (Instruction (wireCount q n)) :=
  ordinaryPauliTerm q n e.tag ++ ordinaryCentral q n none .I (negative e)

def controlledEntryCentral (q n : ℕ) (e : Entry n) : List (Instruction (controlledWireCount q n)) :=
  controlledPauliTerm q n e.tag ++ controlledCentral q n none .I (negative e)

private theorem legal_append {N : ℕ} (u v : List (Instruction N))
    (hu : reflectionLegal (u.map interpret)) (hv : reflectionLegal (v.map interpret)) :
    reflectionLegal ((u++v).map interpret) := by
  rw [List.map_append,reflectionLegal_append]
  exact ⟨hu,hv⟩

private theorem legal_adjoint {N : ℕ} (u : List (Instruction N))
    (hu : reflectionLegal (u.map interpret)) :
    reflectionLegal ((wordAdjoint u).map interpret) := by
  rw [interpret_wordAdjoint]
  exact reflectionAdjoint_legal _ hu

theorem ordinaryPauliTerm_legal (q n : ℕ) (tag : TermTag n) :
    reflectionLegal ((ordinaryPauliTerm q n tag).map interpret) := by
  cases tag with
  | inl j => exact ordinaryCentral_legal _ _ _ _ _
  | inr j => exact legal_append _ _ (ordinaryCentral_legal _ _ _ _ _) (ordinaryCentral_legal _ _ _ _ _)

theorem controlledPauliTerm_legal (q n : ℕ) (tag : TermTag n) :
    reflectionLegal ((controlledPauliTerm q n tag).map interpret) := by
  cases tag with
  | inl j => exact controlledCentral_legal _ _ _ _ _
  | inr j => exact legal_append _ _ (controlledCentral_legal _ _ _ _ _) (controlledCentral_legal _ _ _ _ _)

theorem ordinaryEntryCentral_legal (q n : ℕ) (e : Entry n) :
    reflectionLegal ((ordinaryEntryCentral q n e).map interpret) :=
  legal_append _ _ (ordinaryPauliTerm_legal _ _ _) (ordinaryCentral_legal _ _ _ _ _)

theorem controlledEntryCentral_legal (q n : ℕ) (e : Entry n) :
    reflectionLegal ((controlledEntryCentral q n e).map interpret) :=
  legal_append _ _ (controlledPauliTerm_legal _ _ _) (controlledCentral_legal _ _ _ _ _)

theorem ordinaryEntryCentral_length (q n : ℕ) (e : Entry n) :
    (ordinaryEntryCentral q n e).length≤10 := by
  have hsign : (if negative e then 4 else 0)≤4 := by split <;> omega
  cases ht : e.tag with
  | inl j =>
    simp only [ordinaryEntryCentral,ht,ordinaryPauliTerm,List.length_append,
      ordinaryCentral_length,FinitePauliCentral.pauliCost,Bool.false_eq_true,if_false]
    omega
  | inr j =>
    simp only [ordinaryEntryCentral,ht,ordinaryPauliTerm,List.length_append,
      ordinaryCentral_length,FinitePauliCentral.pauliCost,Bool.false_eq_true,if_false]
    omega

theorem controlledEntryCentral_length (q n : ℕ) (e : Entry n) :
    (controlledEntryCentral q n e).length≤41 := by
  have hsign : (if negative e then 3 else 0)≤3 := by split <;> omega
  cases ht : e.tag with
  | inl j =>
    simp only [controlledEntryCentral,ht,controlledPauliTerm,List.length_append,
      controlledCentral_length,FinitePauliCentral.pauliCost,if_true,Bool.false_eq_true,if_false]
    omega
  | inr j =>
    simp only [controlledEntryCentral,ht,controlledPauliTerm,List.length_append,
      controlledCentral_length,FinitePauliCentral.pauliCost,if_true,Bool.false_eq_true,if_false]
    omega

/-- The whole comparison prefix embeds unchanged before all PREPARE work/data. -/
def comparisonPlacement (q n : ℕ) :
    Fin (q+(20*q+10)+1) ↪ Fin (wireCount q n) where
  toFun i := ⟨i.val,by
    have hi := i.isLt
    dsimp [wireCount,auxWidth,TaylorPreparationPlacement.bankOffset,TaylorPreparationPlacement.compareWidth]
    omega⟩
  inj' := by
    intro i j h
    exact Fin.ext (congrArg (fun z : Fin (wireCount q n) => z.val) h)

def comparator (q n j : ℕ) : List (Instruction (wireCount q n)) :=
  renameWord (comparisonPlacement q n) (TaylorLengthFlags.fixedEqualityInstructions q j)

def controlledComparator (q n j : ℕ) : List (Instruction (controlledWireCount q n)) :=
  renameWord (shift (wireCount q n)) (comparator q n j)

private theorem fixedEquality_legal (q j : ℕ) :
    reflectionLegal ((TaylorLengthFlags.fixedEqualityInstructions q j).map interpret) :=
  renameWord_legal (TaylorLengthFlags.equalityEmbedding q j) _
    (TaylorLengthFlags.equality_resources q j).1

theorem comparator_legal (q n j : ℕ) : reflectionLegal ((comparator q n j).map interpret) :=
  renameWord_legal _ _ (fixedEquality_legal q j)

theorem controlledComparator_legal (q n j : ℕ) :
    reflectionLegal ((controlledComparator q n j).map interpret) :=
  renameWord_legal _ _ (comparator_legal q n j)

theorem comparator_length (q n j : ℕ) : (comparator q n j).length≤600*q+301 := by
  rw [comparator,renameWord_length,TaylorLengthFlags.fixedEqualityInstructions,renameWord_length]
  exact (TaylorLengthFlags.equality_resources q j).2.1

theorem controlledComparator_length (q n j : ℕ) :
    (controlledComparator q n j).length=(comparator q n j).length := renameWord_length _ _

def ordinaryEntry (q n j : ℕ) (e : Entry n) : List (Instruction (wireCount q n)) :=
  let C := comparator q n j
  C ++ ordinaryEntryCentral q n e ++ wordAdjoint C

def controlledEntry (q n j : ℕ) (e : Entry n) : List (Instruction (controlledWireCount q n)) :=
  let C := controlledComparator q n j
  C ++ controlledEntryCentral q n e ++ wordAdjoint C

theorem ordinaryEntry_legal (q n j : ℕ) (e : Entry n) :
    reflectionLegal ((ordinaryEntry q n j e).map interpret) :=
  legal_append _ _
    (legal_append _ _ (comparator_legal q n j) (ordinaryEntryCentral_legal q n e))
    (legal_adjoint _ (comparator_legal q n j))

theorem controlledEntry_legal (q n j : ℕ) (e : Entry n) :
    reflectionLegal ((controlledEntry q n j e).map interpret) :=
  legal_append _ _
    (legal_append _ _ (controlledComparator_legal q n j) (controlledEntryCentral_legal q n e))
    (legal_adjoint _ (controlledComparator_legal q n j))

theorem ordinaryEntry_length (q n j : ℕ) (e : Entry n) :
    (ordinaryEntry q n j e).length≤1200*q+612 := by
  have hc := comparator_length q n j
  have hp := ordinaryEntryCentral_length q n e
  simp only [ordinaryEntry,List.length_append,wordAdjoint_length]
  omega

theorem controlledEntry_length (q n j : ℕ) (e : Entry n) :
    (controlledEntry q n j e).length≤1200*q+643 := by
  have hc := comparator_length q n j
  have hp := controlledEntryCentral_length q n e
  simp only [controlledEntry,List.length_append,wordAdjoint_length,controlledComparator_length]
  omega

/-- zipIdx preserves the actual cached field-then-bond order, including zeros. -/
def ordinarySelect {n : ℕ} (p : Packet n) : List (Instruction (wireCount (labelWidth p) n)) :=
  p.entries.zipIdx.flatMap (fun ej => ordinaryEntry (labelWidth p) n ej.2 ej.1)

def controlledSelect {n : ℕ} (p : Packet n) : List (Instruction (controlledWireCount (labelWidth p) n)) :=
  p.entries.zipIdx.flatMap (fun ej => controlledEntry (labelWidth p) n ej.2 ej.1)

private theorem flatMap_legal {N : ℕ} {X : Type} (xs : List X) (f : X → List (Instruction N))
    (hf : ∀ x, reflectionLegal ((f x).map interpret)) :
    reflectionLegal ((xs.flatMap f).map interpret) := by
  intro g hg
  obtain ⟨tag,htag,rfl⟩ := List.mem_map.mp hg
  obtain ⟨x,hx,htag⟩ := List.mem_flatMap.mp htag
  exact hf x _ (List.mem_map.mpr ⟨tag,htag,rfl⟩)

private theorem flatMap_length_le {X Y : Type} (xs : List X) (f : X → List Y)
    (B : ℕ) (hf : ∀ x, (f x).length≤B) : (xs.flatMap f).length≤xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    exact (add_le_add (hf x) ih).trans_eq (Nat.add_comm _ _)

theorem ordinarySelect_legal {n : ℕ} (p : Packet n) :
    reflectionLegal ((ordinarySelect p).map interpret) :=
  flatMap_legal p.entries.zipIdx
    (fun ej => ordinaryEntry (labelWidth p) n ej.2 ej.1)
    (fun ej => ordinaryEntry_legal _ _ ej.2 ej.1)

theorem controlledSelect_legal {n : ℕ} (p : Packet n) :
    reflectionLegal ((controlledSelect p).map interpret) :=
  flatMap_legal p.entries.zipIdx
    (fun ej => controlledEntry (labelWidth p) n ej.2 ej.1)
    (fun ej => controlledEntry_legal _ _ ej.2 ej.1)

theorem ordinarySelect_length {n : ℕ} (p : Packet n) :
    (ordinarySelect p).length≤p.entries.length*(1200*labelWidth p+612) := by
  have h := flatMap_length_le p.entries.zipIdx
    (fun ej => ordinaryEntry (labelWidth p) n ej.2 ej.1) (1200*labelWidth p+612)
    (fun ej => ordinaryEntry_length _ _ ej.2 ej.1)
  simpa only [ordinarySelect,List.length_zipIdx] using h

theorem controlledSelect_length {n : ℕ} (p : Packet n) :
    (controlledSelect p).length≤p.entries.length*(1200*labelWidth p+643) := by
  have h := flatMap_length_le p.entries.zipIdx
    (fun ej => controlledEntry (labelWidth p) n ej.2 ej.1) (1200*labelWidth p+643)
    (fun ej => controlledEntry_length _ _ ej.2 ej.1)
  simpa only [controlledSelect,List.length_zipIdx] using h

/-- This exact placed PREPARE uses all comparison/work capacity in aH. -/
def prepare {n : ℕ} (p : Packet n) (kH : ℕ) : List (Instruction (wireCount (labelWidth p) n)) :=
  TaylorPreparationPlacement.instructions (weights p) kH 0 0 n

def controlledPrepare {n : ℕ} (p : Packet n) (kH : ℕ) :
    List (Instruction (controlledWireCount (labelWidth p) n)) :=
  renameWord (shift (wireCount (labelWidth p) n)) (prepare p kH)

def ordinary {n : ℕ} (p : Packet n) (kH : ℕ) : List (Instruction (wireCount (labelWidth p) n)) :=
  prepare p kH ++ ordinarySelect p ++ wordAdjoint (prepare p kH)

def controlled {n : ℕ} (p : Packet n) (kH : ℕ) :
    List (Instruction (controlledWireCount (labelWidth p) n)) :=
  controlledPrepare p kH ++ controlledSelect p ++ wordAdjoint (controlledPrepare p kH)

theorem prepare_legal {n : ℕ} (p : Packet n) (kH : ℕ) :
    reflectionLegal ((prepare p kH).map interpret) :=
  (TaylorPreparationPlacement.resources (weights p) kH 0 0 n).1

theorem controlledPrepare_legal {n : ℕ} (p : Packet n) (kH : ℕ) :
    reflectionLegal ((controlledPrepare p kH).map interpret) :=
  renameWord_legal _ _ (prepare_legal p kH)

theorem ordinary_legal {n : ℕ} (p : Packet n) (kH : ℕ) :
    reflectionLegal ((ordinary p kH).map interpret) :=
  legal_append _ _
    (legal_append _ _ (prepare_legal p kH) (ordinarySelect_legal p))
    (legal_adjoint _ (prepare_legal p kH))

theorem controlled_legal {n : ℕ} (p : Packet n) (kH : ℕ) :
    reflectionLegal ((controlled p kH).map interpret) :=
  legal_append _ _
    (legal_append _ _ (controlledPrepare_legal p kH) (controlledSelect_legal p))
    (legal_adjoint _ (controlledPrepare_legal p kH))

theorem ordinary_length {n : ℕ} (p : Packet n) (kH : ℕ) :
    (ordinary p kH).length=2*(prepare p kH).length+(ordinarySelect p).length := by
  simp only [ordinary,List.length_append,wordAdjoint_length]
  omega

theorem controlled_length {n : ℕ} (p : Packet n) (kH : ℕ) :
    (controlled p kH).length=2*(prepare p kH).length+(controlledSelect p).length := by
  simp only [controlled,List.length_append,wordAdjoint_length,controlledPrepare,renameWord_length]
  omega

theorem ordinary_length_le {n : ℕ} (p : Packet n) (kH : ℕ) :
    (ordinary p kH).length≤2*(prepare p kH).length+p.entries.length*(1200*labelWidth p+612) := by
  rw [ordinary_length]
  exact Nat.add_le_add_left (ordinarySelect_length p) _

theorem controlled_length_le {n : ℕ} (p : Packet n) (kH : ℕ) :
    (controlled p kH).length≤2*(prepare p kH).length+p.entries.length*(1200*labelWidth p+643) := by
  rw [controlled_length]
  exact Nat.add_le_add_left (controlledSelect_length p) _

theorem resources {n : ℕ} (p : Packet n) (kH : ℕ) :
    QueryCount (reflectionCompile ((ordinary p kH).map interpret))=0 ∧
      GateCount (reflectionCompile ((ordinary p kH).map interpret))=(ordinary p kH).length ∧
      QueryCount (reflectionCompile ((controlled p kH).map interpret))=0 ∧
      GateCount (reflectionCompile ((controlled p kH).map interpret))=(controlled p kH).length := by
  exact ⟨queryCount_reflectionCompile _,by rw [gateCount_reflectionCompile,List.length_map],
    queryCount_reflectionCompile _,by rw [gateCount_reflectionCompile,List.length_map]⟩

end QuantumAlgorithmResearch.DenseHistory.FinitePauliSourceWord
