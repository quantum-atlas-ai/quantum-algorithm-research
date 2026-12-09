import QuantumAlgorithmResearch.DenseHistory.FinitePauliControlledSource
import QuantumAlgorithmResearch.DenseHistory.TaylorRoutedStage
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.LCU
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
open Qatlib.Concepts.BlockEncoding.EncodingCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Actual finite fixed-port supply for the cached Pauli source. The physical
constructor renames the actual complete controlled word: local outer wire
zero goes to the Taylor flag, old source-bank bits to the selected full bank
slot, and original data bits to the original data suffix.

The full matrix bridge uses the actual complete bank reader and the existing
context program; all prefix/other-bank/data amplitudes are retained. There
is no clean-work, corner, source-success or normalization-change assumption.
Every port is a real Fin K, so K=0 creates no source call.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.FinitePauliPortSource

open Matrix TaylorFiniteInstructions TaylorInstructionEmbedding
open TaylorPhysicalBankSwap TaylorBankCoordinates TaylorControlledFresh
open PauliDyadicWeights
open scoped Classical BigOperators

abbrev offset (q : ℕ) := TaylorSelectStage.bankOffset q
abbrev physicalWidth (q K a n : ℕ) := TaylorSelectStage.wireCount q K a n
abbrev Physical (q K a n : ℕ) := Reg (physicalWidth q K a n)

private theorem bank_ne_data (q K a n : ℕ) (p : Fin K) (b : Fin a) (d : Fin n) :
    bankWire (offset q) K a n p b≠dataWire (offset q) K a n d := by
  intro h
  have hv := congrArg (fun z : Fin (physicalWidth q K a n) => z.val) h
  have hb := (bankWire_bounds (offset q) K a n p b).2
  change (bankWire (offset q) K a n p b).val=offset q+K*a+d.val at hv
  omega

/-- All old source bits keep their bank/data roles. -/
def oldEmbedding (q K a n : ℕ) (p : Fin K) : Fin (a+n) ↪ Fin (physicalWidth q K a n) where
  toFun := Fin.addCases (bankWire (offset q) K a n p) (dataWire (offset q) K a n)
  inj' := by
    intro i
    refine Fin.addCases (fun b => ?_) (fun d => ?_) i
    · intro j
      refine Fin.addCases (fun b' => ?_) (fun d' => ?_) j
      · intro h
        have hb : bankWire (offset q) K a n p b=bankWire (offset q) K a n p b' := by
          simpa only [Fin.addCases_left] using h
        exact congrArg (Fin.castAdd n) ((bankWire_eq_iff (offset q) K a n p p b b').mp hb).2
      · intro h
        have hb : bankWire (offset q) K a n p b=dataWire (offset q) K a n d' := by
          simpa only [Fin.addCases_left,Fin.addCases_right] using h
        exact False.elim (bank_ne_data q K a n p b d' hb)
    · intro j
      refine Fin.addCases (fun b' => ?_) (fun d' => ?_) j
      · intro h
        have hb : dataWire (offset q) K a n d=bankWire (offset q) K a n p b' := by
          simpa only [Fin.addCases_left,Fin.addCases_right] using h
        exact False.elim (bank_ne_data q K a n p b' d hb.symm)
      · intro h
        have hd : dataWire (offset q) K a n d=dataWire (offset q) K a n d' := by
          simpa only [Fin.addCases_right] using h
        have hv := congrArg (fun z : Fin (physicalWidth q K a n) => z.val) hd
        have hdd : d=d' := by
          apply Fin.ext
          change offset q+K*a+d.val=offset q+K*a+d'.val at hv
          omega
        exact congrArg (Fin.natAdd a) hdd

@[simp] theorem oldEmbedding_bank (q K a n : ℕ) (p : Fin K) (b : Fin a) :
    oldEmbedding q K a n p (Fin.castAdd n b)=bankWire (offset q) K a n p b := by
  simp [oldEmbedding]

@[simp] theorem oldEmbedding_data (q K a n : ℕ) (p : Fin K) (d : Fin n) :
    oldEmbedding q K a n p (Fin.natAdd a d)=dataWire (offset q) K a n d := by
  simp [oldEmbedding]

private theorem oldEmbedding_lower (q K a n : ℕ) (p : Fin K) (i : Fin (a+n)) :
    offset q≤(oldEmbedding q K a n p i).val := by
  refine Fin.addCases (fun b => ?_) (fun d => ?_) i
  · simpa only [oldEmbedding_bank] using (bankWire_bounds (offset q) K a n p b).1
  · rw [oldEmbedding_data]
    change offset q≤offset q+K*a+d.val
    omega

private theorem flag_ne_old (q K a n : ℕ) (p : Fin K) (i : Fin (a+n)) :
    TaylorSelectStage.flagWire q K a n≠oldEmbedding q K a n p i := by
  intro h
  have hv := congrArg (fun z : Fin (physicalWidth q K a n) => z.val) h
  have hf := TaylorSelectStage.flagWire_before_bank q K a n
  have ho := oldEmbedding_lower q K a n p i
  dsimp only [offset] at ho
  change (TaylorSelectStage.flagWire q K a n).val=(oldEmbedding q K a n p i).val at hv
  omega

/-- A genuine injection of the complete local outer/bank/data register. -/
def placement (q K a n : ℕ) (p : Fin K) : Fin ((a+n)+1) ↪ Fin (physicalWidth q K a n) where
  toFun := Fin.cases (TaylorSelectStage.flagWire q K a n) (oldEmbedding q K a n p)
  inj' := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro k
      refine Fin.cases ?_ (fun l => ?_) k
      · intro _; rfl
      · intro h
        exact False.elim (flag_ne_old q K a n p l h)
    · intro k
      refine Fin.cases ?_ (fun l => ?_) k
      · intro h
        exact False.elim (flag_ne_old q K a n p j h.symm)
      · intro h
        exact congrArg Fin.succ ((oldEmbedding q K a n p).injective h)

@[simp] theorem placement_zero (q K a n : ℕ) (p : Fin K) :
    placement q K a n p 0=TaylorSelectStage.flagWire q K a n := rfl

@[simp] theorem placement_bank (q K a n : ℕ) (p : Fin K) (b : Fin a) :
    placement q K a n p (Fin.castAdd n b).succ=bankWire (offset q) K a n p b := by
  simp [placement]

@[simp] theorem placement_data (q K a n : ℕ) (p : Fin K) (d : Fin n) :
    placement q K a n p (Fin.natAdd a d).succ=dataWire (offset q) K a n d := by
  simp [placement]

def localRead (q K a n : ℕ) (p : Fin K) (x : Physical q K a n) : Reg ((a+n)+1) :=
  fun i => x (placement q K a n p i)

@[simp] theorem localRead_zero (q K a n : ℕ) (p : Fin K) (x : Physical q K a n) :
    localRead q K a n p x 0=x (TaylorSelectStage.flagWire q K a n) := rfl

@[simp] theorem localRead_bank (q K a n : ℕ) (p : Fin K) (x : Physical q K a n) (b : Fin a) :
    localRead q K a n p x (Fin.castAdd n b).succ=readBank (offset q) K a n x p b := by
  simp [localRead,readBank]

@[simp] theorem localRead_data (q K a n : ℕ) (p : Fin K) (x : Physical q K a n) (d : Fin n) :
    localRead q K a n p x (Fin.natAdd a d).succ=readData (offset q) K a n x d := by
  simp [localRead,readData]

private theorem prefix_flag_read (q K a n : ℕ) (x : Physical q K a n) :
    readPrefix (offset q) K a n x (TaylorRoutedStage.prefixFlag q)=
      x (TaylorSelectStage.flagWire q K a n) := rfl

/-- Every outside physical bit is retained: all other prefix bits and all
other complete bank slots. The selected bank and all data belong to localRead. -/
def Spectators (q K a n : ℕ) (p : Fin K) (x y : Physical q K a n) : Prop :=
  (∀ i : Fin (offset q), i≠TaylorRoutedStage.prefixFlag q →
    readPrefix (offset q) K a n x i=readPrefix (offset q) K a n y i) ∧
  (∀ s : Fin K, s≠p → readBank (offset q) K a n x s=readBank (offset q) K a n y s)

private theorem prefix_outside (q K a n : ℕ) (p : Fin K) (i : Fin (offset q))
    (hi : i≠TaylorRoutedStage.prefixFlag q) :
    ¬∃ j, placement q K a n p j=prefixWire (offset q) K a n i := by
  rintro ⟨j,hj⟩
  cases j using Fin.cases with
  | zero =>
    apply hi
    apply Fin.ext
    have hv := congrArg (fun z : Fin (physicalWidth q K a n) => z.val) hj
    change q+(20*q+10)=i.val at hv
    exact hv.symm
  | succ j =>
    have ho := oldEmbedding_lower q K a n p j
    have hv := congrArg (fun z : Fin (physicalWidth q K a n) => z.val) hj
    change (oldEmbedding q K a n p j).val=i.val at hv
    have hh := i.isLt
    omega

private theorem bank_outside (q K a n : ℕ) (p s : Fin K) (hs : s≠p) (b : Fin a) :
    ¬∃ j, placement q K a n p j=bankWire (offset q) K a n s b := by
  rintro ⟨j,hj⟩
  cases j using Fin.cases with
  | zero =>
    have hf := TaylorSelectStage.flagWire_before_bank q K a n
    have hb := (bankWire_bounds (offset q) K a n s b).1
    have hv := congrArg (fun z : Fin (physicalWidth q K a n) => z.val) hj
    change (TaylorSelectStage.flagWire q K a n).val=(bankWire (offset q) K a n s b).val at hv
    dsimp only [offset] at hv
    change TaylorSelectStage.bankOffset q≤
      (bankWire (TaylorSelectStage.bankOffset q) K a n s b).val at hb
    omega
  | succ j =>
    have hj' : oldEmbedding q K a n p j=bankWire (offset q) K a n s b := hj
    revert hj'
    refine Fin.addCases (fun b' => ?_) (fun d => ?_) j
    · intro he
      rw [oldEmbedding_bank] at he
      exact hs ((bankWire_eq_iff (offset q) K a n p s b' b).mp he).1.symm
    · intro he
      rw [oldEmbedding_data] at he
      exact bank_ne_data q K a n s b d he.symm

private theorem context_local (q K a n : ℕ) (p : Fin K) (y : Physical q K a n)
    (u : Reg ((a+n)+1)) :
    localRead q K a n p (wireContextExtend (placement q K a n p) y u)=u := by
  funext i
  exact (wire_context_extend ((a+n)+1) (physicalWidth q K a n) (placement q K a n p) y).1 u i

private theorem context_spectators (q K a n : ℕ) (p : Fin K) (y : Physical q K a n)
    (u : Reg ((a+n)+1)) :
    Spectators q K a n p (wireContextExtend (placement q K a n p) y u) y := by
  constructor
  · intro i hi
    exact (wire_context_extend ((a+n)+1) (physicalWidth q K a n)
      (placement q K a n p) y).2.1 u _ (prefix_outside q K a n p i hi)
  · intro s hs
    funext b
    exact (wire_context_extend ((a+n)+1) (physicalWidth q K a n)
      (placement q K a n p) y).2.1 u _ (bank_outside q K a n p s hs b)

private theorem coordinates_injective (q K a n : ℕ) (p : Fin K) (x y : Physical q K a n)
    (hl : localRead q K a n p x=localRead q K a n p y) (hs : Spectators q K a n p x y) : x=y := by
  apply (fullReadEquiv (offset q) K a n).injective
  change (readPrefix (offset q) K a n x,readBankData (offset q) K a n x)=
    (readPrefix (offset q) K a n y,readBankData (offset q) K a n y)
  apply Prod.ext
  · funext i
    by_cases hi : i=TaylorRoutedStage.prefixFlag q
    · subst i
      have h := congrFun hl 0
      simpa only [localRead_zero,prefix_flag_read] using h
    · exact hs.1 i hi
  · apply Prod.ext
    · funext s
      by_cases hp : s=p
      · subst s
        funext b
        exact by simpa only [localRead_bank,readBankData] using congrFun hl (Fin.castAdd n b).succ
      · exact hs.2 s hp
    · funext d
      exact by simpa only [localRead_data,readBankData] using congrFun hl (Fin.natAdd a d).succ

private theorem context_eq_iff (q K a n : ℕ) (p : Fin K) (x y : Physical q K a n)
    (u : Reg ((a+n)+1)) :
    x=wireContextExtend (placement q K a n p) y u ↔
      localRead q K a n p x=u ∧ Spectators q K a n p x y := by
  constructor
  · intro h
    subst x
    exact ⟨context_local q K a n p y u,context_spectators q K a n p y u⟩
  · rintro ⟨hl,hs⟩
    have hc := context_spectators q K a n p y u
    apply coordinates_injective q K a n p x _ (hl.trans (context_local q K a n p y u).symm)
    exact ⟨fun i hi => (hs.1 i hi).trans (hc.1 i hi).symm,
      fun s hp => (hs.2 s hp).trans (hc.2 s hp).symm⟩

private theorem context_read_self (q K a n : ℕ) (p : Fin K) (y : Physical q K a n) :
    wireContextExtend (placement q K a n p) y (localRead q K a n p y)=y := by
  apply Eq.symm
  exact (context_eq_iff q K a n p y y _).mpr
    ⟨rfl,⟨fun _ _ => rfl,fun _ _ => rfl⟩⟩

private theorem context_embed_apply (q K a n : ℕ) (p : Fin K) (x y : Physical q K a n)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg ((a+n)+1))) :
    wireContextEmbed (placement q K a n p) y ψ x=
      ψ (localRead q K a n p x)*(if Spectators q K a n p x y then (1:ℂ) else 0) := by
  have he (u : Reg ((a+n)+1)) : x=wireContextExtend (placement q K a n p) y u ↔
      u=localRead q K a n p x ∧ Spectators q K a n p x y := by
    rw [context_eq_iff]
    exact and_congr_left (fun _ => eq_comm)
  simp only [wireContextEmbed,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Qatlib.Foundations.PureStateMath.Ket]
  simp_rw [he]
  by_cases hs : Spectators q K a n p x y
  · simp [hs,mul_ite]
  · simp [hs]

private theorem local_coordinates (q K a n : ℕ) (p : Fin K) (x : Physical q K a n) :
    FinitePauliControlPrefix.readEquiv (a+n) (localRead q K a n p x)=
      (x (TaylorSelectStage.flagWire q K a n),
        (regAppendEquiv a n).symm (readBank (offset q) K a n x p,readData (offset q) K a n x)) := by
  apply Prod.ext
  · rfl
  · apply (regAppendEquiv a n).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · funext b
      rw [regAppendEquiv_apply_fst]
      exact localRead_bank q K a n p x b
    · funext d
      rw [regAppendEquiv_apply_snd]
      exact localRead_data q K a n p x d

abbrev sourceAux {n : ℕ} (p : Packet n) :=
  FinitePauliSourceWord.auxWidth (FinitePauliSourceWord.labelWidth p)

/-- The ordinary actual source, in bank/data coordinates. No normalization
or Hamiltonian appears in this definition. -/
noncomputable def body {n : ℕ} (p : Packet n) (kH : ℕ) :
    Matrix (Reg (sourceAux p) × Reg n) (Reg (sourceAux p) × Reg n) ℂ :=
  relabelGate (regAppendEquiv (sourceAux p) n)
    (reflectionProgramMatrix ((FinitePauliSourceWord.ordinary p kH).map interpret))

theorem body_unitary {n : ℕ} (p : Packet n) (kH : ℕ) :
    body p kH ∈ Matrix.unitaryGroup (Reg (sourceAux p) × Reg n) ℂ :=
  relabelGate_mem_unitary
    (reflectionProgramMatrix_unitary _ (FinitePauliSourceWord.ordinary_legal p kH)) _

/-- The actual known source word at a real fixed physical port. -/
def instructions {n : ℕ} (p : Packet n) (kH q K : ℕ) (port : Fin K) :
    List (Instruction (physicalWidth q K (sourceAux p) n)) :=
  renameWord (placement q K (sourceAux p) n port) (FinitePauliSourceWord.controlled p kH)

theorem instructions_legal {n : ℕ} (p : Packet n) (kH q K : ℕ) (port : Fin K) :
    reflectionLegal ((instructions p kH q K port).map interpret) :=
  renameWord_legal _ _ (FinitePauliSourceWord.controlled_legal p kH)

theorem instructions_length {n : ℕ} (p : Packet n) (kH q K : ℕ) (port : Fin K) :
    (instructions p kH q K port).length=(FinitePauliSourceWord.controlled p kH).length :=
  renameWord_length _ _

theorem instructions_resources {n : ℕ} (p : Packet n) (kH q K : ℕ) (port : Fin K) :
    QueryCount (reflectionCompile ((instructions p kH q K port).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions p kH q K port).map interpret))=
        (FinitePauliSourceWord.controlled p kH).length := by
  exact ⟨queryCount_reflectionCompile _,by
    rw [gateCount_reflectionCompile,List.length_map,instructions_length]⟩

private theorem instructions_entry {n : ℕ} (p : Packet n) (kH q K : ℕ) (port : Fin K)
    (x y : Physical q K (sourceAux p) n) :
    reflectionProgramMatrix ((instructions p kH q K port).map interpret) x y=
      reflectionProgramMatrix ((FinitePauliSourceWord.controlled p kH).map interpret)
        (localRead q K (sourceAux p) n port x) (localRead q K (sourceAux p) n port y)*
        (if Spectators q K (sourceAux p) n port x y then (1:ℂ) else 0) := by
  have hrun := context_program (placement q K (sourceAux p) n port) y
    (FinitePauliSourceWord.controlled p kH) (FinitePauliSourceWord.controlled_legal p kH)
    (Qatlib.Foundations.PureStateMath.Ket (localRead q K (sourceAux p) n port y))
  rw [wire_context_ket,context_read_self,run_reflectionCompile,run_reflectionCompile] at hrun
  have h := congrFun hrun x
  rw [context_embed_apply] at h
  simpa [instructions,ApplyGate,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using h

private theorem prefix_eq_iff (q K a n : ℕ) (x y : Physical q K a n) :
    readPrefix (offset q) K a n x=readPrefix (offset q) K a n y ↔
      x (TaylorSelectStage.flagWire q K a n)=y (TaylorSelectStage.flagWire q K a n) ∧
      (∀ i : Fin (offset q), i≠TaylorRoutedStage.prefixFlag q →
        readPrefix (offset q) K a n x i=readPrefix (offset q) K a n y i) := by
  constructor
  · intro h
    exact ⟨by simpa only [prefix_flag_read] using congrFun h (TaylorRoutedStage.prefixFlag q),
      fun i _ => congrFun h i⟩
  · rintro ⟨hf,hs⟩
    funext i
    by_cases hi : i=TaylorRoutedStage.prefixFlag q
    · subst i
      simpa only [prefix_flag_read] using hf
    · exact hs i hi

private theorem bankData_eq_iff (q K a n : ℕ) (p : Fin K) (x y : Physical q K a n) :
    readBankData (offset q) K a n x=readBankData (offset q) K a n y ↔
      (readBank (offset q) K a n x p=readBank (offset q) K a n y p ∧
        readData (offset q) K a n x=readData (offset q) K a n y) ∧
      (∀ s : Fin K, s≠p → readBank (offset q) K a n x s=readBank (offset q) K a n y s) := by
  constructor
  · intro h
    have hb := congrArg Prod.fst h
    have hd := congrArg Prod.snd h
    exact ⟨⟨congrFun hb p,hd⟩,fun s _ => congrFun hb s⟩
  · rintro ⟨⟨hp,hd⟩,hs⟩
    apply Prod.ext
    · funext s
      by_cases he : s=p
      · subst s; exact hp
      · exact hs s he
    · exact hd

private theorem local_matrix_entry {n : ℕ} (p : Packet n) (kH q K : ℕ) (port : Fin K)
    (x y : Physical q K (sourceAux p) n) :
    reflectionProgramMatrix ((FinitePauliSourceWord.controlled p kH).map interpret)
        (localRead q K (sourceAux p) n port x) (localRead q K (sourceAux p) n port y)=
      if x (TaylorSelectStage.flagWire q K (sourceAux p) n)=
          y (TaylorSelectStage.flagWire q K (sourceAux p) n) then
        if y (TaylorSelectStage.flagWire q K (sourceAux p) n) then
          body p kH (readBank (offset q) K (sourceAux p) n x port,readData (offset q) K (sourceAux p) n x)
            (readBank (offset q) K (sourceAux p) n y port,readData (offset q) K (sourceAux p) n y)
        else if readBank (offset q) K (sourceAux p) n x port=readBank (offset q) K (sourceAux p) n y port ∧
          readData (offset q) K (sourceAux p) n x=readData (offset q) K (sourceAux p) n y then 1 else 0
      else 0 := by
  let E := FinitePauliControlPrefix.readEquiv (sourceAux p+n)
  have hm := FinitePauliControlledSource.controlled_source_matrix p kH
  change relabelGate E
    (reflectionProgramMatrix ((FinitePauliSourceWord.controlled p kH).map interpret))=
    controlOracle (reflectionProgramMatrix ((FinitePauliSourceWord.ordinary p kH).map interpret)) at hm
  have h := congrArg
    (fun M => M (E (localRead q K (sourceAux p) n port x))
      (E (localRead q K (sourceAux p) n port y)))
    hm
  have h0 :
      reflectionProgramMatrix ((FinitePauliSourceWord.controlled p kH).map interpret)
        (localRead q K (sourceAux p) n port x) (localRead q K (sourceAux p) n port y)=
      controlOracle (reflectionProgramMatrix ((FinitePauliSourceWord.ordinary p kH).map interpret))
        (E (localRead q K (sourceAux p) n port x))
        (E (localRead q K (sourceAux p) n port y)) := by
    simpa only [relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply] using h
  dsimp only [E] at h0
  rw [local_coordinates,local_coordinates] at h0
  have he :
      (regAppendEquiv (sourceAux p) n).symm
        (readBank (offset q) K (sourceAux p) n x port,readData (offset q) K (sourceAux p) n x)=
      (regAppendEquiv (sourceAux p) n).symm
        (readBank (offset q) K (sourceAux p) n y port,readData (offset q) K (sourceAux p) n y) ↔
      readBank (offset q) K (sourceAux p) n x port=readBank (offset q) K (sourceAux p) n y port ∧
        readData (offset q) K (sourceAux p) n x=readData (offset q) K (sourceAux p) n y := by
    rw [(regAppendEquiv (sourceAux p) n).symm.injective.eq_iff]
    simp only [Prod.mk.injEq]
  by_cases hf : x (TaylorSelectStage.flagWire q K (sourceAux p) n)=
      y (TaylorSelectStage.flagWire q K (sourceAux p) n)
  · cases hy : y (TaylorSelectStage.flagWire q K (sourceAux p) n)
    · have hi :
          (if (regAppendEquiv (sourceAux p) n).symm
              (readBank (offset q) K (sourceAux p) n x port,readData (offset q) K (sourceAux p) n x)=
            (regAppendEquiv (sourceAux p) n).symm
              (readBank (offset q) K (sourceAux p) n y port,readData (offset q) K (sourceAux p) n y)
            then (1:ℂ) else 0)=
          (if readBank (offset q) K (sourceAux p) n x port=readBank (offset q) K (sourceAux p) n y port ∧
            readData (offset q) K (sourceAux p) n x=readData (offset q) K (sourceAux p) n y
            then (1:ℂ) else 0) := ite_cond_congr (propext he)
      simp [controlOracle,Qatlib.Concepts.BlockEncoding.LCU.select,hf,hy,Matrix.one_apply] at h0
      erw [hi] at h0
      simpa [hf,hy] using h0
    · simpa [controlOracle,Qatlib.Concepts.BlockEncoding.LCU.select,hf,hy,body,relabelGate,Matrix.reindex_apply,
        Matrix.submatrix_apply] using h0
  · simpa [controlOracle,Qatlib.Concepts.BlockEncoding.LCU.select,hf] using h0

private theorem portOracle_entry (q K a n : ℕ) (port : Fin K)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ) (x y : Physical q K a n) :
    TaylorRoutedStage.portOracle q K a n port V x y=
      if readPrefix (offset q) K a n x=readPrefix (offset q) K a n y then
        if y (TaylorSelectStage.flagWire q K a n) then
          (if ∀ s : Fin K, s≠port → readBank (offset q) K a n x s=readBank (offset q) K a n y s
            then (1:ℂ) else 0)*V (readBank (offset q) K a n x port,readData (offset q) K a n x)
              (readBank (offset q) K a n y port,readData (offset q) K a n y)
        else if readBankData (offset q) K a n x=readBankData (offset q) K a n y then 1 else 0
      else 0 := by
  change (if readPrefix (offset q) K a n x=readPrefix (offset q) K a n y then
    (if readPrefix (offset q) K a n x (TaylorRoutedStage.prefixFlag q) then freshLift port V else 1)
      (readBankData (offset q) K a n x) (readBankData (offset q) K a n y) else 0)=_
  by_cases hp : readPrefix (offset q) K a n x=readPrefix (offset q) K a n y
  · have hf := congrFun hp (TaylorRoutedStage.prefixFlag q)
    simp only [prefix_flag_read] at hf
    cases hy : y (TaylorSelectStage.flagWire q K a n) <;>
      simp [hp,prefix_flag_read,hf,hy,freshLift,readBankData,Matrix.one_apply]
  · simp [hp]

private theorem scalar_port_entry (F P B L : Prop)
    [Decidable F] [Decidable P] [Decidable B] [Decidable L] (b : Bool) (v : ℂ) :
    (if F then (if b then v else if L then 1 else 0) else 0) *
        (if P ∧ B then 1 else 0)=
      (if F ∧ P then
        (if b then (if B then 1 else 0)*v else if L ∧ B then 1 else 0)
       else 0) := by
  by_cases hF : F <;> by_cases hP : P <;> by_cases hB : B <;> by_cases hL : L <;>
    cases b <;> simp [hF,hP,hB,hL]

/-- The actual known instruction word supplies the original full fixed-port
contract on all physical inputs, including dirty and entangled spectators. -/
theorem instructions_matrix {n : ℕ} (p : Packet n) (kH q K : ℕ) (port : Fin K) :
    reflectionProgramMatrix ((instructions p kH q K port).map interpret)=
      TaylorRoutedStage.portOracle q K (sourceAux p) n port (body p kH) := by
  ext x y
  rw [instructions_entry,local_matrix_entry,portOracle_entry]
  have hsp : (if Spectators q K (sourceAux p) n port x y then (1:ℂ) else 0)=
      (if (∀ i : Fin (offset q), i≠TaylorRoutedStage.prefixFlag q →
          readPrefix (offset q) K (sourceAux p) n x i=readPrefix (offset q) K (sourceAux p) n y i) ∧
        (∀ s : Fin K, s≠port →
          readBank (offset q) K (sourceAux p) n x s=readBank (offset q) K (sourceAux p) n y s)
        then (1:ℂ) else 0) := ite_cond_congr rfl
  rw [hsp]
  simp only [prefix_eq_iff,bankData_eq_iff q K (sourceAux p) n port]
  exact scalar_port_entry
    (x (TaylorSelectStage.flagWire q K (sourceAux p) n)=
      y (TaylorSelectStage.flagWire q K (sourceAux p) n))
    (∀ i : Fin (offset q), i≠TaylorRoutedStage.prefixFlag q →
      readPrefix (offset q) K (sourceAux p) n x i=readPrefix (offset q) K (sourceAux p) n y i)
    (∀ s : Fin K, s≠port →
      readBank (offset q) K (sourceAux p) n x s=readBank (offset q) K (sourceAux p) n y s)
    (readBank (offset q) K (sourceAux p) n x port=readBank (offset q) K (sourceAux p) n y port ∧
      readData (offset q) K (sourceAux p) n x=readData (offset q) K (sourceAux p) n y)
    (y (TaylorSelectStage.flagWire q K (sourceAux p) n))
    (body p kH (readBank (offset q) K (sourceAux p) n x port,readData (offset q) K (sourceAux p) n x)
      (readBank (offset q) K (sourceAux p) n y port,readData (offset q) K (sourceAux p) n y))

/-- The backward source is the literal inverse word on the same full layout. -/
theorem instructions_adjoint_matrix {n : ℕ} (p : Packet n) (kH q K : ℕ) (port : Fin K) :
    reflectionProgramMatrix ((wordAdjoint (instructions p kH q K port)).map interpret)=
      (TaylorRoutedStage.portOracle q K (sourceAux p) n port (body p kH))ᴴ := by
  rw [interpret_wordAdjoint,reflectionAdjoint_matrix _ (instructions_legal p kH q K port),
    instructions_matrix]

end QuantumAlgorithmResearch.DenseHistory.FinitePauliPortSource
