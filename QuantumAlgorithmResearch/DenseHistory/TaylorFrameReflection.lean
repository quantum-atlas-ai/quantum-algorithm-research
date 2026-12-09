import QuantumAlgorithmResearch.DenseHistory.TaylorZeroReflection
import QuantumAlgorithmResearch.DenseHistory.TaylorActualLCU
import QuantumAlgorithmResearch.DenseHistory.TaylorInstructionEmbedding
import Mathlib.Data.Finset.Card
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.Execution.WorkspaceCP
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-!
Actual finite reflection about the original Taylor initial frame. Every old
wire is retained, all first m=bankOffset(q)+K*a auxiliary wires are marked,
and the last n old data wires are spectators. The m-1 real ladder work bits
are appended after the old N-wire register, rather than borrowed from the
marked comparison bits. They start and end at zero.

The bank mask is a computable list selected from the original auxiliary
pattern, which is itself the real Taylor initialPoint at zero data width.
The proof identifies this predicate with the actual initialFrame projector.
The coherent result covers arbitrary old-register vectors, including old
dirty work and auxiliary/data entanglement, with clean new scratch only.
No dirty-scratch whole-space reflection equality is asserted.

No body/query lift or full OAA assembly is claimed here.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorFrameReflection

open Matrix
open TaylorFiniteInstructions TaylorInstructionEmbedding TaylorReferenceLCU
open scoped Classical BigOperators

abbrev auxWidth (q K a : ℕ) := TaylorSelectStage.bankOffset q+K*a
abbrev oldWidth (q K a n : ℕ) := TaylorSelectStage.wireCount q K a n
abbrev scratchWidth (q K a : ℕ) := auxWidth q K a-1
abbrev extendedWidth (q K a n : ℕ) := oldWidth q K a n+scratchWidth q K a

theorem auxWidth_large (q K a : ℕ) : 11 ≤ auxWidth q K a := by
  dsimp only [auxWidth, TaylorSelectStage.bankOffset, TaylorSelectStage.compareWidth]
  omega

def auxRead (q K a n : ℕ) (x : Reg (oldWidth q K a n)) : Reg (auxWidth q K a) :=
  (regAppendEquiv (auxWidth q K a) n x).1

def dataRead (q K a n : ℕ) (x : Reg (oldWidth q K a n)) : Reg n :=
  (regAppendEquiv (auxWidth q K a) n x).2

/-- The pattern is read from the actual frame point, not supplied as a law.
At zero data width, that point has exactly m old physical wires. -/
def auxPattern (q K a : ℕ) (seed : Reg a) : Reg (auxWidth q K a) :=
  TaylorActualLCU.initialPoint q K a 0 seed (ZeroStr 0)

theorem auxPattern_before_bank (q K a : ℕ) (seed : Reg a)
    (i : Fin (auxWidth q K a)) (hi : i.val < TaylorSelectStage.bankOffset q) :
    auxPattern q K a seed i = false := by
  change i.val < TaylorPreparationPlacement.bankOffset q at hi
  simp only [auxPattern, TaylorActualLCU.initialPoint,
    TaylorPreparationPlacement.cleanBackground, if_pos hi]

private theorem initialPoint_bank (q K a n : ℕ) (seed : Reg a) (i : Reg n)
    (s : Fin K) (b : Fin a) :
    TaylorActualLCU.initialPoint q K a n seed i
      (TaylorPhysicalBankSwap.bankWire (TaylorSelectStage.bankOffset q) K a n s b) = seed b := by
  have hg := (TaylorPhysicalBankSwap.bankWire_bounds
    (TaylorSelectStage.bankOffset q) K a n s b).1
  change TaylorPreparationPlacement.bankOffset q ≤ _ at hg
  change TaylorPreparationPlacement.cleanBackground q K a n (background q K a n seed i)
      (TaylorPhysicalBankSwap.bankWire (TaylorSelectStage.bankOffset q) K a n s b) = _
  rw [TaylorPreparationPlacement.cleanBackground, if_neg (Nat.not_lt_of_ge hg)]
  exact congrArg (fun z : TaylorStageAction.StageSpace q K a n => z.2.2.1 s b)
    ((TaylorStageAction.stageReadEquiv q K a n).apply_symm_apply
      (ZeroStr (TaylorSelectStage.compareWidth q),
        (ZeroStr (q-2), (fun _ : Fin K => seed,i))))

private theorem initialPoint_data (q K a n : ℕ) (seed : Reg a) (i : Reg n) :
    dataRead q K a n (TaylorActualLCU.initialPoint q K a n seed i) = i := by
  funext b
  change TaylorPreparationPlacement.cleanBackground q K a n (background q K a n seed i)
      (TaylorPhysicalBankSwap.dataWire (TaylorSelectStage.bankOffset q) K a n b) = i b
  have hg : TaylorPreparationPlacement.bankOffset q ≤
      (TaylorPhysicalBankSwap.dataWire (TaylorSelectStage.bankOffset q) K a n b).val := by
    change TaylorSelectStage.bankOffset q ≤ TaylorSelectStage.bankOffset q+K*a+b.val
    omega
  rw [TaylorPreparationPlacement.cleanBackground, if_neg (Nat.not_lt_of_ge hg)]
  exact congrArg (fun z : TaylorStageAction.StageSpace q K a n => z.2.2.2 b)
    ((TaylorStageAction.stageReadEquiv q K a n).apply_symm_apply
      (ZeroStr (TaylorSelectStage.compareWidth q),
        (ZeroStr (q-2), (fun _ : Fin K => seed,i))))

/-- Actual frame points have the same auxiliary bits independently of their data. -/
theorem initialPoint_aux (q K a n : ℕ) (seed : Reg a) (i : Reg n) :
    auxRead q K a n (TaylorActualLCU.initialPoint q K a n seed i) = auxPattern q K a seed := by
  funext w
  change TaylorActualLCU.initialPoint q K a n seed i (Fin.castAdd n w) =
    TaylorActualLCU.initialPoint q K a 0 seed (ZeroStr 0) w
  by_cases hw : w.val < TaylorSelectStage.bankOffset q
  · have hw' : w.val < TaylorPreparationPlacement.bankOffset q := hw
    simp only [TaylorActualLCU.initialPoint, TaylorPreparationPlacement.cleanBackground,
      Fin.val_castAdd, if_pos hw']
  · let k : Fin (K*a) := ⟨w.val-TaylorSelectStage.bankOffset q, by
        have h := w.isLt
        change w.val < TaylorSelectStage.bankOffset q+K*a at h
        omega⟩
    let s := (finProdFinEquiv.symm k).1
    let b := (finProdFinEquiv.symm k).2
    have hk : b.val+a*s.val = k.val := by
      exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply k)
    have hn : Fin.castAdd n w =
        TaylorPhysicalBankSwap.bankWire (TaylorSelectStage.bankOffset q) K a n s b := by
      apply Fin.ext
      change w.val = TaylorSelectStage.bankOffset q+s.val*a+b.val
      dsimp only [k] at hk
      rw [Nat.mul_comm a s.val] at hk
      omega
    have h0 : w =
        TaylorPhysicalBankSwap.bankWire (TaylorSelectStage.bankOffset q) K a 0 s b := by
      apply Fin.ext
      change w.val = TaylorSelectStage.bankOffset q+s.val*a+b.val
      dsimp only [k] at hk
      rw [Nat.mul_comm a s.val] at hk
      omega
    rw [hn,h0,initialPoint_bank,initialPoint_bank]

theorem initialPoint_coordinates (q K a n : ℕ) (seed : Reg a) (i : Reg n) :
    regAppendEquiv (auxWidth q K a) n (TaylorActualLCU.initialPoint q K a n seed i) =
      (auxPattern q K a seed,i) :=
  Prod.ext (initialPoint_aux q K a n seed i) (initialPoint_data q K a n seed i)

/-! Local mask data and its actual gate action. -/

def selected {m : ℕ} (β : Reg m) : List (Fin m) :=
  (List.finRange m).filter β

theorem selected_mem {m : ℕ} (β : Reg m) (i : Fin m) : i ∈ selected β ↔ β i = true := by
  simp [selected]

theorem selected_nodup {m : ℕ} (β : Reg m) : (selected β).Nodup :=
  (List.nodup_finRange m).filter _

def localMaskWires {m : ℕ} (β : Reg m) : List (Fin (m+(m-1))) :=
  (selected β).map (Fin.castAdd (m-1))

def localMask {m : ℕ} (β : Reg m) : List (Instruction (m+(m-1))) :=
  flipInstructions (localMaskWires β)

def xorPattern {m : ℕ} (β x : Reg m) : Reg m := fun i => x i ^^ β i

theorem xorPattern_twice {m : ℕ} (β x : Reg m) : xorPattern β (xorPattern β x) = x := by
  funext i
  simp only [xorPattern, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

private theorem xorPattern_zero_iff {m : ℕ} (β x : Reg m) :
    xorPattern β x = ZeroStr m ↔ x=β := by
  constructor
  · intro h
    funext i
    have he := congrFun h i
    cases hx : x i <;> cases hb : β i <;> simp [xorPattern,ZeroStr,hx,hb] at he ⊢
  · rintro rfl
    funext i
    simp [xorPattern,ZeroStr]

private theorem localMask_mem_data {m : ℕ} (β : Reg m) (i : Fin m) :
    Fin.castAdd (m-1) i ∈ localMaskWires β ↔ β i = true := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := List.mem_map.mp h
    have hji : j=i := Fin.ext (congrArg (fun z : Fin (m+(m-1)) => z.val) he)
    subst j
    exact (selected_mem β i).mp hj
  · intro h
    exact List.mem_map.mpr ⟨i,(selected_mem β i).mpr h,rfl⟩

private theorem localMask_not_mem_work {m : ℕ} (β : Reg m) (i : Fin (m-1)) :
    Fin.natAdd m i ∉ localMaskWires β := by
  intro h
  obtain ⟨j,_,he⟩ := List.mem_map.mp h
  have hv := congrArg Fin.val he
  have hj := j.isLt
  change j.val = m+i.val at hv
  omega

theorem localMask_legal {m : ℕ} (β : Reg m) :
    reflectionLegal ((localMask β).map interpret) := by
  rw [localMask,interpret_flipInstructions]
  exact knownFlipSteps_legal _

/-- The mask changes only marked original auxiliary bits and preserves clean ladder work. -/
theorem localMask_basis {m : ℕ} (β x : Reg m) :
    Run 1 (reflectionCompile ((localMask β).map interpret)) (reflectionEmbed m (Qatlib.Foundations.PureStateMath.Ket x)) =
      reflectionEmbed m (Qatlib.Foundations.PureStateMath.Ket (xorPattern β x)) := by
  rw [localMask,interpret_flipInstructions,reflectionEmbed_ket]
  have hn : (localMaskWires β).Nodup :=
    List.Nodup.map (Fin.castAdd_injective m (m-1)) (selected_nodup β)
  rw [knownFlipSteps_action _ hn,reflectionEmbed_ket]
  congr 1
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp only [reflectionJoin_data,localMask_mem_data]
    cases hx : x i <;> cases hb : β i <;> simp [xorPattern,hx,hb]
  · simp only [localMask_not_mem_work,if_false,reflectionJoin_work]

private theorem reflection_ket {I : Type*} [Fintype I] [DecidableEq I] (z x : I) :
    ApplyGate (ReflectionAbout (outerProduct (Qatlib.Foundations.PureStateMath.Ket z))) (Qatlib.Foundations.PureStateMath.Ket x) =
      (if x=z then (1:ℂ) else -1) • Qatlib.Foundations.PureStateMath.Ket x := by
  rw [applyGate_reflectionAbout]
  change (2:ℂ) • ((outerProduct (Qatlib.Foundations.PureStateMath.Ket z))*ᵥQatlib.Foundations.PureStateMath.Ket x)-Qatlib.Foundations.PureStateMath.Ket x = _
  rw [outerProduct_mulVec,inner_ket_ket]
  by_cases h : x=z
  · subst x
    simp
    module
  · rw [if_neg (Ne.symm h),zero_smul,smul_zero,zero_sub,if_neg h]
    simp

private theorem zero_basis (m : ℕ) (x : Reg m) :
    Run 1 (reflectionCompile ((TaylorZeroReflection.instructions m).map interpret))
      (reflectionEmbed m (Qatlib.Foundations.PureStateMath.Ket x)) =
      (if x=ZeroStr m then (1:ℂ) else -1) • reflectionEmbed m (Qatlib.Foundations.PureStateMath.Ket x) := by
  have h := TaylorZeroReflection.clean_action m (Qatlib.Foundations.PureStateMath.Ket x)
  rw [reflection_ket,reflectionEmbed_smul] at h
  exact h

def localInstructions {m : ℕ} (β : Reg m) : List (Instruction (m+(m-1))) :=
  let mask := localMask β
  mask ++ TaylorZeroReflection.instructions m ++ mask

theorem localInstructions_legal {m : ℕ} (β : Reg m) :
    reflectionLegal ((localInstructions β).map interpret) := by
  simp only [localInstructions,List.map_append,reflectionLegal_append]
  exact ⟨⟨localMask_legal β,TaylorZeroReflection.instructions_legal m⟩,localMask_legal β⟩

theorem localInstructions_basis {m : ℕ} (β x : Reg m) :
    Run 1 (reflectionCompile ((localInstructions β).map interpret)) (reflectionEmbed m (Qatlib.Foundations.PureStateMath.Ket x)) =
      (if x=β then (1:ℂ) else -1) • reflectionEmbed m (Qatlib.Foundations.PureStateMath.Ket x) := by
  rw [localInstructions,List.map_append,List.map_append,
    reflectionCompile_append,reflectionCompile_append,run_append,run_append,
    localMask_basis,zero_basis,run_reflectionCompile_smul,localMask_basis,xorPattern_twice]
  simp only [xorPattern_zero_iff]

theorem selected_bank_bound (q K a : ℕ) (seed : Reg a) :
    (selected (auxPattern q K a seed)).length ≤ K*a := by
  let s := (selected (auxPattern q K a seed)).toFinset
  have hb (i : Fin (auxWidth q K a)) (hi : i ∈ s) :
      TaylorSelectStage.bankOffset q ≤ i.val := by
    have ht := (selected_mem (auxPattern q K a seed) i).mp (List.mem_toFinset.mp hi)
    by_contra hc
    have hf := auxPattern_before_bank q K a seed i (by omega)
    rw [hf] at ht
    cases ht
  have hc : s.card ≤ (Finset.range (K*a)).card := by
    apply Finset.card_le_card_of_injOn (fun i : Fin (auxWidth q K a) =>
      i.val-TaylorSelectStage.bankOffset q)
    · intro i hi
      have h := i.isLt
      have hlo := hb i hi
      change i.val < TaylorSelectStage.bankOffset q+K*a at h
      apply Finset.mem_coe.mpr
      apply Finset.mem_range.mpr
      dsimp only
      omega
    · intro i hi j hj hij
      have hli := hb i hi
      have hlj := hb j hj
      change i.val-TaylorSelectStage.bankOffset q = j.val-TaylorSelectStage.bankOffset q at hij
      apply Fin.ext
      omega
  simpa only [s,List.toFinset_card_of_nodup (selected_nodup _),Finset.card_range] using hc

/-! Real physical placement: original data is outside the gadget injection. -/

def gadgetEmbedding (q K a n : ℕ) :
    Fin (auxWidth q K a+scratchWidth q K a) ↪ Fin (extendedWidth q K a n) where
  toFun i := if hi : i.val < auxWidth q K a then ⟨i.val,by
      dsimp only [extendedWidth,oldWidth,TaylorSelectStage.wireCount,
        TaylorPhysicalBankSwap.wireCount,auxWidth,scratchWidth] at *
      omega⟩
    else ⟨oldWidth q K a n+(i.val-auxWidth q K a),by
      have h := i.isLt
      dsimp only [extendedWidth] at *
      omega⟩
  inj' := by
    intro i j hij
    have hv := congrArg Fin.val hij
    by_cases hi : i.val < auxWidth q K a <;> by_cases hj : j.val < auxWidth q K a
    · simp only [dif_pos hi,dif_pos hj] at hv
      exact Fin.ext hv
    · simp only [dif_pos hi,dif_neg hj] at hv
      have hN : auxWidth q K a ≤ oldWidth q K a n := by
        change auxWidth q K a ≤ auxWidth q K a+n
        omega
      omega
    · simp only [dif_neg hi,dif_pos hj] at hv
      have hN : auxWidth q K a ≤ oldWidth q K a n := by
        change auxWidth q K a ≤ auxWidth q K a+n
        omega
      omega
    · simp only [dif_neg hi,dif_neg hj] at hv
      apply Fin.ext
      omega

theorem gadgetEmbedding_aux (q K a n : ℕ) (i : Fin (auxWidth q K a)) :
    gadgetEmbedding q K a n (Fin.castAdd (scratchWidth q K a) i) =
      Fin.castAdd (scratchWidth q K a) (Fin.castAdd n i) := by
  apply Fin.ext
  simp only [gadgetEmbedding,Function.Embedding.coeFn_mk,Fin.val_castAdd,dif_pos i.isLt]

theorem gadgetEmbedding_work (q K a n : ℕ) (i : Fin (scratchWidth q K a)) :
    gadgetEmbedding q K a n (Fin.natAdd (auxWidth q K a) i) =
      Fin.natAdd (oldWidth q K a n) i := by
  apply Fin.ext
  simp only [gadgetEmbedding,Function.Embedding.coeFn_mk,Fin.val_natAdd,
    dif_neg (show ¬auxWidth q K a+i.val < auxWidth q K a by omega)]
  omega

def extendedLabel (q K a n : ℕ) (x : Reg (oldWidth q K a n)) :
    Reg (extendedWidth q K a n) :=
  (regAppendEquiv (oldWidth q K a n) (scratchWidth q K a)).symm
    (x,ZeroStr (scratchWidth q K a))

private theorem extendedLabel_old (q K a n : ℕ) (x : Reg (oldWidth q K a n))
    (i : Fin (oldWidth q K a n)) :
    extendedLabel q K a n x (Fin.castAdd (scratchWidth q K a) i) = x i :=
  congrArg (fun z : Reg (oldWidth q K a n) × Reg (scratchWidth q K a) => z.1 i)
    ((regAppendEquiv (oldWidth q K a n) (scratchWidth q K a)).apply_symm_apply
      (x,ZeroStr (scratchWidth q K a)))

private theorem extendedLabel_work (q K a n : ℕ) (x : Reg (oldWidth q K a n))
    (i : Fin (scratchWidth q K a)) :
    extendedLabel q K a n x (Fin.natAdd (oldWidth q K a n) i) = false :=
  congrArg (fun z : Reg (oldWidth q K a n) × Reg (scratchWidth q K a) => z.2 i)
    ((regAppendEquiv (oldWidth q K a n) (scratchWidth q K a)).apply_symm_apply
      (x,ZeroStr (scratchWidth q K a)))

private theorem context_initial (q K a n : ℕ) (x : Reg (oldWidth q K a n)) :
    wireContextExtend (gadgetEmbedding q K a n) (extendedLabel q K a n x)
      ((reflectionSplit (auxWidth q K a)).symm
        (auxRead q K a n x,ZeroStr (scratchWidth q K a))) = extendedLabel q K a n x := by
  have hr (i : Fin (auxWidth q K a+scratchWidth q K a)) :
      extendedLabel q K a n x (gadgetEmbedding q K a n i) =
        (reflectionSplit (auxWidth q K a)).symm
          (auxRead q K a n x,ZeroStr (scratchWidth q K a)) i := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [gadgetEmbedding_aux]
      exact (extendedLabel_old q K a n x (Fin.castAdd n i)).trans (by
        rw [reflectionJoin_data]
        rfl)
    · rw [gadgetEmbedding_work,extendedLabel_work,reflectionJoin_work]
      rfl
  funext w
  by_cases hw : ∃ i, gadgetEmbedding q K a n i=w
  · obtain ⟨i,rfl⟩ := hw
    rw [(wire_context_extend _ _ (gadgetEmbedding q K a n) (extendedLabel q K a n x)).1]
    exact (hr i).symm
  · exact (wire_context_extend _ _ (gadgetEmbedding q K a n)
      (extendedLabel q K a n x)).2.1 _ w hw

/-- Capture the finite bank mask and mapped real zero gadget; no old coordinate moves. -/
def instructions (q K a n : ℕ) (seed : Reg a) : List (Instruction (extendedWidth q K a n)) :=
  renameWord (gadgetEmbedding q K a n) (localInstructions (auxPattern q K a seed))

/-- The emitted word is exactly mask / mapped actual zero gadget / same mask. -/
theorem instructions_components (q K a n : ℕ) (seed : Reg a) :
    instructions q K a n seed =
      renameWord (gadgetEmbedding q K a n) (localMask (auxPattern q K a seed)) ++
      renameWord (gadgetEmbedding q K a n) (TaylorZeroReflection.instructions (auxWidth q K a)) ++
      renameWord (gadgetEmbedding q K a n) (localMask (auxPattern q K a seed)) := by
  simp only [instructions,localInstructions,renameWord_append]

theorem instructions_legal (q K a n : ℕ) (seed : Reg a) :
    reflectionLegal ((instructions q K a n seed).map interpret) :=
  renameWord_legal _ _ (localInstructions_legal _)

theorem instructions_length (q K a n : ℕ) (seed : Reg a) :
    (instructions q K a n seed).length ≤
      2*(K*a)+TaylorZeroReflection.cost (auxWidth q K a) := by
  have hm := selected_bank_bound q K a seed
  simp only [instructions,renameWord_length,localInstructions,List.length_append,
    localMask,flipInstructions,localMaskWires,List.length_map,
    TaylorZeroReflection.instructions_length]
  omega

private theorem context_smul {r N : ℕ} (e : Fin r ↪ Fin N) (s : Reg N)
    (z : ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg r)) :
    wireContextEmbed e s (z • ψ) = z • wireContextEmbed e s ψ := by
  simp [wireContextEmbed,Finset.smul_sum,smul_smul]

theorem instructions_basis (q K a n : ℕ) (seed : Reg a) (x : Reg (oldWidth q K a n)) :
    Run 1 (reflectionCompile ((instructions q K a n seed).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket (extendedLabel q K a n x)) =
      (if auxRead q K a n x=auxPattern q K a seed then (1:ℂ) else -1) •
        Qatlib.Foundations.PureStateMath.Ket (extendedLabel q K a n x) := by
  let z := (reflectionSplit (auxWidth q K a)).symm
    (auxRead q K a n x,ZeroStr (scratchWidth q K a))
  have hlocal := localInstructions_basis (auxPattern q K a seed) (auxRead q K a n x)
  rw [reflectionEmbed_ket] at hlocal
  change Run 1 (reflectionCompile ((localInstructions (auxPattern q K a seed)).map interpret))
    (Qatlib.Foundations.PureStateMath.Ket z) = (if auxRead q K a n x=auxPattern q K a seed then (1:ℂ) else -1) • Qatlib.Foundations.PureStateMath.Ket z at hlocal
  have h := context_program (gadgetEmbedding q K a n) (extendedLabel q K a n x)
    (localInstructions (auxPattern q K a seed)) (localInstructions_legal _) (Qatlib.Foundations.PureStateMath.Ket z)
  rw [wire_context_ket,context_initial] at h
  rw [hlocal] at h
  have hz : wireContextExtend (gadgetEmbedding q K a n) (extendedLabel q K a n x) z =
      extendedLabel q K a n x := context_initial q K a n x
  simpa only [instructions,context_smul,wire_context_ket,hz] using h

/-! Identify the predicate with the original actual initialFrame projector. -/

private theorem matrix_ket_column {R C : Type*} [Fintype C] [DecidableEq C]
    (M : Matrix R C ℂ) (i : R) (j : C) : (M *ᵥ Qatlib.Foundations.PureStateMath.Ket j) i = M i j := by
  simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

private theorem initialFrame_ket (weights : List ℕ) (K a n : ℕ) (seed : Reg a) (i : Reg n) :
    initialFrame weights K a n seed *ᵥ Qatlib.Foundations.PureStateMath.Ket i =
      Qatlib.Foundations.PureStateMath.Ket (TaylorActualLCU.initialPoint (TaylorPrefixMasses.width weights) K a n seed i) := by
  funext x
  exact matrix_ket_column (initialFrame weights K a n seed) x i

theorem initialFrame_projector_basis (weights : List ℕ) (K a n : ℕ) (seed : Reg a)
    (x : Reg (oldWidth (TaylorPrefixMasses.width weights) K a n)) :
    ApplyGate (rangeProjector (initialFrame weights K a n seed)) (Qatlib.Foundations.PureStateMath.Ket x) =
      if auxRead (TaylorPrefixMasses.width weights) K a n x =
        auxPattern (TaylorPrefixMasses.width weights) K a seed then Qatlib.Foundations.PureStateMath.Ket x else 0 := by
  let q := TaylorPrefixMasses.width weights
  let F := initialFrame weights K a n seed
  have hF : Fᴴ*F=1 := TaylorActualLCU.initialFrame_isometry weights K a n seed
  by_cases ha : auxRead q K a n x=auxPattern q K a seed
  · rw [if_pos ha]
    let d := dataRead q K a n x
    have hx : x=TaylorActualLCU.initialPoint q K a n seed d := by
      apply (regAppendEquiv (auxWidth q K a) n).injective
      rw [initialPoint_coordinates]
      exact Prod.ext ha rfl
    have hv : F*ᵥQatlib.Foundations.PureStateMath.Ket d=Qatlib.Foundations.PureStateMath.Ket x := (initialFrame_ket weights K a n seed d).trans (congrArg Qatlib.Foundations.PureStateMath.Ket hx.symm)
    change (F*Fᴴ)*ᵥQatlib.Foundations.PureStateMath.Ket x=Qatlib.Foundations.PureStateMath.Ket x
    calc
      _ = (F*Fᴴ)*ᵥ(F*ᵥQatlib.Foundations.PureStateMath.Ket d) := by rw [hv]
      _ = F*ᵥQatlib.Foundations.PureStateMath.Ket d := by rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,hF,Matrix.mul_one]
      _ = Qatlib.Foundations.PureStateMath.Ket x := hv
  · rw [if_neg ha]
    have hz : Fᴴ*ᵥQatlib.Foundations.PureStateMath.Ket x=0 := by
      funext i
      have hk := matrix_ket_column Fᴴ i x
      rw [hk]
      have hn : x ≠ TaylorActualLCU.initialPoint q K a n seed i := by
        intro he
        apply ha
        rw [he]
        exact initialPoint_aux q K a n seed i
      change star (Qatlib.Foundations.PureStateMath.Ket (TaylorActualLCU.initialPoint q K a n seed i) x) = 0
      simp only [Qatlib.Foundations.PureStateMath.Ket,if_neg hn,star_zero]
    change (F*Fᴴ)*ᵥQatlib.Foundations.PureStateMath.Ket x=0
    rw [← Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero]

theorem initialFrame_reflection_basis (weights : List ℕ) (K a n : ℕ) (seed : Reg a)
    (x : Reg (oldWidth (TaylorPrefixMasses.width weights) K a n)) :
    ApplyGate (ReflectionAbout (rangeProjector (initialFrame weights K a n seed))) (Qatlib.Foundations.PureStateMath.Ket x) =
      (if auxRead (TaylorPrefixMasses.width weights) K a n x =
        auxPattern (TaylorPrefixMasses.width weights) K a seed then (1:ℂ) else -1) • Qatlib.Foundations.PureStateMath.Ket x := by
  rw [applyGate_reflectionAbout,initialFrame_projector_basis]
  by_cases h : auxRead (TaylorPrefixMasses.width weights) K a n x =
      auxPattern (TaylorPrefixMasses.width weights) K a seed
  · simp only [h,if_true,one_smul]
    module
  · simp only [h,if_false,smul_zero,zero_sub,neg_one_smul]

/-- Mathematical clean append embedding, with every original amplitude retained. -/
noncomputable def cleanEmbed (q K a n : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (oldWidth q K a n))) :
    Qatlib.Foundations.PureStateMath.QState (Reg (extendedWidth q K a n)) :=
  ∑ x, ψ x • Qatlib.Foundations.PureStateMath.Ket (extendedLabel q K a n x)

theorem cleanEmbed_ket (q K a n : ℕ) (x : Reg (oldWidth q K a n)) :
    cleanEmbed q K a n (Qatlib.Foundations.PureStateMath.Ket x)=Qatlib.Foundations.PureStateMath.Ket (extendedLabel q K a n x) := by
  simp [cleanEmbed,Qatlib.Foundations.PureStateMath.Ket]

theorem cleanEmbed_smul (q K a n : ℕ) (z : ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (oldWidth q K a n))) :
    cleanEmbed q K a n (z • ψ)=z • cleanEmbed q K a n ψ := by
  simp [cleanEmbed,Finset.smul_sum,smul_smul]

theorem cleanEmbed_sum {J : Type*} [Fintype J] (q K a n : ℕ)
    (ψ : J → Qatlib.Foundations.PureStateMath.QState (Reg (oldWidth q K a n))) :
    cleanEmbed q K a n (∑ j,ψ j)=∑ j,cleanEmbed q K a n (ψ j) := by
  simp only [cleanEmbed,Finset.sum_apply,Finset.sum_smul]
  exact Finset.sum_comm

theorem cleanEmbed_tensor (q K a n : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (oldWidth q K a n))) :
    cleanEmbed q K a n ψ =
      relabelState (regAppendEquiv (oldWidth q K a n) (scratchWidth q K a)).symm
        (TensorState ψ (Qatlib.Foundations.PureStateMath.Ket (ZeroStr (scratchWidth q K a)))) := by
  funext z
  have he (x : Reg (oldWidth q K a n)) :
      z=extendedLabel q K a n x ↔
        (regAppendEquiv (oldWidth q K a n) (scratchWidth q K a) z).1=x ∧
        (regAppendEquiv (oldWidth q K a n) (scratchWidth q K a) z).2=ZeroStr (scratchWidth q K a) := by
    rw [extendedLabel,Equiv.eq_symm_apply]
    exact Prod.ext_iff
  simp only [cleanEmbed,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Qatlib.Foundations.PureStateMath.Ket,he,
    relabelState,Function.comp_apply,Equiv.symm_symm,TensorState]
  by_cases hw : (regAppendEquiv (oldWidth q K a n) (scratchWidth q K a) z).2 =
      ZeroStr (scratchWidth q K a)
  · simp [hw]
  · simp [hw]

/-- Complete coherent clean-scratch intertwining for the actual emitted word
and the projector of the real original Taylor initialFrame. Old work/data may
be dirty or entangled; only the newly appended m-1 ladder bits are clean. -/
theorem clean_action (weights : List ℕ) (K a n : ℕ) (seed : Reg a)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (oldWidth (TaylorPrefixMasses.width weights) K a n))) :
    Run 1 (reflectionCompile
      ((instructions (TaylorPrefixMasses.width weights) K a n seed).map interpret))
      (cleanEmbed (TaylorPrefixMasses.width weights) K a n ψ) =
      cleanEmbed (TaylorPrefixMasses.width weights) K a n
        (ApplyGate (ReflectionAbout (rangeProjector (initialFrame weights K a n seed))) ψ) := by
  let q := TaylorPrefixMasses.width weights
  have hb (x : Reg (oldWidth q K a n)) :
      Run 1 (reflectionCompile ((instructions q K a n seed).map interpret))
        (cleanEmbed q K a n (Qatlib.Foundations.PureStateMath.Ket x)) =
        cleanEmbed q K a n
          (ApplyGate (ReflectionAbout (rangeProjector (initialFrame weights K a n seed))) (Qatlib.Foundations.PureStateMath.Ket x)) := by
    rw [cleanEmbed_ket,instructions_basis,initialFrame_reflection_basis,
      cleanEmbed_smul,cleanEmbed_ket]
  conv_lhs => arg 3; rw [state_ket_expansion ψ]
  rw [cleanEmbed_sum,run_reflectionCompile_sum]
  simp only [cleanEmbed_smul,run_reflectionCompile_smul]
  conv_rhs => arg 5; rw [state_ket_expansion ψ]
  simp only [ApplyGate,Matrix.mulVec_sum,Matrix.mulVec_smul,cleanEmbed_sum,cleanEmbed_smul]
  apply Finset.sum_congr rfl
  intro x _
  exact congrArg (fun v => ψ x • v) (hb x)

theorem resources (q K a n : ℕ) (seed : Reg a) :
    reflectionLegal ((instructions q K a n seed).map interpret) ∧
      QueryCount (reflectionCompile ((instructions q K a n seed).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions q K a n seed).map interpret)) ≤
        2*(K*a)+TaylorZeroReflection.cost (auxWidth q K a) := by
  refine ⟨instructions_legal q K a n seed,queryCount_reflectionCompile _,?_⟩
  rw [gateCount_reflectionCompile,List.length_map]
  exact instructions_length q K a n seed

/-- A genuine first appended scratch bit exists in every Taylor layout. -/
def firstScratch (q K a n : ℕ) : Fin (extendedWidth q K a n) :=
  ⟨oldWidth q K a n,by
    have hm := auxWidth_large q K a
    dsimp only [extendedWidth,scratchWidth]
    omega⟩

theorem firstScratch_clean (q K a n : ℕ) (x : Reg (oldWidth q K a n)) :
    extendedLabel q K a n x (firstScratch q K a n)=false := by
  have hm := auxWidth_large q K a
  let i : Fin (scratchWidth q K a) := ⟨0,by dsimp only [scratchWidth]; omega⟩
  exact extendedLabel_work q K a n x i

/-- Six real tags use the restored, physically existing scratch bit to apply
a global minus. This is not an uncharged scalar matrix gate. -/
def globalMinusWord (q K a n : ℕ) : List (Instruction (extendedWidth q K a n)) :=
  TaylorZeroReflection.correctionWord (firstScratch q K a n)

theorem globalMinusWord_length (q K a n : ℕ) : (globalMinusWord q K a n).length=6 :=
  TaylorZeroReflection.correctionWord_length _

theorem globalMinusWord_legal (q K a n : ℕ) :
    reflectionLegal ((globalMinusWord q K a n).map interpret) :=
  TaylorZeroReflection.correctionWord_legal _

private theorem x_basis {N : ℕ} (w : Fin N) (x : Reg N) :
    Run 1 (reflectionCompile (([.x w] : List (Instruction N)).map interpret)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x w (!(x w))) := by
  change ApplyGate (wireGate N w PauliX) (Qatlib.Foundations.PureStateMath.Ket x)=_
  rw [applyGate_wireGate_ket]
  cases hx : x w <;> simp [PauliX,permMatrix]

private theorem correction_clean_basis {N : ℕ} (w : Fin N) (x : Reg N) (hx : x w=false) :
    Run 1 (reflectionCompile ((TaylorZeroReflection.correctionWord w).map interpret)) (Qatlib.Foundations.PureStateMath.Ket x) =
      (-1:ℂ) • Qatlib.Foundations.PureStateMath.Ket x := by
  rw [TaylorZeroReflection.correctionWord,List.map_append,List.map_append,
    reflectionCompile_append,reflectionCompile_append,run_append,run_append,
    x_basis,TaylorFlagPhases.padding_basis]
  simp only [Function.update_self,hx,Bool.not_false,if_true]
  rw [run_reflectionCompile_smul,x_basis]
  congr 1
  congr 1
  funext i
  by_cases hi : i=w
  · subst i
    simp [Function.update_self,hx]
  · simp [Function.update_of_ne hi]

theorem globalMinus_basis (q K a n : ℕ) (x : Reg (oldWidth q K a n)) :
    Run 1 (reflectionCompile ((globalMinusWord q K a n).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket (extendedLabel q K a n x)) = (-1:ℂ) • Qatlib.Foundations.PureStateMath.Ket (extendedLabel q K a n x) :=
  correction_clean_basis _ _ (firstScratch_clean q K a n x)

/-- Exact minus for every old vector, with arbitrary old dirty work/data.
The appended scratch bit is returned to zero together with all other scratch. -/
theorem globalMinus_clean_action (q K a n : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (oldWidth q K a n))) :
    Run 1 (reflectionCompile ((globalMinusWord q K a n).map interpret)) (cleanEmbed q K a n ψ) =
      -cleanEmbed q K a n ψ := by
  simp only [cleanEmbed,run_reflectionCompile_sum,run_reflectionCompile_smul,
    globalMinus_basis,neg_one_smul,smul_neg,Finset.sum_neg_distrib]

end QuantumAlgorithmResearch.DenseHistory.TaylorFrameReflection
