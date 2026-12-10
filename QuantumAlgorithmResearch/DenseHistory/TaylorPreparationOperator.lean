import QuantumAlgorithmResearch.DenseHistory.TaylorPreparationPlacement
import QuantumAlgorithmResearch.DenseHistory.TaylorStageAction
import Qatlib.Concepts.ReferenceError.RefTraceError.TensorOperatorNorm
import Qatlib.Foundations.PureStateMath.BornBridge.RelabelOperatorNorm
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Concepts.BlockEncoding.LinearCombination
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.ReferenceError.RefTraceError
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Whole-register operator error for the actual scattered PREPARE placement.
The coordinate equivalence retains the whole comparison/flag region, all old
PREPARE work, every bank slot and data bit. It is a proof coordinate change,
not an extra physical routing instruction or a supplied matrix equality.

The final error consumes TaylorMassTreeWord.produce_error, which already
controls the entire local register including dirty work, then uses exact
tensor/relabel norm transport. No basis-column-to-operator inference is used.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorPreparationOperator

open Matrix Qatlib
open TaylorFiniteInstructions TaylorInstructionEmbedding TaylorTreeAddresses
open TaylorPreparationPlacement TaylorPrefixMasses
open scoped Classical BigOperators Matrix.Norms.L2Operator

abbrev Physical (q K a n : ℕ) := Reg (wireCount q K a n)
abbrev Bank (K a n : ℕ) := (Fin K → Reg a) × Reg n
abbrev Spectator (q K a n : ℕ) := (Reg (20*q+10) × Reg 1) × Bank K a n
abbrev PreparationSpace (q K a n : ℕ) :=
  Reg (physicalWidth q) × Spectator q K a n

/-- Exact comparison-node and output-flag split, with no Nat association cast. -/
def comparisonSplit (q : ℕ) :
    Reg (compareWidth q) ≃ (Reg q × Reg (20*q+10)) × Reg 1 :=
  (regAppendEquiv (q+(20*q+10)) 1).trans
    (Equiv.prodCongr (regAppendEquiv q (20*q+10)) (Equiv.refl (Reg 1)))

private def shuffle (A B C D E : Type*) :
    (((A × B) × C) × (D × E)) ≃ ((A × D) × ((B × C) × E)) where
  toFun x := ((x.1.1.1,x.2.1),((x.1.1.2,x.1.2),x.2.2))
  invFun x := (((x.1.1,x.2.1.1),x.2.1.2),(x.1.2,x.2.2))
  left_inv x := by rcases x with ⟨⟨⟨a,b⟩,c⟩,⟨d,e⟩⟩; rfl
  right_inv x := by rcases x with ⟨⟨a,d⟩,⟨⟨b,c⟩,e⟩⟩; rfl

/-- Bijection assembled from all physical register factors, including zero widths. -/
private def rawReadEquiv (q K a n : ℕ) : Physical q K a n ≃ PreparationSpace q K a n :=
  (TaylorStageAction.stageReadEquiv q K a n).trans
    ((Equiv.prodCongr (comparisonSplit q)
      (Equiv.refl (Reg (q-2) × Bank K a n))).trans
      ((shuffle (Reg q) (Reg (20*q+10)) (Reg 1) (Reg (q-2)) (Bank K a n)).trans
        (Equiv.prodCongr (regAppendEquiv q (q-2)).symm
          (Equiv.refl (Spectator q K a n)))))

def nodeWire (q K a n : ℕ) (i : Fin (20*q+10)) : Fin (wireCount q K a n) :=
  ⟨q+i.val, by
    have hi := i.isLt
    dsimp only [wireCount, bankOffset, compareWidth]
    omega⟩

def flagWire (q K a n : ℕ) (i : Fin 1) : Fin (wireCount q K a n) :=
  ⟨q+(20*q+10)+i.val, by
    have hi := i.isLt
    dsimp only [wireCount, bankOffset, compareWidth]
    omega⟩

def readLocal (q K a n : ℕ) (s : Physical q K a n) : Reg (physicalWidth q) :=
  fun i => s (placement q K a n i)

def readSpectator (q K a n : ℕ) (s : Physical q K a n) : Spectator q K a n :=
  ((fun i => s (nodeWire q K a n i),fun i => s (flagWire q K a n i)),
    TaylorPhysicalBankSwap.readBankData (bankOffset q) K a n s)

private theorem stage_compare_read (q K a n : ℕ) (s : Physical q K a n)
    (i : Fin (compareWidth q)) :
    (TaylorStageAction.stageReadEquiv q K a n s).1 i =
      s (TaylorSelectStage.compareEmbedding q K a n i) := rfl

private theorem stage_prepare_read (q K a n : ℕ) (s : Physical q K a n)
    (i : Fin (q-2)) :
    (TaylorStageAction.stageReadEquiv q K a n s).2.1 i =
      s (TaylorSelectStage.prepareWorkWire q K a n i) := rfl

private theorem raw_local_split (q K a n : ℕ) (s : Physical q K a n) :
    regAppendEquiv q (q-2) (rawReadEquiv q K a n s).1 =
      (((comparisonSplit q (TaylorStageAction.stageReadEquiv q K a n s).1).1.1),
        (TaylorStageAction.stageReadEquiv q K a n s).2.1) := by
  exact (regAppendEquiv q (q-2)).apply_symm_apply _

private theorem rawReadEquiv_apply (q K a n : ℕ) (s : Physical q K a n) :
    rawReadEquiv q K a n s = (readLocal q K a n s, readSpectator q K a n s) := by
  apply Prod.ext
  · apply (regAppendEquiv q (q-2)).injective
    rw [raw_local_split]
    apply Prod.ext
    · funext i
      change (regAppendEquiv q (20*q+10)
        (regAppendEquiv (q+(20*q+10)) 1
          (TaylorStageAction.stageReadEquiv q K a n s).1).1).1 i =
          s (placement q K a n (Fin.castAdd (q-2) i))
      rw [regAppendEquiv_apply_fst, regAppendEquiv_apply_fst, stage_compare_read]
      apply congrArg s
      apply Fin.ext
      change i.val = (placement q K a n (outputWire q i)).val
      exact (placement_length q K a n i).symm
    · funext i
      change (TaylorStageAction.stageReadEquiv q K a n s).2.1 i =
        s (placement q K a n (Fin.natAdd q i))
      rw [stage_prepare_read]
      apply congrArg s
      apply Fin.ext
      change compareWidth q+i.val = (prepareWorkWire q K a n i).val
      exact (prepareWorkWire_val q K a n i).symm
  · apply Prod.ext
    · apply Prod.ext
      · funext i
        change (regAppendEquiv q (20*q+10)
          (regAppendEquiv (q+(20*q+10)) 1
            (TaylorStageAction.stageReadEquiv q K a n s).1).1).2 i =
            s (nodeWire q K a n i)
        rw [regAppendEquiv_apply_snd, regAppendEquiv_apply_fst, stage_compare_read]
        rfl
      · funext i
        change (regAppendEquiv (q+(20*q+10)) 1
          (TaylorStageAction.stageReadEquiv q K a n s).1).2 i =
            s (flagWire q K a n i)
        rw [regAppendEquiv_apply_snd, stage_compare_read]
        rfl
    · rfl

/-- The actual finite reader: scattered local wires plus every spectator bit. -/
def prepareReadEquiv (q K a n : ℕ) : Physical q K a n ≃ PreparationSpace q K a n where
  toFun s := (readLocal q K a n s, readSpectator q K a n s)
  invFun := (rawReadEquiv q K a n).symm
  left_inv s := by
    simpa only [rawReadEquiv_apply] using (rawReadEquiv q K a n).symm_apply_apply s
  right_inv y := by
    simpa only [rawReadEquiv_apply] using (rawReadEquiv q K a n).apply_symm_apply y

@[simp] theorem prepareReadEquiv_apply (q K a n : ℕ) (s : Physical q K a n) :
    prepareReadEquiv q K a n s =
      (readLocal q K a n s, readSpectator q K a n s) := rfl

private theorem context_outside (q K a n : ℕ) (s : Physical q K a n)
    (x : Reg (physicalWidth q)) (j : Fin (wireCount q K a n))
    (hj : ¬ ∃ i, placement q K a n i = j) :
    wireContextExtend (placement q K a n) s x j = s j :=
  (wire_context_extend (physicalWidth q) (wireCount q K a n)
    (placement q K a n) s).2.1 x j hj

/-- Arbitrary local replacement preserves every comparison/flag/bank/data bit. -/
theorem context_coordinates (q K a n : ℕ) (s : Physical q K a n)
    (x : Reg (physicalWidth q)) :
    prepareReadEquiv q K a n (wireContextExtend (placement q K a n) s x) =
      (x, (prepareReadEquiv q K a n s).2) := by
  apply Prod.ext
  · funext i
    exact (wire_context_extend (physicalWidth q) (wireCount q K a n)
      (placement q K a n) s).1 x i
  · apply Prod.ext
    · apply Prod.ext
      · funext i
        change wireContextExtend (placement q K a n) s x (nodeWire q K a n i) = _
        apply context_outside
        apply comparison_outside
        · change q ≤ q+i.val; omega
        · change q+i.val < compareWidth q
          have hi := i.isLt
          dsimp only [compareWidth]
          omega
      · funext i
        change wireContextExtend (placement q K a n) s x (flagWire q K a n i) = _
        apply context_outside
        apply comparison_outside
        · change q ≤ q+(20*q+10)+i.val; omega
        · change q+(20*q+10)+i.val < compareWidth q
          have hi := i.isLt
          dsimp only [compareWidth]
          omega
    · apply Prod.ext
      · funext slot bit
        change wireContextExtend (placement q K a n) s x
          (TaylorPhysicalBankSwap.bankWire (bankOffset q) K a n slot bit) = _
        apply context_outside
        apply bankData_outside
        exact (TaylorPhysicalBankSwap.bankWire_bounds (bankOffset q) K a n slot bit).1
      · funext i
        change wireContextExtend (placement q K a n) s x
          (TaylorPhysicalBankSwap.dataWire (bankOffset q) K a n i) = _
        apply context_outside
        apply bankData_outside
        change bankOffset q ≤ bankOffset q+K*a+i.val
        omega

private def contextBackground (q K a n : ℕ) (y : Spectator q K a n) : Physical q K a n :=
  (prepareReadEquiv q K a n).symm (ZeroStr (physicalWidth q),y)

private theorem context_join (q K a n : ℕ) (x : Reg (physicalWidth q))
    (y : Spectator q K a n) :
    wireContextExtend (placement q K a n) (contextBackground q K a n y) x =
      (prepareReadEquiv q K a n).symm (x,y) := by
  apply (prepareReadEquiv q K a n).injective
  simp only [context_coordinates, contextBackground, Equiv.apply_symm_apply]

private theorem context_embed_apply (q K a n : ℕ) (y z : Spectator q K a n)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (physicalWidth q))) (x : Reg (physicalWidth q)) :
    wireContextEmbed (placement q K a n) (contextBackground q K a n y) ψ
      ((prepareReadEquiv q K a n).symm (x,z)) =
      ψ x * (if z=y then (1 : ℂ) else 0) := by
  have he (t : Reg (physicalWidth q)) :
      (prepareReadEquiv q K a n).symm (x,z) =
        (prepareReadEquiv q K a n).symm (t,y) ↔ t=x ∧ z=y := by
    constructor
    · intro h
      have h' := (prepareReadEquiv q K a n).symm.injective h
      exact ⟨(congrArg Prod.fst h').symm, congrArg Prod.snd h'⟩
    · rintro ⟨rfl,rfl⟩; rfl
  simp only [wireContextEmbed, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    context_join, Qatlib.Foundations.PureStateMath.Ket]
  simp_rw [he]
  by_cases hz : z=y
  · simp [hz, mul_ite]
  · simp [hz]

/-- Full matrix identity for the same mapped physical reflection list.
It applies also to ideal reference steps, which need not be finite tags. -/
theorem reflection_word_coordinates (q K a n : ℕ)
    (gs : List (ReflectionGate (physicalWidth q))) (hgs : reflectionLegal gs) :
    relabelGate (prepareReadEquiv q K a n)
      (reflectionProgramMatrix (gs.map (knownWireGateMap (placement q K a n)))) =
      TensorGate (reflectionProgramMatrix gs)
        (1 : Matrix (Spectator q K a n) (Spectator q K a n) ℂ) := by
  ext l r
  rcases l with ⟨x,y⟩
  rcases r with ⟨u,v⟩
  change reflectionProgramMatrix (gs.map (knownWireGateMap (placement q K a n)))
    ((prepareReadEquiv q K a n).symm (x,y))
    ((prepareReadEquiv q K a n).symm (u,v)) =
      reflectionProgramMatrix gs x u *
        (1 : Matrix (Spectator q K a n) (Spectator q K a n) ℂ) y v
  have hrun := wire_context_program (physicalWidth q) (wireCount q K a n)
    (placement q K a n) (contextBackground q K a n v) gs hgs (Qatlib.Foundations.PureStateMath.Ket u)
  rw [wire_context_ket, context_join, run_reflectionCompile, run_reflectionCompile] at hrun
  have hv := congrFun hrun ((prepareReadEquiv q K a n).symm (x,y))
  rw [context_embed_apply] at hv
  simpa only [ApplyGate, mulVec_ket_apply, Matrix.one_apply] using hv

/-- Actual tag-by-tag renamed word on the full physical register. -/
theorem word_coordinates (q K a n : ℕ)
    (word : List (Instruction (physicalWidth q)))
    (hword : reflectionLegal (word.map interpret)) :
    relabelGate (prepareReadEquiv q K a n)
      (reflectionProgramMatrix ((renameWord (placement q K a n) word).map interpret)) =
      TensorGate (reflectionProgramMatrix (word.map interpret))
        (1 : Matrix (Spectator q K a n) (Spectator q K a n) ℂ) := by
  rw [interpret_renameWord]
  exact reflection_word_coordinates q K a n (word.map interpret) hword

theorem instructions_coordinates (weights : List ℕ) (k K a n : ℕ) :
    relabelGate (prepareReadEquiv (width weights) K a n)
      (reflectionProgramMatrix ((instructions weights k K a n).map interpret)) =
      TensorGate
        (reflectionProgramMatrix ((TaylorPreparationError.automaticInstructions weights k).map interpret))
        (1 : Matrix (Spectator (width weights) K a n) (Spectator (width weights) K a n) ℂ) := by
  apply word_coordinates
  rw [TaylorPreparationError.automaticInstructions_eq]
  exact TaylorMassTreeWord.produce_legal weights (TaylorPreparationError.nodePrecision weights k)

theorem referenceSteps_coordinates (weights : List ℕ) (K a n : ℕ) :
    relabelGate (prepareReadEquiv (width weights) K a n)
      (reflectionProgramMatrix (referenceSteps weights K a n)) =
      TensorGate (reflectionProgramMatrix (TaylorMassTreeWord.referenceWord weights))
        (1 : Matrix (Spectator (width weights) K a n) (Spectator (width weights) K a n) ℂ) :=
  reflection_word_coordinates (width weights) K a n
    (TaylorMassTreeWord.referenceWord weights) (TaylorMassTreeWord.referenceWord_legal weights)

/-- Whole physical-register operator error, including dirty or entangled work.
Positive total mass is not needed until identifying the reference target state. -/
theorem automatic_operator_error (weights : List ℕ) (k K a n : ℕ) :
    ‖reflectionProgramMatrix ((instructions weights k K a n).map interpret) -
      reflectionProgramMatrix (referenceSteps weights K a n)‖ ≤ 1/(2:ℝ)^k := by
  have hlocal :
      ‖reflectionProgramMatrix ((TaylorPreparationError.automaticInstructions weights k).map interpret) -
        reflectionProgramMatrix (TaylorMassTreeWord.referenceWord weights)‖ ≤ 1/(2:ℝ)^k := by
    rw [TaylorPreparationError.automaticInstructions_eq]
    exact (TaylorMassTreeWord.produce_error weights (TaylorPreparationError.nodePrecision weights k)).trans
      (TaylorPreparationError.selected_bound weights k)
  have hn := l2_norm_relabelGate_sub (prepareReadEquiv (width weights) K a n)
    (reflectionProgramMatrix ((instructions weights k K a n).map interpret))
    (reflectionProgramMatrix (referenceSteps weights K a n))
  rw [instructions_coordinates, referenceSteps_coordinates] at hn
  have ht := (l2_tensor_ancilla_error
    (J := Spectator (width weights) K a n)
    (reflectionProgramMatrix ((TaylorPreparationError.automaticInstructions weights k).map interpret))
    (reflectionProgramMatrix (TaylorMassTreeWord.referenceWord weights))).1
  exact (le_of_eq (hn.symm.trans ht)).trans hlocal

end QuantumAlgorithmResearch.DenseHistory.TaylorPreparationOperator
