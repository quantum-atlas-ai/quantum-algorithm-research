import QuantumAlgorithmResearch.DenseHistory.TaylorRoutedStage
import QuantumAlgorithmResearch.DenseHistory.TaylorComputedControl
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.LCU
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Concepts.BlockEncoding.LinearCombination
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
The actual routed stage in complete comparison/preparation/bank coordinates.
Only Q = portOracle ... p V is supplied: comparison, route, phase, inverse and
the resulting controlled stage are proved from their actual finite words.
This source equality specifies paid controlled access; it does not manufacture
that access from an uncontrolled oracle.

The comparison workspace and flag are clean in the final input consumer.
Unused comparison capacity and the entire target (PREPARE spare bits, bank,
data) are arbitrary. The full matrix theorem has no clean-work premise.
The supplied body V need not be unitary for these linear identities.

No new instruction producer or cost ledger replaces TaylorSelectStage.instructions.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorStageAction

open Matrix
open TaylorFiniteInstructions TaylorInstructionEmbedding TaylorLengthFlags
open TaylorSelectStage TaylorRoutedStage TaylorBankCoordinates TaylorControlledFresh
open TaylorComputedControl TaylorFlagPhases
open scoped Classical BigOperators

abbrev Bank (K a n : ℕ) := (Fin K → Reg a) × Reg n
abbrev Target (q K a n : ℕ) := Reg (q-2) × Bank K a n
abbrev StageSpace (q K a n : ℕ) := Reg (compareWidth q) × Target q K a n
abbrev Physical (q K a n : ℕ) := Reg (TaylorSelectStage.wireCount q K a n)

def prefixSplit (q K a n : ℕ) :
    (Reg (bankOffset q) × Bank K a n) ≃ StageSpace q K a n :=
  (Equiv.prodCongr (regAppendEquiv (compareWidth q) (q-2))
    (Equiv.refl (Bank K a n))).trans
      (Equiv.prodAssoc (Reg (compareWidth q)) (Reg (q-2)) (Bank K a n))

/-- Retain every physical coordinate, including all spare PREPARE work. -/
def stageReadEquiv (q K a n : ℕ) : Physical q K a n ≃ StageSpace q K a n :=
  (fullReadEquiv (bankOffset q) K a n).trans (prefixSplit q K a n)

private theorem read_compare (q K a n : ℕ) (x : Physical q K a n)
    (i : Fin (compareWidth q)) :
    (stageReadEquiv q K a n x).1 i = x (compareEmbedding q K a n i) := rfl

private theorem read_prepare (q K a n : ℕ) (x : Physical q K a n) (i : Fin (q-2)) :
    (stageReadEquiv q K a n x).2.1 i = x (prepareWorkWire q K a n i) := rfl

private theorem read_bank (q K a n : ℕ) (x : Physical q K a n) (s : Fin K) (b : Fin a) :
    (stageReadEquiv q K a n x).2.2.1 s b =
      x (TaylorPhysicalBankSwap.bankWire (bankOffset q) K a n s b) := rfl

private theorem read_data (q K a n : ℕ) (x : Physical q K a n) (i : Fin n) :
    (stageReadEquiv q K a n x).2.2.2 i =
      x (TaylorPhysicalBankSwap.dataWire (bankOffset q) K a n i) := rfl

private theorem context_outside (q K a n : ℕ) (s : Physical q K a n)
    (x : Reg (compareWidth q)) (w : Fin (TaylorSelectStage.wireCount q K a n))
    (hw : compareWidth q ≤ w.val) :
    wireContextExtend (compareEmbedding q K a n) s x w = s w := by
  apply (wire_context_extend (compareWidth q) (TaylorSelectStage.wireCount q K a n)
    (compareEmbedding q K a n) s).2.1 x w
  rintro ⟨i,hi⟩
  have hv := congrArg Fin.val hi
  change i.val = w.val at hv
  have hlt := i.isLt
  omega

/-- Prefix placement in the actual full stage coordinates; the target
background is unrestricted. This avoids casts between associations of N. -/
private theorem context_coordinates (q K a n : ℕ) (s : Physical q K a n)
    (x : Reg (compareWidth q)) :
    stageReadEquiv q K a n (wireContextExtend (compareEmbedding q K a n) s x) =
      (x, (stageReadEquiv q K a n s).2) := by
  apply Prod.ext
  · funext i
    rw [read_compare]
    exact (wire_context_extend (compareWidth q) (TaylorSelectStage.wireCount q K a n)
      (compareEmbedding q K a n) s).1 x i
  · apply Prod.ext
    · funext i
      simp only [read_prepare]
      exact context_outside q K a n s x _ (prepareWorkWire_bounds q K a n i).1
    · apply Prod.ext
      · funext slot b
        simp only [read_bank]
        apply context_outside
        have hb := (TaylorPhysicalBankSwap.bankWire_bounds (bankOffset q) K a n slot b).1
        dsimp only [bankOffset, TaylorPhysicalBankSwap.bankWire] at hb ⊢
        omega
      · funext i
        simp only [read_data]
        apply context_outside
        change compareWidth q ≤ bankOffset q+K*a+i.val
        dsimp only [bankOffset]
        omega

private def stageBackground (q K a n : ℕ) (y : Target q K a n) : Physical q K a n :=
  (stageReadEquiv q K a n).symm (ZeroStr (compareWidth q), y)

private theorem context_join (q K a n : ℕ) (x : Reg (compareWidth q))
    (y : Target q K a n) :
    wireContextExtend (compareEmbedding q K a n) (stageBackground q K a n y) x =
      (stageReadEquiv q K a n).symm (x,y) := by
  apply (stageReadEquiv q K a n).injective
  simp only [context_coordinates, stageBackground, Equiv.apply_symm_apply]

private theorem context_embed_apply (q K a n : ℕ) (y z : Target q K a n)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (compareWidth q))) (x : Reg (compareWidth q)) :
    wireContextEmbed (compareEmbedding q K a n) (stageBackground q K a n y) ψ
      ((stageReadEquiv q K a n).symm (x,z)) =
      ψ x * (if z=y then (1 : ℂ) else 0) := by
  have he (t : Reg (compareWidth q)) :
      (stageReadEquiv q K a n).symm (x,z) = (stageReadEquiv q K a n).symm (t,y) ↔
        t=x ∧ z=y := by
    constructor
    · intro h
      have h' := (stageReadEquiv q K a n).symm.injective h
      exact ⟨(congrArg Prod.fst h').symm, congrArg Prod.snd h'⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  simp only [wireContextEmbed, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    context_join, Qatlib.Foundations.PureStateMath.Ket]
  simp_rw [he]
  by_cases hz : z=y
  · simp [hz, mul_ite]
  · simp [hz]

/-- Same arbitrary-background proof as the prefix lift, now with the exact
stage grouping instead of a cast of the physical register width. -/
theorem region_word_coordinates (q K a n : ℕ) (word : List (Instruction (compareWidth q)))
    (hword : reflectionLegal (word.map interpret)) :
    relabelGate (stageReadEquiv q K a n)
      (reflectionProgramMatrix ((renameWord (compareEmbedding q K a n) word).map interpret)) =
      TensorGate (reflectionProgramMatrix (word.map interpret))
        (1 : Matrix (Target q K a n) (Target q K a n) ℂ) := by
  ext l r
  rcases l with ⟨x,y⟩
  rcases r with ⟨u,v⟩
  change reflectionProgramMatrix ((renameWord (compareEmbedding q K a n) word).map interpret)
    ((stageReadEquiv q K a n).symm (x,y)) ((stageReadEquiv q K a n).symm (u,v)) =
      reflectionProgramMatrix (word.map interpret) x u *
        (1 : Matrix (Target q K a n) (Target q K a n) ℂ) y v
  have hrun := context_program (compareEmbedding q K a n) (stageBackground q K a n v)
    word hword (Qatlib.Foundations.PureStateMath.Ket u)
  rw [wire_context_ket, context_join, run_reflectionCompile, run_reflectionCompile] at hrun
  have hv := congrFun hrun ((stageReadEquiv q K a n).symm (x,y))
  rw [context_embed_apply] at hv
  simpa only [ApplyGate, mulVec_ket_apply, Matrix.one_apply] using hv

theorem compare_coordinates (q K a n : ℕ) (j : Fin K) :
    relabelGate (stageReadEquiv q K a n) (compareMatrix q K a n j) =
      TensorGate (comparator q K (j.val+1))
        (1 : Matrix (Target q K a n) (Target q K a n) ℂ) := by
  exact region_word_coordinates q K a n (fixedActiveInstructions q K (j.val+1))
    (fixed_active_resources q K (j.val+1)).1

private theorem phaseInstructions_eq (q K a n : ℕ) (τ : ℚ) :
    phaseInstructions q K a n τ = renameWord (compareEmbedding q K a n)
      (tauInstructions (finalFlag q) (negativeTime τ)) := by
  unfold phaseInstructions
  cases negativeTime τ <;> rfl

private theorem local_phase_diagonal (q : ℕ) (negative : Bool) :
    reflectionProgramMatrix ((tauInstructions (finalFlag q) negative).map interpret) =
      Matrix.diagonal (fun x : Reg (compareWidth q) =>
        if x (finalFlag q) then zeta negative else 1) := by
  ext x y
  have h := congrFun (tau_basis (finalFlag q) negative y) x
  rw [run_reflectionCompile] at h
  simp only [ApplyGate, mulVec_ket_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [h]
  by_cases he : x=y
  · subst x
    simp [Qatlib.Foundations.PureStateMath.Ket]
  · have hz : (if y (finalFlag q) then zeta negative else 1) * Qatlib.Foundations.PureStateMath.Ket y x = 0 := by
      simp only [Qatlib.Foundations.PureStateMath.Ket, if_neg he, mul_zero]
    exact hz.trans (Matrix.diagonal_apply_ne _ he).symm

private theorem diagonal_tensor_select {P Y : Type*} [Fintype P] [DecidableEq P]
    [Fintype Y] [DecidableEq Y] (d : P → ℂ) :
    TensorGate (Matrix.diagonal d) (1 : Matrix Y Y ℂ) =
      select (fun p => d p • (1 : Matrix Y Y ℂ)) := by
  ext l r
  rcases l with ⟨p,i⟩
  rcases r with ⟨s,k⟩
  change (if p=s then d p else 0) * (if i=k then (1 : ℂ) else 0) =
    if p=s then (d p • (1 : Matrix Y Y ℂ)) i k else 0
  by_cases hp : p=s <;> simp [hp, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]

theorem phase_coordinates (q K a n : ℕ) (τ : ℚ) :
    relabelGate (stageReadEquiv q K a n) (phaseMatrix q K a n τ) =
      select (fun p : Reg (compareWidth q) => if p (finalFlag q) then
        zeta (negativeTime τ) • (1 : Matrix (Target q K a n) (Target q K a n) ℂ) else 1) := by
  change relabelGate (stageReadEquiv q K a n)
    (reflectionProgramMatrix ((phaseInstructions q K a n τ).map interpret)) = _
  rw [phaseInstructions_eq, region_word_coordinates q K a n _ (tauInstructions_legal _ _)]
  trans TensorGate (Matrix.diagonal (fun x : Reg (compareWidth q) =>
    if x (finalFlag q) then zeta (negativeTime τ) else 1))
      (1 : Matrix (Target q K a n) (Target q K a n) ℂ)
  · exact congrArg (fun M : Matrix (Reg (compareWidth q)) (Reg (compareWidth q)) ℂ =>
      TensorGate M (1 : Matrix (Target q K a n) (Target q K a n) ℂ))
        (local_phase_diagonal q (negativeTime τ))
  rw [diagonal_tensor_select]
  congr 1
  funext p
  cases p (finalFlag q) <;> simp

noncomputable def targetBody (q K a n : ℕ) (j : Fin K)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ) :
    Matrix (Target q K a n) (Target q K a n) ℂ :=
  TensorGate (1 : Matrix (Reg (q-2)) (Reg (q-2)) ℂ) (freshLift j V)

private theorem split_flag (q : ℕ) (c : Reg (compareWidth q)) (w : Reg (q-2)) :
    (regAppendEquiv (compareWidth q) (q-2)).symm (c,w) (prefixFlag q) = c (finalFlag q) := by
  exact congrArg (fun z : Reg (compareWidth q) × Reg (q-2) => z.1 (finalFlag q))
    ((regAppendEquiv (compareWidth q) (q-2)).apply_symm_apply (c,w))

theorem port_coordinates (q K a n : ℕ) (j : Fin K)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ) :
    relabelGate (stageReadEquiv q K a n) (portOracle q K a n j V) =
      select (fun c : Reg (compareWidth q) => if c (finalFlag q) then targetBody q K a n j V else 1) := by
  have hc := relabelGate_relabelGate (fullReadEquiv (bankOffset q) K a n).symm
    (prefixOracle (fun s : Reg (bankOffset q) => s (prefixFlag q)) j V)
  simp only [Equiv.symm_symm] at hc
  have ht : relabelGate (stageReadEquiv q K a n) (portOracle q K a n j V) =
      relabelGate (prefixSplit q K a n)
        (prefixOracle (fun s : Reg (bankOffset q) => s (prefixFlag q)) j V) := by
    calc
      _ = relabelGate (prefixSplit q K a n)
          (relabelGate (fullReadEquiv (bankOffset q) K a n) (portOracle q K a n j V)) :=
        (Qatlib.Concepts.GateVocabulary.GateVocab.relabelGate_trans (fullReadEquiv (bankOffset q) K a n)
          (prefixSplit q K a n) (portOracle q K a n j V)).symm
      _ = _ := congrArg (relabelGate (prefixSplit q K a n)) hc
  refine ht.trans ?_
  ext l r
  rcases l with ⟨c,⟨w,b⟩⟩
  rcases r with ⟨d,⟨v,b'⟩⟩
  let e := regAppendEquiv (compareWidth q) (q-2)
  have he : e.symm (c,w) = e.symm (d,v) ↔ c=d ∧ w=v := by
    constructor
    · intro h
      have h' := e.symm.injective h
      exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  change (if e.symm (c,w) = e.symm (d,v) then
      (if e.symm (c,w) (prefixFlag q) then freshLift j V else 1) b b' else 0) =
    (if c=d then (if c (finalFlag q) then targetBody q K a n j V else 1) (w,b) (v,b') else 0)
  have hflag : e.symm (c,w) (prefixFlag q) = c (finalFlag q) := split_flag q c w
  simp only [he, hflag]
  by_cases hc : c=d
  · subst d
    simp only [true_and, if_true]
    cases hf : c (finalFlag q)
    · simp only [Bool.false_eq_true, if_false]
      change (if w=v then (if b=b' then (1 : ℂ) else 0) else 0) =
        (if (w,b)=(v,b') then (1 : ℂ) else 0)
      simp only [Prod.mk.injEq]
      by_cases hw : w=v <;> simp [hw]
    · simp only [if_true]
      change (if w=v then freshLift j V b b' else 0) =
        (if w=v then (1 : ℂ) else 0) * freshLift j V b b'
      by_cases hw : w=v <;> simp [hw]
  · simp only [hc, false_and, if_false]

private theorem phase_select_product {P Y : Type*} [Fintype P] [DecidableEq P]
    [Fintype Y] [DecidableEq Y] (flag : P → Bool) (z : ℂ) (V : Matrix Y Y ℂ) :
    select (fun p => if flag p then z • (1 : Matrix Y Y ℂ) else 1) *
      select (fun p => if flag p then V else 1) =
      select (fun p => if flag p then z • V else 1) := by
  rw [parallel_select_mul]
  congr 1
  funext p
  cases flag p
  · simp only [Bool.false_eq_true, if_false, Matrix.one_mul]
  · simp only [if_true, Matrix.smul_mul, Matrix.one_mul]

set_option maxHeartbeats 800000 in
/-- Complete matrix semantics of the actual routed stage. Only the original
fixed-port oracle interpretation is assumed, never a stage correctness law. -/
theorem stage_matrix (q K a n : ℕ) (p j : Fin K) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (Q : Matrix (Physical q K a n) (Physical q K a n) ℂ)
    (hQ : Q = portOracle q K a n p V) :
    relabelGate (stageReadEquiv q K a n)
      (evaluate Q (TaylorQueryInstructions.compile (instructions q K a n p j τ))) =
      computedControl q K (j.val+1) (zeta (negativeTime τ)) (targetBody q K a n j V) := by
  have hC := compare_coordinates q K a n j
  have hCH : relabelGate (stageReadEquiv q K a n) (compareMatrix q K a n j)ᴴ =
      TensorGate (comparator q K (j.val+1))ᴴ
        (1 : Matrix (Target q K a n) (Target q K a n) ℂ) := by
    have hs : relabelGate (stageReadEquiv q K a n) ((compareMatrix q K a n j)ᴴ) =
        (relabelGate (stageReadEquiv q K a n) (compareMatrix q K a n j))ᴴ :=
      (Matrix.conjTranspose_reindex (stageReadEquiv q K a n) (stageReadEquiv q K a n)
        (compareMatrix q K a n j)).symm
    calc
      _ = (relabelGate (stageReadEquiv q K a n) (compareMatrix q K a n j))ᴴ := hs
      _ = (TensorGate (comparator q K (j.val+1))
          (1 : Matrix (Target q K a n) (Target q K a n) ℂ))ᴴ :=
        congrArg Matrix.conjTranspose hC
      _ = _ := by rw [tensorGate_conjTranspose, Matrix.conjTranspose_one]
  rw [evaluate_supplied_port q K a n p j τ V Q hQ]
  simp only [Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul]
  rw [hCH, phase_coordinates q K a n τ, port_coordinates q K a n j V, hC]
  have hp := phase_select_product (fun c : Reg (compareWidth q) => c (finalFlag q))
    (zeta (negativeTime τ)) (targetBody q K a n j V)
  have h := congrArg (fun M : Matrix (Reg (prefixWidth q) × Target q K a n)
      (Reg (prefixWidth q) × Target q K a n) ℂ =>
    TensorGate (comparator q K (j.val+1))ᴴ
      (1 : Matrix (Target q K a n) (Target q K a n) ℂ) * M *
    TensorGate (comparator q K (j.val+1))
      (1 : Matrix (Target q K a n) (Target q K a n) ℂ)) hp
  let A : Matrix (Reg (prefixWidth q) × Target q K a n)
      (Reg (prefixWidth q) × Target q K a n) ℂ :=
    TensorGate (comparator q K (j.val+1))ᴴ 1
  let B : Matrix (Reg (prefixWidth q) × Target q K a n)
      (Reg (prefixWidth q) × Target q K a n) ℂ :=
    select (fun c : Reg (prefixWidth q) => if c (finalFlag q) then
      zeta (negativeTime τ) • (1 : Matrix (Target q K a n) (Target q K a n) ℂ) else 1)
  let F : Matrix (Reg (prefixWidth q) × Target q K a n)
      (Reg (prefixWidth q) × Target q K a n) ℂ :=
    select (fun c : Reg (prefixWidth q) => if c (finalFlag q) then targetBody q K a n j V else 1)
  let D : Matrix (Reg (prefixWidth q) × Target q K a n)
      (Reg (prefixWidth q) × Target q K a n) ℂ :=
    TensorGate (comparator q K (j.val+1)) 1
  let E : Matrix (Reg (prefixWidth q) × Target q K a n)
      (Reg (prefixWidth q) × Target q K a n) ℂ :=
    select (fun c : Reg (prefixWidth q) => if c (finalFlag q) then
      zeta (negativeTime τ) • targetBody q K a n j V else 1)
  have hh : A * (B * F) * D = A * E * D := h
  change (A * B * F) * D = A * E * D
  exact (congrArg (fun M => M * D) (Matrix.mul_assoc A B F)).trans hh

/-- The real finite stage restores the actual comparison input prefix. The
unrestricted target may entangle spare PREPARE work, every bank slot and data.
The active flag is exactly j+1 <= raw length <= K, including all boundary inputs. -/
theorem stage_action (q K a n : ℕ) (p j : Fin K) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (Q : Matrix (Physical q K a n) (Physical q K a n) ℂ)
    (hQ : Q = portOracle q K a n p V)
    (s : Reg (compareWidth q)) (x : Reg q) (ψ : Qatlib.Foundations.PureStateMath.QState (Target q K a n)) :
    ApplyGate (evaluate Q (TaylorQueryInstructions.compile (instructions q K a n p j τ)))
      (relabelState (stageReadEquiv q K a n).symm
        (TensorState (Qatlib.Foundations.PureStateMath.Ket (inputPrefix q K (j.val+1) s x)) ψ)) =
      relabelState (stageReadEquiv q K a n).symm
        (TensorState (Qatlib.Foundations.PureStateMath.Ket (inputPrefix q K (j.val+1) s x))
          (ApplyGate (if activeValue q K (j.val+1) x then
            zeta (negativeTime τ) • targetBody q K a n j V else 1) ψ)) := by
  have h := congrArg (fun M => relabelGate (stageReadEquiv q K a n).symm M)
    (stage_matrix q K a n p j τ V Q hQ)
  rw [relabelGate_relabelGate] at h
  rw [h, applyGate_relabelGate]
  have hwidth : compareWidth q = prefixWidth q := by
    simp [TaylorSelectStage.compareWidth, prefixWidth]
  let s' : Reg (prefixWidth q) := hwidth ▸ s
  have hstate := computedControl_state q K (j.val+1) (zeta (negativeTime τ))
    (targetBody q K a n j V) s' x ψ
  simpa only [s', hwidth] using
    congrArg (relabelState (stageReadEquiv q K a n).symm) hstate

/-- Counts refer to the identical actual stage used in stage_matrix/action. -/
theorem stage_resources (q K a n : ℕ) (p j : Fin K) (τ : ℚ) :
    adjointQueryCount (TaylorQueryInstructions.compile (instructions q K a n p j τ)) = 1 ∧
      adjointGateCount (TaylorQueryInstructions.compile (instructions q K a n p j τ)) ≤
        1200*q+604+6*a :=
  ⟨compiled_queryCount q K a n p j τ, compiled_gateCount q K a n p j τ⟩

end QuantumAlgorithmResearch.DenseHistory.TaylorStageAction
