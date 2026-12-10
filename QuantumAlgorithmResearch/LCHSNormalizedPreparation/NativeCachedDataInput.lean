module

public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
public import Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
public import Qatlib.Concepts.SpinorSampling.FiniteExecution.MeasuredReset
import Mathlib.Data.List.FinRange

/-! # Finite input preparation following computational-basis reset

The recorded basis outcome chooses a concrete local X word. The full branch
applies that word and the supplied preparation gates to the actual Public
projective instrument. Legacy physical layout and controller receipts are
preserved in the research workspace.
-/

public section

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.SpinorSampling.FiniteExecution.MeasuredReset
open scoped BigOperators

/-- The chronological gate word acts with its first gate on the input. -/
@[expose] def finiteInputWordMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (word : List (Matrix I I ℂ)) : Matrix I I ℂ :=
  word.reverse.prod

private theorem finiteInputWordMatrix_cons {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (word : List (Matrix I I ℂ)) :
    finiteInputWordMatrix (U :: word) = finiteInputWordMatrix word * U := by
  simp [finiteInputWordMatrix, List.reverse_cons, List.prod_append]

/-- Concatenation multiplies chronological words in execution order. -/
theorem finiteInputWordMatrix_append {I : Type*} [Fintype I] [DecidableEq I]
    (first last : List (Matrix I I ℂ)) :
    finiteInputWordMatrix (first ++ last) =
      finiteInputWordMatrix last * finiteInputWordMatrix first := by
  simp [finiteInputWordMatrix, List.reverse_append, List.prod_append]

/-- The matrix product is the action of the actual Public circuit with
one gate instruction per letter and no query slots. -/
theorem finiteInputWord_run {I : Type*} [Fintype I] [DecidableEq I]
    (word : List (Matrix I I ℂ)) (O : Matrix I I ℂ) (x : QState I) :
    Run O (word.map Step.gate) x = finiteInputWordMatrix word *ᵥ x := by
  induction word generalizing x with
  | nil => simp [finiteInputWordMatrix]
  | cons U word ih =>
    rw [List.map_cons, run_gate, ih, finiteInputWordMatrix_cons, ← Matrix.mulVec_mulVec] <;> rfl

/-- A recorded one on a requested wire emits exactly one local Pauli X. -/
def basisResetXWord {n : ℕ} (wires : List (Fin n)) (outcome : Reg n) :
    List (Matrix (Reg n) (Reg n) ℂ) :=
  (wires.filter outcome).map (fun i => wireGate n i PauliX)

private theorem local_x_ket {n : ℕ} (i : Fin n) (x : Reg n) :
    wireGate n i PauliX *ᵥ Ket x = Ket (Function.update x i (!(x i))) := by
  change ApplyGate (wireGate n i PauliX) (Ket x) = _
  rw [applyGate_wireGate_ket]
  cases hx : x i <;> simp [PauliX, permMatrix, hx]

private theorem resetX_cons {n : ℕ} (i : Fin n) (wires : List (Fin n)) (x : Reg n) :
    basisResetXWord (i :: wires) x =
      if x i then wireGate n i PauliX :: basisResetXWord wires x
      else basisResetXWord wires x := by
  cases hx : x i <;> simp [basisResetXWord, List.filter_cons, hx]

private theorem resetX_run_basis {n : ℕ} (wires : List (Fin n)) (hd : wires.Nodup) (x : Reg n) :
    finiteInputWordMatrix (basisResetXWord wires x) *ᵥ Ket x =
      Ket (measuredClearBits wires x) := by
  induction wires generalizing x with
  | nil => simp [basisResetXWord, finiteInputWordMatrix, measuredClearBits]
  | cons i wires ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hd
    have htail : basisResetXWord wires (Function.update x i false) = basisResetXWord wires x := by
      unfold basisResetXWord
      apply congrArg (List.map (fun j => wireGate n j PauliX))
      apply List.filter_congr
      intro j hj
      apply Function.update_of_ne
      intro h
      apply hi
      simpa only [h] using hj
    rw [resetX_cons]
    cases hx : x i with
    | false =>
      have he : Function.update x i false = x := Function.update_eq_self_iff.mpr hx.symm
      simpa only [hx, Bool.false_eq_true, if_false, measuredClearBits, he] using ih hn x
    | true =>
      simp only [hx, if_true, finiteInputWordMatrix_cons, ← Matrix.mulVec_mulVec,
        local_x_ket, Bool.not_true, measuredClearBits]
      rw [← htail]
      exact ih hn (Function.update x i false)

/-- Clearing every recorded one on its own wire sends the observed
basis ket to the zero ket on the entire register. -/
theorem basisResetXWord_zero {n : ℕ} (x : Reg n) :
    finiteInputWordMatrix (basisResetXWord (List.finRange n) x) *ᵥ Ket x = Ket (ZeroStr n) := by
  rw [resetX_run_basis _ (List.nodup_finRange _) x]
  have hz : measuredClearBits (List.finRange n) x = ZeroStr n := by
    funext i
    simp [measuredClearBits_apply, ZeroStr]
  rw [hz]

/-- The preparation state is obtained on the actual zero input and
transported to the numbered basis used by the measurement instrument. -/
@[expose] def finitePreparedInput {n : ℕ} (word : List (Matrix (Reg n) (Reg n) ℂ)) :
    QState (Fin (2 ^ n)) :=
  relabelState (bitVecEquiv n) (finiteInputWordMatrix word *ᵥ Ket (ZeroStr n))

private theorem finiteInputWordMatrix_unitary {I : Type*} [Fintype I] [DecidableEq I]
    (word : List (Matrix I I ℂ)) :
    (∀ U ∈ word, U ∈ Matrix.unitaryGroup I ℂ) →
      finiteInputWordMatrix word ∈ Matrix.unitaryGroup I ℂ := by
  induction word with
  | nil => intro _; simp [finiteInputWordMatrix]
  | cons U word ih =>
    intro h
    rw [finiteInputWordMatrix_cons]
    exact mul_mem (ih (fun V hV => h V (List.mem_cons_of_mem _ hV))) (h U List.mem_cons_self)

/-- A finite word of unitary letters prepares a normalized input. -/
theorem finitePreparedInput_normalized {n : ℕ} (word : List (Matrix (Reg n) (Reg n) ℂ))
    (h : ∀ U ∈ word, U ∈ Matrix.unitaryGroup (Reg n) ℂ) :
    Normalized (finitePreparedInput word) :=
  normalized_relabelState (bitVecEquiv n)
    (normalized_applyGate (finiteInputWordMatrix_unitary word h) (normalized_ket _))

/-- A true computational-basis branch followed by its counted reset X
letters and the given finite preparation word. -/
def finiteBasisResetPrepareBranch {n : ℕ} (word : List (Matrix (Reg n) (Reg n) ℂ))
    (x : Reg n) (X : Operator (2 ^ n)) : Operator (2 ^ n) :=
  let U := finiteInputWordMatrix (basisResetXWord (List.finRange n) x ++ word)
  conjBranch (relabelGate (bitVecEquiv n) U)
    (projectiveInstrument.branch (bitVecEquiv n x) X)

private theorem relabel_input_ket {I J : Type*} [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (i : I) : relabelState e (Ket i) = Ket (e i) := by
  funext j
  simp [relabelState, Qatlib.Foundations.PureStateMath.Ket, Equiv.symm_apply_eq]

private theorem projected_input_outer {D : ℕ} (i : Fin D) (X : Operator D) :
    projectiveInstrument.branch i X = X i i • outerProduct (Ket i) := by
  change conjBranch (Projector ({i} : Finset (Fin D))) X = _
  rw [conjBranch_projector_apply]
  ext a b
  by_cases h : a = b
  · subst b
    by_cases ha : a = i <;> simp [Matrix.diagonal_apply, Matrix.smul_apply, outerProduct,
      Qatlib.Foundations.PureStateMath.Ket, ha]
  · by_cases ha : a = i
    · subst a
      simp [Matrix.diagonal_apply, Matrix.smul_apply, outerProduct,
        Qatlib.Foundations.PureStateMath.Ket, h, Ne.symm h]
    · simp [Matrix.diagonal_apply, Matrix.smul_apply, outerProduct,
        Qatlib.Foundations.PureStateMath.Ket, h, ha]

/-- Each reset outcome preserves exactly its incoming diagonal weight,
including zero weight, while preparing the same coherent output. -/
theorem finiteBasisResetPrepare_branch {n : ℕ} (word : List (Matrix (Reg n) (Reg n) ℂ))
    (x : Reg n) (X : Operator (2 ^ n)) :
    finiteBasisResetPrepareBranch word x X =
      X (bitVecEquiv n x) (bitVecEquiv n x) • outerProduct (finitePreparedInput word) := by
  let e := bitVecEquiv n
  let U := finiteInputWordMatrix (basisResetXWord (List.finRange n) x ++ word)
  have hu : relabelGate e U *ᵥ Ket (e x) = finitePreparedInput word := by
    rw [← relabel_input_ket e x]
    change ApplyGate (relabelGate e U) (relabelState e (Ket x)) = _
    rw [applyGate_relabelGate]
    change relabelState e (finiteInputWordMatrix (basisResetXWord (List.finRange n) x ++ word)
      *ᵥ Ket x) = finitePreparedInput word
    rw [finiteInputWordMatrix_append, ← Matrix.mulVec_mulVec, basisResetXWord_zero] <;> rfl
  change conjBranch (relabelGate e U) (projectiveInstrument.branch (e x) X) = _
  rw [projected_input_outer, map_smul, conjBranch_outerProduct, hu] <;> rfl

/-- Retaining all measurement outcomes gives the same pure prepared
operator scaled by the trace of the incoming operator. -/
theorem finiteBasisResetPrepare_total {n : ℕ} (word : List (Matrix (Reg n) (Reg n) ℂ))
    (X : Operator (2 ^ n)) :
    (∑ x : Reg n, finiteBasisResetPrepareBranch word x X) =
      Matrix.trace X • outerProduct (finitePreparedInput word) := by
  simp_rw [finiteBasisResetPrepare_branch]
  rw [← Finset.sum_smul]
  have h := Equiv.sum_comp (bitVecEquiv n) (fun i : Fin (2 ^ n) => X i i)
  rw [h] <;> rfl

/-- The actual binary measurement projector on a single numbered wire,
with all the other wires left unrestricted. -/
def resetMeasurementProjector {n : ℕ} (x : Reg n) (wire : Fin n) : Operator (2 ^ n) :=
  Projector (Finset.univ.filter (fun z : Fin (2 ^ n) => (bitVecEquiv n).symm z wire = x wire))

private theorem reset_measurement_product {n : ℕ} (x : Reg n) (ws : List (Fin n)) :
    finiteInputWordMatrix (ws.map (resetMeasurementProjector x)) =
      Matrix.diagonal (fun z : Fin (2 ^ n) =>
        if ∀ j ∈ ws, (bitVecEquiv n).symm z j = x j then (1 : ℂ) else 0) := by
  classical
  induction ws with
  | nil => simp [finiteInputWordMatrix, Matrix.diagonal_one]
  | cons wire ws ih =>
    rw [List.map_cons, finiteInputWordMatrix_cons, ih, resetMeasurementProjector, Projector,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.forall_mem_cons]
    by_cases hwire : (bitVecEquiv n).symm z wire = x wire <;>
      by_cases htail : ∀ j ∈ ws, (bitVecEquiv n).symm z j = x j <;> simp [hwire, htail]

private theorem reset_measurement_complete {n : ℕ} (x : Reg n) :
    finiteInputWordMatrix ((List.finRange n).map (resetMeasurementProjector x)) =
      Projector ({bitVecEquiv n x} : Finset (Fin (2 ^ n))) := by
  classical
  rw [reset_measurement_product, Projector]
  congr 1
  funext z
  have h : (∀ j ∈ List.finRange n, (bitVecEquiv n).symm z j = x j) ↔
      z = bitVecEquiv n x := by
    constructor
    · intro hz
      apply (bitVecEquiv n).symm.injective
      funext j
      simp only [Equiv.symm_apply_apply]
      exact hz j (List.mem_finRange j)
    · rintro rfl j _
      rw [Equiv.symm_apply_apply]
  simp only [Finset.mem_singleton, h]

private theorem projection_history_product {D : ℕ} (ps : List (Operator D)) (X : Operator D) :
    ps.foldl (fun Y P => conjBranch P Y) X = conjBranch (finiteInputWordMatrix ps) X := by
  induction ps generalizing X with
  | nil => simp [finiteInputWordMatrix, conjBranch_apply]
  | cons P ps ih =>
    rw [List.foldl_cons, ih, finiteInputWordMatrix_cons]
    change ((conjBranch (finiteInputWordMatrix ps)).comp (conjBranch P)) X = _
    rw [conjBranch_comp]

/-- A full sequence of local binary measurements followed by its recorded
local X word and finite input gates. The measurement list has one entry
per wire, and the operator is unnormalized along the selected history. -/
def finiteWireResetPrepareBranch {n : ℕ} (word : List (Matrix (Reg n) (Reg n) ℂ))
    (x : Reg n) (X : Operator (2 ^ n)) : Operator (2 ^ n) :=
  let ps := (List.finRange n).map (resetMeasurementProjector x)
  let U := finiteInputWordMatrix (basisResetXWord (List.finRange n) x ++ word)
  conjBranch (relabelGate (bitVecEquiv n) U) (ps.foldl (fun Y P => conjBranch P Y) X)

/-- The actual per-wire measurement history has exactly the same
unnormalized branch as the computational-basis instrument. -/
theorem finiteWireResetPrepare_eq {n : ℕ} (word : List (Matrix (Reg n) (Reg n) ℂ))
    (x : Reg n) (X : Operator (2 ^ n)) :
    finiteWireResetPrepareBranch word x X = finiteBasisResetPrepareBranch word x X := by
  unfold finiteWireResetPrepareBranch finiteBasisResetPrepareBranch
  dsimp only
  rw [projection_history_product, reset_measurement_complete] <;> rfl

/-- Accepting every reset history preserves trace for a unitary
preparation word and therefore consumes no postselection probability. -/
theorem finiteBasisResetPrepare_trace {n : ℕ} (word : List (Matrix (Reg n) (Reg n) ℂ))
    (h : ∀ U ∈ word, U ∈ Matrix.unitaryGroup (Reg n) ℂ) (X : Operator (2 ^ n)) :
    Matrix.trace (∑ x : Reg n, finiteBasisResetPrepareBranch word x X) = Matrix.trace X := by
  rw [finiteBasisResetPrepare_total, Matrix.trace_smul,
    (outerProduct_density (finitePreparedInput_normalized word h)).2]
  simp

/-- Each concrete branch word pays one reset X per observed one and one
gate per supplied preparation letter, without input-oracle queries. -/
theorem finiteBasisResetPrepare_counts {n : ℕ} (word : List (Matrix (Reg n) (Reg n) ℂ))
    (x : Reg n) :
    let c := (basisResetXWord (List.finRange n) x ++ word).map Step.gate
    GateCount c = ((List.finRange n).filter x).length + word.length ∧ QueryCount c = 0 := by
  have h (gates : List (Matrix (Reg n) (Reg n) ℂ)) :
      GateCount (gates.map Step.gate) = gates.length ∧
        QueryCount (gates.map Step.gate) = 0 := by
    induction gates with
    | nil => exact ⟨rfl, rfl⟩
    | cons U gates ih => simp [ih.1, ih.2, Nat.add_comm]
  simpa only [List.length_append, basisResetXWord, List.length_map] using
    h (basisResetXWord (List.finRange n) x ++ word)

end QuantumAlgorithmResearch.LCHSNormalizedPreparation
