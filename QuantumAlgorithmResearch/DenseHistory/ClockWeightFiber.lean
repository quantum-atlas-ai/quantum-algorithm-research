import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComputedMean
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
import Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
import Qatlib.Concepts.QueryComplexity.DegreeMethod.LocalCapability
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.ProjectedUnitaryEncoding
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Coordinate fibers for the actual computed clock-weight program.

Raw inputs occupy the original low `n` physical wires. All remaining physical
wires form the independent coefficient ancilla. The equivalence below is only
a change of coordinates: the delivered circuits retain every source gate.
The arbitrary finite spectator may contain the second clock, the system and
the purification environment; the Run theorems quantify over arbitrary joint
states, including entangled states.

The coordinate circuit counts retain source matrix-macro steps. Physical
one-qubit/CNOT transport is proved separately in ClockWeightPhysical.
This module introduces no simulator, controlled-access or AE claims.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Qatlib Matrix
open scoped Classical BigOperators

set_option autoImplicit false

/-- The entire coefficient ancilla, excluding only the low raw-input wires. -/
def q1ComputedMeanAuxWires {n b : ℕ} (p : BooleanDAGWord n b) : ℕ :=
  p.nodes + 4*b + 1

/-- Split a physical register into (coefficient ancilla, raw input).
The raw input is the low `n` segment, not a supplied threshold word. -/
def q1ComputedMeanSplit {n b : ℕ} (p : BooleanDAGWord n b) :
    Reg (q1ComputedMeanWires p) ≃ Reg (q1ComputedMeanAuxWires p) × Reg n where
  toFun z :=
    (fun j => z ⟨n+j.val, by
       have := j.isLt
       dsimp only [q1ComputedMeanWires, q1ComputedMeanAuxWires] at *
       omega⟩,
     fun j => z ⟨j.val, by
       have := j.isLt
       dsimp only [q1ComputedMeanWires]
       omega⟩)
  invFun z j := if hj : j.val < n then z.2 ⟨j.val,hj⟩
    else z.1 ⟨j.val-n,by
      have := j.isLt
      dsimp only [q1ComputedMeanWires, q1ComputedMeanAuxWires] at *
      omega⟩
  left_inv z := by
    funext j
    by_cases hj : j.val < n
    · simp only [dif_pos hj]
    · simp only [dif_neg hj]
      apply congrArg z
      apply Fin.ext
      dsimp only
      omega
  right_inv z := by
    apply Prod.ext
    · funext j
      have hj : ¬ n+j.val < n := by omega
      simp only [dif_neg hj]
      change z.1 ⟨n+j.val-n,_⟩ = z.1 j
      apply congrArg z.1
      apply Fin.ext
      dsimp only
      omega
    · funext j
      simp only [dif_pos j.isLt]

/-- Joining the zero auxiliary sector recovers the actual raw-input frame. -/
theorem q1_computed_mean_split_symm_zero {n b : ℕ} (p : BooleanDAGWord n b)
    (x : Reg n) :
    (q1ComputedMeanSplit p).symm (ZeroStr (q1ComputedMeanAuxWires p),x) =
      q1ComputedMeanInput p x := by
  funext j
  change (if hj : j.val < n then x ⟨j.val,hj⟩ else false) = _
  rfl

/-- Both the raw input and every zero auxiliary bit are identified, with no
threshold-correctness or frame-equality assumption supplied by a consumer. -/
theorem q1_computed_mean_split_input {n b : ℕ} (p : BooleanDAGWord n b)
    (x : Reg n) :
    q1ComputedMeanSplit p (q1ComputedMeanInput p x) =
      (ZeroStr (q1ComputedMeanAuxWires p),x) := by
  rw [← q1_computed_mean_split_symm_zero p x]
  exact (q1ComputedMeanSplit p).apply_symm_apply _

/-- Row relabeling of the actual frame is the standard zero-ancilla fiber. -/
theorem q1_computed_mean_frame_relabel {n b : ℕ} (p : BooleanDAGWord n b) :
    (fun z x => q1ComputedMeanFrame p ((q1ComputedMeanSplit p).symm z) x) =
      encodingFiber (I := Reg n) (ZeroStr (q1ComputedMeanAuxWires p)) := by
  ext z x
  rw [encodingFiber_apply]
  change (if (q1ComputedMeanSplit p).symm z = q1ComputedMeanInput p x
    then (1 : ℂ) else 0) = _
  have he : (q1ComputedMeanSplit p).symm z = q1ComputedMeanInput p x ↔
      z = (ZeroStr (q1ComputedMeanAuxWires p),x) := by
    rw [← q1_computed_mean_split_symm_zero p x]
    exact (q1ComputedMeanSplit p).symm.injective.eq_iff
  simp only [he]

/-- Exact entry of the actual physical program at its raw-input zero-work sector. -/
theorem q1_computed_mean_raw_corner_entry {n b : ℕ} (p : BooleanDAGWord n b)
    (x y : Reg n) :
    reflectionProgramMatrix (q1ComputedMeanSteps p)
      (q1ComputedMeanInput p x) (q1ComputedMeanInput p y) =
      Matrix.diagonal (fun z : Reg n =>
        (q1ComparisonValue b (q1ComputedMeanWord p z) : ℂ)) x y := by
  have h := congrArg (fun A : Matrix (Reg n) (Reg n) ℂ => A x y)
    (q1_computed_mean_corner n b p)
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, q1ComputedMeanFrame] using h

/-- Same source matrix in standard coefficient-ancilla coordinates. -/
noncomputable def q1ComputedMeanFiberMatrix {n b : ℕ} (p : BooleanDAGWord n b) :
    Matrix (Reg (q1ComputedMeanAuxWires p) × Reg n)
      (Reg (q1ComputedMeanAuxWires p) × Reg n) ℂ :=
  relabelGate (q1ComputedMeanSplit p) (reflectionProgramMatrix (q1ComputedMeanSteps p))

theorem q1_computed_mean_fiber_corner {n b : ℕ} (p : BooleanDAGWord n b) :
    compress (encodingFiber (ZeroStr (q1ComputedMeanAuxWires p)))
      (q1ComputedMeanFiberMatrix p)
      (encodingFiber (ZeroStr (q1ComputedMeanAuxWires p))) =
      Matrix.diagonal (fun x : Reg n =>
        (q1ComparisonValue b (q1ComputedMeanWord p x) : ℂ)) := by
  ext x y
  rw [compress_encodingFiber_eq]
  change reflectionProgramMatrix (q1ComputedMeanSteps p)
    ((q1ComputedMeanSplit p).symm (ZeroStr (q1ComputedMeanAuxWires p),x))
    ((q1ComputedMeanSplit p).symm (ZeroStr (q1ComputedMeanAuxWires p),y)) = _
  rw [q1_computed_mean_split_symm_zero, q1_computed_mean_split_symm_zero]
  exact q1_computed_mean_raw_corner_entry p x y

/-- Ready to consume in `independent_ancilla_blockEncoding_product`, without
asking the consumer to provide a correct threshold or a new frame certificate. -/
theorem q1_computed_mean_fiber_encoding {n b : ℕ} (p : BooleanDAGWord n b) :
    ProjectedUnitaryEncoding
      (Matrix.diagonal (fun x : Reg n =>
        (q1ComparisonValue b (q1ComputedMeanWord p x) : ℂ)))
      (q1ComputedMeanFiberMatrix p)
      (encodingFiber (ZeroStr (q1ComputedMeanAuxWires p)))
      (encodingFiber (ZeroStr (q1ComputedMeanAuxWires p))) := by
  obtain ⟨_, _, _, _, _, hu⟩ := q1_computed_mean_resources n b p
  exact ⟨(relabelGate_mem_unitaryGroup (q1ComputedMeanSplit p) _).2 hu,
    encodingFiber_isIsometry _, encodingFiber_isIsometry _,
    q1_computed_mean_fiber_corner p⟩

theorem q1_computed_mean_fiber_blockEncoding {n b : ℕ} (p : BooleanDAGWord n b) :
    BlockEncoding
      (Matrix.diagonal (fun x : Reg n =>
        (q1ComparisonValue b (q1ComputedMeanWord p x) : ℂ)))
      (q1ComputedMeanFiberMatrix p)
      (encodingFiber (ZeroStr (q1ComputedMeanAuxWires p)))
      (encodingFiber (ZeroStr (q1ComputedMeanAuxWires p))) 1 0 :=
  (Qatlib.Concepts.BlockEncoding.ProjectedUnitaryEncoding.toBlockEncoding (q1_computed_mean_fiber_encoding p))

/-! Actual retained instruction lists: coordinate changes do not merge gates. -/

noncomputable def q1ComputedMeanFiberCircuit {n b : ℕ} (p : BooleanDAGWord n b) :
    Circuit (Reg (q1ComputedMeanAuxWires p) × Reg n) :=
  relabelCircuit (q1ComputedMeanSplit p) (reflectionCompile (q1ComputedMeanSteps p))

private theorem run_relabel_reflection {a : ℕ} {H : Type*}
    [Fintype H] [DecidableEq H] (e : Reg a ≃ H)
    (gs : List (ReflectionGate a)) (ψ : Qatlib.Foundations.PureStateMath.QState H) :
    Run (1 : Matrix H H ℂ) (relabelCircuit e (reflectionCompile gs)) ψ =
      ApplyGate (relabelGate e (reflectionProgramMatrix gs)) ψ := by
  induction gs generalizing ψ with
  | nil => simp [reflectionCompile, reflectionProgramMatrix, relabelCircuit,
      Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one]
  | cons g gs ih =>
      simp only [reflectionCompile, List.map_cons, relabelCircuit_gate, run_gate]
      rw [reflectionProgramMatrix, Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul, applyGate_mul]
      exact ih _

theorem q1_computed_mean_fiber_run {n b : ℕ} (p : BooleanDAGWord n b)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (q1ComputedMeanAuxWires p) × Reg n)) :
    Run 1 (q1ComputedMeanFiberCircuit p) ψ =
      ApplyGate (q1ComputedMeanFiberMatrix p) ψ :=
  run_relabel_reflection (q1ComputedMeanSplit p) (q1ComputedMeanSteps p) ψ

theorem q1_computed_mean_fiber_counts {n b : ℕ} (p : BooleanDAGWord n b) :
    QueryCount (q1ComputedMeanFiberCircuit p) = 0 ∧
      GateCount (q1ComputedMeanFiberCircuit p) = (q1ComputedMeanSteps p).length ∧
      (q1ComputedMeanSteps p).length ≤ 60*p.nodes+16*b^2+30*b+1 := by
  obtain ⟨_, _, hb, hq, hg, _⟩ := q1_computed_mean_resources n b p
  have hr := relabelCircuit_legality_resources (q1ComputedMeanSplit p)
    (reflectionCompile (q1ComputedMeanSteps p))
  exact ⟨hr.2.1.trans hq, hr.2.2.1.trans hg, hb⟩

/-! Arbitrary spectators, with the same standard coefficient-ancilla fiber. -/

def q1ComputedMeanSpectatorEquiv {n b : ℕ} (p : BooleanDAGWord n b)
    (S : Type*) :
    (Reg (q1ComputedMeanWires p) × S) ≃
      Reg (q1ComputedMeanAuxWires p) × (Reg n × S) :=
  (Equiv.prodCongr (q1ComputedMeanSplit p) (Equiv.refl S)).trans
    (Equiv.prodAssoc _ _ _)

noncomputable def q1ComputedMeanSpectatorMatrix {n b : ℕ} (p : BooleanDAGWord n b)
    (S : Type*) [Fintype S] [DecidableEq S] :
    Matrix (Reg (q1ComputedMeanAuxWires p) × (Reg n × S))
      (Reg (q1ComputedMeanAuxWires p) × (Reg n × S)) ℂ :=
  relabelGate (q1ComputedMeanSpectatorEquiv p S)
    (TensorGate (reflectionProgramMatrix (q1ComputedMeanSteps p)) (1 : Matrix S S ℂ))

theorem q1_computed_mean_spectator_corner {n b : ℕ} (p : BooleanDAGWord n b)
    (S : Type*) [Fintype S] [DecidableEq S] :
    compress (encodingFiber (ZeroStr (q1ComputedMeanAuxWires p)))
      (q1ComputedMeanSpectatorMatrix p S)
      (encodingFiber (ZeroStr (q1ComputedMeanAuxWires p))) =
      TensorGate (Matrix.diagonal (fun x : Reg n =>
        (q1ComparisonValue b (q1ComputedMeanWord p x) : ℂ))) (1 : Matrix S S ℂ) := by
  ext x y
  rw [compress_encodingFiber_eq]
  change reflectionProgramMatrix (q1ComputedMeanSteps p)
    ((q1ComputedMeanSplit p).symm (ZeroStr (q1ComputedMeanAuxWires p),x.1))
    ((q1ComputedMeanSplit p).symm (ZeroStr (q1ComputedMeanAuxWires p),y.1)) *
      (1 : Matrix S S ℂ) x.2 y.2 = _
  rw [q1_computed_mean_split_symm_zero, q1_computed_mean_split_symm_zero,
    q1_computed_mean_raw_corner_entry]
  rfl

theorem q1_computed_mean_spectator_encoding {n b : ℕ} (p : BooleanDAGWord n b)
    (S : Type*) [Fintype S] [DecidableEq S] :
    ProjectedUnitaryEncoding
      (TensorGate (Matrix.diagonal (fun x : Reg n =>
        (q1ComparisonValue b (q1ComputedMeanWord p x) : ℂ))) (1 : Matrix S S ℂ))
      (q1ComputedMeanSpectatorMatrix p S)
      (encodingFiber (ZeroStr (q1ComputedMeanAuxWires p)))
      (encodingFiber (ZeroStr (q1ComputedMeanAuxWires p))) := by
  obtain ⟨_, _, _, _, _, hu⟩ := q1_computed_mean_resources n b p
  refine ⟨?_, encodingFiber_isIsometry _, encodingFiber_isIsometry _,
    q1_computed_mean_spectator_corner p S⟩
  exact (relabelGate_mem_unitaryGroup (q1ComputedMeanSpectatorEquiv p S) _).2
    (tensorGate_unitary hu (Matrix.unitaryGroup S ℂ).one_mem)

theorem q1_computed_mean_spectator_blockEncoding {n b : ℕ} (p : BooleanDAGWord n b)
    (S : Type*) [Fintype S] [DecidableEq S] :
    BlockEncoding
      (TensorGate (Matrix.diagonal (fun x : Reg n =>
        (q1ComparisonValue b (q1ComputedMeanWord p x) : ℂ))) (1 : Matrix S S ℂ))
      (q1ComputedMeanSpectatorMatrix p S)
      (encodingFiber (ZeroStr (q1ComputedMeanAuxWires p)))
      (encodingFiber (ZeroStr (q1ComputedMeanAuxWires p))) 1 0 :=
  (Qatlib.Concepts.BlockEncoding.ProjectedUnitaryEncoding.toBlockEncoding (q1_computed_mean_spectator_encoding p S))

/-- Transport any source list; applying it to `reflectionAdjoint gs` retains
the actual paid inverse list rather than inserting a free inverse macro. -/
noncomputable def q1ComputedMeanSpectatorCircuit {n b : ℕ} (p : BooleanDAGWord n b)
    (S : Type*) [Fintype S] [DecidableEq S]
    (gs : List (ReflectionGate (q1ComputedMeanWires p))) :
    Circuit (Reg (q1ComputedMeanAuxWires p) × (Reg n × S)) :=
  relabelCircuit (q1ComputedMeanSpectatorEquiv p S)
    (LiftCircuitTo S (reflectionCompile gs))

private theorem run_lift_relabel_reflection {a : ℕ} {S H : Type*}
    [Fintype S] [DecidableEq S] [Fintype H] [DecidableEq H]
    (e : Reg a × S ≃ H) (gs : List (ReflectionGate a)) (ψ : Qatlib.Foundations.PureStateMath.QState H) :
    Run (1 : Matrix H H ℂ) (relabelCircuit e (LiftCircuitTo S (reflectionCompile gs))) ψ =
      ApplyGate (relabelGate e
        (TensorGate (reflectionProgramMatrix gs) (1 : Matrix S S ℂ))) ψ := by
  induction gs generalizing ψ with
  | nil => simp [reflectionCompile, reflectionProgramMatrix, relabelCircuit,
      tensorGate_one, Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one]
  | cons g gs ih =>
      simp only [reflectionCompile, List.map_cons, liftCircuitTo_gate,
        relabelCircuit_gate, run_gate]
      have hm : relabelGate e
          (TensorGate (reflectionProgramMatrix (g::gs)) (1 : Matrix S S ℂ)) =
          relabelGate e (TensorGate (reflectionProgramMatrix gs) (1 : Matrix S S ℂ)) *
          relabelGate e (TensorGate (reflectionGateMatrix g) (1 : Matrix S S ℂ)) := by
        rw [← Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul, tensorGate_mul, Matrix.one_mul]
        rfl
      rw [hm, applyGate_mul]
      exact ih _

/-- No product-state assumption: this is the actual Run on any joint state. -/
theorem q1_computed_mean_spectator_run {n b : ℕ} (p : BooleanDAGWord n b)
    (S : Type*) [Fintype S] [DecidableEq S]
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (q1ComputedMeanAuxWires p) × (Reg n × S))) :
    Run 1 (q1ComputedMeanSpectatorCircuit p S (q1ComputedMeanSteps p)) ψ =
      ApplyGate (q1ComputedMeanSpectatorMatrix p S) ψ :=
  run_lift_relabel_reflection (q1ComputedMeanSpectatorEquiv p S)
    (q1ComputedMeanSteps p) ψ

/-- The retained adjoint source list, rather than a new inverse matrix macro,
implements the adjoint of the same spectator-aware physical matrix. -/
theorem q1_computed_mean_spectator_adjoint_run {n b : ℕ} (p : BooleanDAGWord n b)
    (S : Type*) [Fintype S] [DecidableEq S]
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (q1ComputedMeanAuxWires p) × (Reg n × S))) :
    Run 1 (q1ComputedMeanSpectatorCircuit p S
      (reflectionAdjoint (q1ComputedMeanSteps p))) ψ =
      ApplyGate (q1ComputedMeanSpectatorMatrix p S)ᴴ ψ := by
  have hl := (q1_computed_mean_resources n b p).1
  have hrun := run_lift_relabel_reflection (q1ComputedMeanSpectatorEquiv p S)
    (reflectionAdjoint (q1ComputedMeanSteps p)) ψ
  rw [reflectionAdjoint_matrix _ hl] at hrun
  have hs : relabelGate (q1ComputedMeanSpectatorEquiv p S)
      (TensorGate (reflectionProgramMatrix (q1ComputedMeanSteps p))ᴴ (1 : Matrix S S ℂ)) =
      (q1ComputedMeanSpectatorMatrix p S)ᴴ := by
    have ht : TensorGate (reflectionProgramMatrix (q1ComputedMeanSteps p))ᴴ
        (1 : Matrix S S ℂ) =
        (TensorGate (reflectionProgramMatrix (q1ComputedMeanSteps p))
          (1 : Matrix S S ℂ))ᴴ := by
      simp [tensorGate_conjTranspose]
    rw [ht]
    rfl
  rw [hs] at hrun
  exact hrun

theorem q1_computed_mean_spectator_unitary_circuits {n b : ℕ}
    (p : BooleanDAGWord n b) (S : Type*) [Fintype S] [DecidableEq S] :
    IsUnitaryCircuit (q1ComputedMeanSpectatorCircuit p S (q1ComputedMeanSteps p)) ∧
      IsUnitaryCircuit (q1ComputedMeanSpectatorCircuit p S
        (reflectionAdjoint (q1ComputedMeanSteps p))) := by
  have hl := (q1_computed_mean_resources n b p).1
  constructor
  · exact (relabelCircuit_legality_resources (q1ComputedMeanSpectatorEquiv p S) _).1.mpr
      (isUnitaryCircuit_liftCircuitTo
        (local_reflection_gate_support_unitarity_counts _ _ hl).1)
  · exact (relabelCircuit_legality_resources (q1ComputedMeanSpectatorEquiv p S) _).1.mpr
      (isUnitaryCircuit_liftCircuitTo
        (local_reflection_gate_support_unitarity_counts _ _
          (reflectionAdjoint_legal _ hl)).1)

theorem q1_computed_mean_spectator_list_counts {n b : ℕ} (p : BooleanDAGWord n b)
    (S : Type*) [Fintype S] [DecidableEq S]
    (gs : List (ReflectionGate (q1ComputedMeanWires p))) :
    QueryCount (q1ComputedMeanSpectatorCircuit p S gs) = 0 ∧
      GateCount (q1ComputedMeanSpectatorCircuit p S gs) = gs.length := by
  have hr := relabelCircuit_legality_resources (q1ComputedMeanSpectatorEquiv p S)
    (LiftCircuitTo S (reflectionCompile gs))
  constructor
  · exact hr.2.1.trans ((queryCount_liftCircuitTo S _).trans
      (queryCount_reflectionCompile gs))
  · exact hr.2.2.1.trans ((gateCount_liftCircuitTo S _).trans
      (gateCount_reflectionCompile gs))

/-- The forward and inverse use the same retained source program and each
pay its complete gate list. This theorem does not synthesize controlled access. -/
theorem q1_computed_mean_spectator_paid_counts {n b : ℕ} (p : BooleanDAGWord n b)
    (S : Type*) [Fintype S] [DecidableEq S] :
    QueryCount (q1ComputedMeanSpectatorCircuit p S (q1ComputedMeanSteps p)) = 0 ∧
      GateCount (q1ComputedMeanSpectatorCircuit p S (q1ComputedMeanSteps p)) =
        (q1ComputedMeanSteps p).length ∧
      QueryCount (q1ComputedMeanSpectatorCircuit p S
        (reflectionAdjoint (q1ComputedMeanSteps p))) = 0 ∧
      GateCount (q1ComputedMeanSpectatorCircuit p S
        (reflectionAdjoint (q1ComputedMeanSteps p))) = (q1ComputedMeanSteps p).length ∧
      (q1ComputedMeanSteps p).length ≤ 60*p.nodes+16*b^2+30*b+1 := by
  have hf := q1_computed_mean_spectator_list_counts p S (q1ComputedMeanSteps p)
  have hb := q1_computed_mean_spectator_list_counts p S
    (reflectionAdjoint (q1ComputedMeanSteps p))
  obtain ⟨_, _, hbound, _, _, _⟩ := q1_computed_mean_resources n b p
  exact ⟨hf.1, hf.2, hb.1, hb.2.trans (reflectionAdjoint_length _), hbound⟩

end QuantumAlgorithmResearch.RitzQuantumAccess
