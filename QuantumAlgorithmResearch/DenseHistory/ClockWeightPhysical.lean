import QuantumAlgorithmResearch.DenseHistory.ClockWeightFiber
import QuantumAlgorithmResearch.DenseHistory.ClockComputedWeight
import Qatlib.Concepts.BlockEncoding.LinearCombination
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContext
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.ReferenceError.MixturePaths
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
The standard clock-weight fiber is implemented by an actual
1q/CNOT list on `W+s` physical wires. Spectator bits may have any value.

The source list is mapped by a physical wire injection before compilation.
The complete matrix equality below is derived from arbitrary-background
wire-context semantics, not from preservation of matrix-macro counts.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Qatlib Matrix
open scoped Classical BigOperators

set_option autoImplicit false

private noncomputable def prefixBackground (a s : ℕ) (y : Reg s) : Reg (a+s) :=
  (regAppendEquiv a s).symm (ZeroStr a,y)

/-- Prefix wire context with an arbitrary spectator value is literal register
concatenation. The spectator is not assumed to be zero. -/
private theorem prefix_context_join (a s : ℕ) (x : Reg a) (y : Reg s) :
    wireContextExtend (knownPrefixWires a s) (prefixBackground a s y) x =
      (regAppendEquiv a s).symm (x,y) := by
  funext j
  by_cases hj : j.val < a
  · let i : Fin a := ⟨j.val,hj⟩
    have hi : knownPrefixWires a s i = j := Fin.ext rfl
    rw [← hi, (wire_context_extend a (a+s) (knownPrefixWires a s)
      (prefixBackground a s y)).1 x i]
    have h := congrArg (fun z : Reg a × Reg s => z.1 i)
      ((regAppendEquiv a s).apply_symm_apply (x,y))
    exact h.symm
  · let k : Fin s := ⟨j.val-a,by have := j.isLt; omega⟩
    have hk : Fin.natAdd a k = j := by apply Fin.ext; dsimp [k]; omega
    have hout : ¬ ∃ i, knownPrefixWires a s i = j := by
      rintro ⟨i,hi⟩
      have he := congrArg Fin.val hi
      change i.val = j.val at he
      have := i.isLt
      omega
    rw [(wire_context_extend a (a+s) (knownPrefixWires a s)
      (prefixBackground a s y)).2.1 x j hout, ← hk]
    have h0 := congrArg (fun z : Reg a × Reg s => z.2 k)
      ((regAppendEquiv a s).apply_symm_apply (ZeroStr a,y))
    have hx := congrArg (fun z : Reg a × Reg s => z.2 k)
      ((regAppendEquiv a s).apply_symm_apply (x,y))
    exact h0.trans hx.symm

/-- Amplitudes of a context embedding in the split coordinates. -/
private theorem prefix_context_embed_apply (a s : ℕ) (y z : Reg s)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg a)) (x : Reg a) :
    wireContextEmbed (knownPrefixWires a s) (prefixBackground a s y) ψ
      ((regAppendEquiv a s).symm (x,z)) =
      ψ x * (if z=y then (1 : ℂ) else 0) := by
  have he (t : Reg a) :
      (regAppendEquiv a s).symm (x,z) = (regAppendEquiv a s).symm (t,y) ↔
        t=x ∧ z=y := by
    constructor
    · intro h
      have h' := (regAppendEquiv a s).symm.injective h
      exact ⟨(congrArg Prod.fst h').symm,congrArg Prod.snd h'⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  simp only [wireContextEmbed, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    prefix_context_join, Qatlib.Foundations.PureStateMath.Ket]
  simp_rw [he]
  by_cases hz : z=y
  · simp [hz, mul_ite]
  · simp [hz]

/-- Every matrix entry of the actual injected local list: the spectator sector
is exactly diagonal, including all nonzero spectator values. -/
private theorem prefix_program_entry (a s : ℕ) (gs : List (ReflectionGate a))
    (hgs : reflectionLegal gs) (x x' : Reg a) (y y' : Reg s) :
    reflectionProgramMatrix (gs.map (knownWireGateMap (knownPrefixWires a s)))
      ((regAppendEquiv a s).symm (x,y)) ((regAppendEquiv a s).symm (x',y')) =
      reflectionProgramMatrix gs x x' * (if y=y' then (1 : ℂ) else 0) := by
  have hrun := wire_context_program a (a+s) (knownPrefixWires a s)
    (prefixBackground a s y') gs hgs (Qatlib.Foundations.PureStateMath.Ket x')
  rw [wire_context_ket, prefix_context_join,
    run_reflectionCompile, run_reflectionCompile] at hrun
  have hv := congrFun hrun ((regAppendEquiv a s).symm (x,y))
  rw [prefix_context_embed_apply] at hv
  simpa only [ApplyGate, mulVec_ket_apply] using hv

/-- Full program matrix equality for a genuine physical prefix-wire map.
Unlike a generic relabel-count theorem, the left side compiles a list in the
original one-qubit/CNOT language on the larger physical register. -/
theorem q1_prefix_local_program_matrix (a s : ℕ) (gs : List (ReflectionGate a))
    (hgs : reflectionLegal gs) :
    relabelGate (regAppendEquiv a s)
      (reflectionProgramMatrix (gs.map (knownWireGateMap (knownPrefixWires a s)))) =
      TensorGate (reflectionProgramMatrix gs) (1 : Matrix (Reg s) (Reg s) ℂ) := by
  ext x y
  rcases x with ⟨x,t⟩
  rcases y with ⟨y,u⟩
  change reflectionProgramMatrix (gs.map (knownWireGateMap (knownPrefixWires a s)))
      ((regAppendEquiv a s).symm (x,t)) ((regAppendEquiv a s).symm (y,u)) =
    reflectionProgramMatrix gs x y * (1 : Matrix (Reg s) (Reg s) ℂ) t u
  simpa only [Matrix.one_apply] using prefix_program_entry a s gs hgs x y t u

/-- The actual physical program: every source gate only has its wire indices
injected into the low `W` wires; all `s` high spectator wires are untouched. -/
noncomputable def q1ComputedMeanPhysicalSteps {n b : ℕ}
    (p : BooleanDAGWord n b) (s : ℕ) :
    List (ReflectionGate (q1ComputedMeanWires p+s)) :=
  (q1ComputedMeanSteps p).map
    (knownWireGateMap (knownPrefixWires (q1ComputedMeanWires p) s))

/-- The exact one-qubit and CNOT arities are retained syntactically. -/
theorem q1_computed_mean_physical_gate_origin {n b : ℕ}
    (p : BooleanDAGWord n b) (s : ℕ)
    (g : ReflectionGate (q1ComputedMeanWires p+s))
    (hg : g ∈ q1ComputedMeanPhysicalSteps p s) :
    ∃ h ∈ q1ComputedMeanSteps p,
      match h with
      | .inl (t,U) => g = .inl
          (knownPrefixWires (q1ComputedMeanWires p) s t,U)
      | .inr (c,t) => g = .inr
          (knownPrefixWires (q1ComputedMeanWires p) s c,
           knownPrefixWires (q1ComputedMeanWires p) s t) := by
  obtain ⟨h,hh,he⟩ := List.mem_map.mp hg
  refine ⟨h,hh,?_⟩
  rcases h with ⟨t,U⟩ | ⟨c,t⟩ <;> exact he.symm

/-- Logical grouping of the physical register, never an executed SWAP circuit. -/
def q1ComputedMeanPhysicalToFiber {n b : ℕ} (p : BooleanDAGWord n b) (s : ℕ) :
    Reg (q1ComputedMeanWires p+s) ≃
      Reg (q1ComputedMeanAuxWires p) × (Reg n × Reg s) :=
  (regAppendEquiv (q1ComputedMeanWires p) s).trans
    (q1ComputedMeanSpectatorEquiv p (Reg s))

/-- The standard zero coefficient-ancilla sector is the actual raw-input
physical sector, with completely unrestricted spectator bits. -/
theorem q1_computed_mean_physical_fiber_input {n b : ℕ}
    (p : BooleanDAGWord n b) (s : ℕ) (x : Reg n) (y : Reg s) :
    (q1ComputedMeanPhysicalToFiber p s).symm
      (ZeroStr (q1ComputedMeanAuxWires p),(x,y)) =
      (regAppendEquiv (q1ComputedMeanWires p) s).symm (q1ComputedMeanInput p x,y) := by
  change (regAppendEquiv (q1ComputedMeanWires p) s).symm
    ((q1ComputedMeanSplit p).symm (ZeroStr (q1ComputedMeanAuxWires p),x),y) = _
  rw [q1_computed_mean_split_symm_zero]

/-- Matrix of the actual physical local list, displayed in standard-fiber coordinates. -/
noncomputable def q1ComputedMeanPhysicalMatrix {n b : ℕ}
    (p : BooleanDAGWord n b) (s : ℕ) :
    Matrix (Reg (q1ComputedMeanAuxWires p) × (Reg n × Reg s))
      (Reg (q1ComputedMeanAuxWires p) × (Reg n × Reg s)) ℂ :=
  relabelGate (q1ComputedMeanPhysicalToFiber p s)
    (reflectionProgramMatrix (q1ComputedMeanPhysicalSteps p s))

/-- The actual 1q/CNOT implementation has exactly the already identified
standard-fiber matrix, with no spectator-zero or frame-equality premise. -/
theorem q1_computed_mean_physical_matrix_eq {n b : ℕ}
    (p : BooleanDAGWord n b) (s : ℕ) :
    q1ComputedMeanPhysicalMatrix p s = q1ComputedMeanSpectatorMatrix p (Reg s) := by
  have hl := (q1_computed_mean_resources n b p).1
  change relabelGate
      ((regAppendEquiv (q1ComputedMeanWires p) s).trans
        (q1ComputedMeanSpectatorEquiv p (Reg s)))
      (reflectionProgramMatrix ((q1ComputedMeanSteps p).map
        (knownWireGateMap (knownPrefixWires (q1ComputedMeanWires p) s)))) =
    relabelGate (q1ComputedMeanSpectatorEquiv p (Reg s))
      (TensorGate (reflectionProgramMatrix (q1ComputedMeanSteps p))
        (1 : Matrix (Reg s) (Reg s) ℂ))
  rw [← relabelGate_trans, q1_prefix_local_program_matrix _ _ _ hl]

theorem q1_computed_mean_physical_fiber_corner {n b : ℕ}
    (p : BooleanDAGWord n b) (s : ℕ) :
    compress (encodingFiber (ZeroStr (q1ComputedMeanAuxWires p)))
      (q1ComputedMeanPhysicalMatrix p s)
      (encodingFiber (ZeroStr (q1ComputedMeanAuxWires p))) =
      TensorGate (Matrix.diagonal (fun x : Reg n =>
        (q1ComparisonValue b (q1ComputedMeanWord p x) : ℂ)))
        (1 : Matrix (Reg s) (Reg s) ℂ) := by
  rw [q1_computed_mean_physical_matrix_eq]
  exact q1_computed_mean_spectator_corner p (Reg s)

theorem q1_computed_mean_physical_blockEncoding {n b : ℕ}
    (p : BooleanDAGWord n b) (s : ℕ) :
    BlockEncoding
      (TensorGate (Matrix.diagonal (fun x : Reg n =>
        (q1ComparisonValue b (q1ComputedMeanWord p x) : ℂ)))
        (1 : Matrix (Reg s) (Reg s) ℂ))
      (q1ComputedMeanPhysicalMatrix p s)
      (encodingFiber (ZeroStr (q1ComputedMeanAuxWires p)))
      (encodingFiber (ZeroStr (q1ComputedMeanAuxWires p))) 1 0 := by
  rw [q1_computed_mean_physical_matrix_eq]
  exact q1_computed_mean_spectator_blockEncoding p (Reg s)

/-- Legality is in the physical elementary language, not just unitarity of
arbitrary reindexed matrix macros. -/
theorem q1_computed_mean_physical_legal {n b : ℕ}
    (p : BooleanDAGWord n b) (s : ℕ) :
    reflectionLegal (q1ComputedMeanPhysicalSteps p s) :=
  knownWireMapList_legal _ _ (q1_computed_mean_resources n b p).1

/-- Actual Run on any state of the physical register, including states
entangling the input, coefficient ancilla and every spectator wire. -/
theorem q1_computed_mean_physical_run {n b : ℕ}
    (p : BooleanDAGWord n b) (s : ℕ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (q1ComputedMeanWires p+s))) :
    Run 1 (reflectionCompile (q1ComputedMeanPhysicalSteps p s)) ψ =
      ApplyGate (reflectionProgramMatrix (q1ComputedMeanPhysicalSteps p s)) ψ :=
  run_reflectionCompile _ ψ

/-- The same physical local circuit, displayed in fiber coordinates, actually
runs the previously identified spectator matrix on any joint state. -/
theorem q1_computed_mean_physical_fiber_run {n b : ℕ}
    (p : BooleanDAGWord n b) (s : ℕ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (q1ComputedMeanAuxWires p) × (Reg n × Reg s))) :
    Run 1 (relabelCircuit (q1ComputedMeanPhysicalToFiber p s)
      (reflectionCompile (q1ComputedMeanPhysicalSteps p s))) ψ =
      ApplyGate (q1ComputedMeanSpectatorMatrix p (Reg s)) ψ := by
  let e := q1ComputedMeanPhysicalToFiber p s
  have hrun := (run_relabelCircuit_readout e 1
    (reflectionCompile (q1ComputedMeanPhysicalSteps p s))
    (relabelState e.symm ψ) ∅).1
  rw [Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one, run_reflectionCompile,
    ← applyGate_relabelGate] at hrun
  have hs : relabelState e (relabelState e.symm ψ) = ψ := by
    simpa only [Equiv.symm_symm] using relabelState_relabelState e.symm ψ
  rw [hs] at hrun
  change Run 1 (relabelCircuit (q1ComputedMeanPhysicalToFiber p s)
      (reflectionCompile (q1ComputedMeanPhysicalSteps p s))) ψ =
    ApplyGate (q1ComputedMeanPhysicalMatrix p s) ψ at hrun
  rw [q1_computed_mean_physical_matrix_eq] at hrun
  exact hrun

/-- The inverse is the actual reversed and adjointed physical 1q/CNOT list. -/
theorem q1_computed_mean_physical_adjoint_run {n b : ℕ}
    (p : BooleanDAGWord n b) (s : ℕ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (q1ComputedMeanWires p+s))) :
    Run 1 (reflectionCompile (reflectionAdjoint (q1ComputedMeanPhysicalSteps p s))) ψ =
      ApplyGate (reflectionProgramMatrix (q1ComputedMeanPhysicalSteps p s))ᴴ ψ := by
  rw [run_reflectionCompile, reflectionAdjoint_matrix _
    (q1_computed_mean_physical_legal p s)]

/-- Same actual source length, same physical arity, both directions paid.
The one-qubit matrices are those of the source compiler; this theorem alone
does not identify or synthesize a fixed discrete gate alphabet. -/
theorem q1_computed_mean_physical_paid_resources {n b : ℕ}
    (p : BooleanDAGWord n b) (s : ℕ) :
    reflectionLegal (q1ComputedMeanPhysicalSteps p s) ∧
      reflectionLegal (reflectionAdjoint (q1ComputedMeanPhysicalSteps p s)) ∧
      (q1ComputedMeanPhysicalSteps p s).length = (q1ComputedMeanSteps p).length ∧
      QueryCount (reflectionCompile (q1ComputedMeanPhysicalSteps p s)) = 0 ∧
      GateCount (reflectionCompile (q1ComputedMeanPhysicalSteps p s)) =
        (q1ComputedMeanSteps p).length ∧
      QueryCount (reflectionCompile (reflectionAdjoint (q1ComputedMeanPhysicalSteps p s))) = 0 ∧
      GateCount (reflectionCompile (reflectionAdjoint (q1ComputedMeanPhysicalSteps p s))) =
        (q1ComputedMeanSteps p).length ∧
      (q1ComputedMeanSteps p).length ≤ 60*p.nodes+16*b^2+30*b+1 := by
  have hl := q1_computed_mean_physical_legal p s
  have hlen : (q1ComputedMeanPhysicalSteps p s).length = (q1ComputedMeanSteps p).length := by
    simp [q1ComputedMeanPhysicalSteps]
  obtain ⟨_, _, hb, _, _, _⟩ := q1_computed_mean_resources n b p
  refine ⟨hl, reflectionAdjoint_legal _ hl, hlen,
    queryCount_reflectionCompile _, ?_, queryCount_reflectionCompile _, ?_, hb⟩
  · rw [gateCount_reflectionCompile, hlen]
  · rw [gateCount_reflectionCompile, reflectionAdjoint_length, hlen]

end QuantumAlgorithmResearch.RitzQuantumAccess

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock

open Qatlib Matrix QuantumAlgorithmResearch.RitzQuantumAccess

/-- Actual raw-clock weights in the standard independent-ancilla fiber, implemented
by the retained physical one-qubit/CNOT list on all source and spectator wires. -/
theorem clock_weight_physical_blockEncoding (n m d bits : ℕ) (hd : Odd d)
    (primitive : Bool) (s : ℕ) :
    let p := clockWeightProgram n m d bits primitive
    BlockEncoding
      (TensorGate (Matrix.diagonal (fun x : Reg n =>
        (thresholdWeight bits (rationalClockWeight n m d primitive x) : ℂ)))
        (1 : Matrix (Reg s) (Reg s) ℂ))
      (q1ComputedMeanPhysicalMatrix p s)
      (encodingFiber (ZeroStr (q1ComputedMeanAuxWires p)))
      (encodingFiber (ZeroStr (q1ComputedMeanAuxWires p))) 1 0 := by
  dsimp only
  have he := clock_weight_corner n m d bits hd primitive
  dsimp only at he
  rw [q1_computed_mean_corner] at he
  simpa only [he] using
    (q1_computed_mean_physical_blockEncoding (clockWeightProgram n m d bits primitive) s)

end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock
