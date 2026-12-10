import QuantumAlgorithmResearch.CouplingWarmStart.FiniteBooleanWords
import QuantumAlgorithmResearch.CouplingWarmStart.HardCoreAnd
import QuantumAlgorithmResearch.CouplingWarmStart.FiniteWordAlgebra
import QuantumAlgorithmResearch.CouplingWarmStart.HardCorePhysical
import Qatlib.Concepts.MixedInstrument.Contraction.ChannelHelpers
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelHelpers
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# Actual finite gate words for the coherent hard-core update

The syntax generator emits only H/X/T/T-adjoint/CNOT tags and natural addresses.
No arbitrary matrix, chosen compiler, measured free/blocked flag or state table
is an execution input. The clean work is restored by the actual paid inverse.
Environment preparation and classical address-generation time are separate
from the elementary unitary gate count proved here.
-/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {n : ℕ}

/-- Actual structural tag generator for the forward neighborhood computation. -/
def hcComputeFiniteWord (L : List (Fin n)) : List FiniteGateCode :=
  finiteBooleanDAGComputeWord (hcAndDAG L)

/-- Exact seventeen-tag controlled swap, after the flag has been computed. -/
def hcMiddleFiniteWord (v : Fin n) (L : List (Fin n)) : List FiniteGateCode :=
  finiteFredkinWord (hcGateFlagWire L).val (hcGateDataWire L v).val (hcGateEnvWire L).val

/-- The actual update word is computable and independent of graph proofs or q. -/
def hcSwapFiniteWord (v : Fin n) (L : List (Fin n)) : List FiniteGateCode :=
  hcComputeFiniteWord L ++ hcMiddleFiniteWord v L ++ finiteWordAdjoint (hcComputeFiniteWord L)

private theorem hcGate_wires_distinct (v : Fin n) (L : List (Fin n)) :
    hcGateFlagWire L ≠ hcGateDataWire L v ∧
    hcGateFlagWire L ≠ hcGateEnvWire L ∧ hcGateDataWire L v ≠ hcGateEnvWire L := by
  exact ⟨hcGateFlagWire_ne_data L v, hcGateFlagWire_ne_env L, hcGateDataWire_ne_env L v⟩

/-- Canonical wire grouping for discarding environment and clean workspace.
This is an explicit parse of the existing wires, not an executed rank oracle. -/
def hcGateSplit (L : List (Fin n)) :
    Reg (hcGateWidth n L.length) ≃ (Reg n × Fin 2) × Reg (2*L.length+1) :=
  (regAppendEquiv (n+1) (2*L.length+1)).trans
    (Equiv.prodCongr ((regSuccEquiv n).trans
      (Equiv.prodCongr (Equiv.refl (Reg n)) boolEquivFin2)) (Equiv.refl _))

theorem hcGateSplit_input (L : List (Fin n)) (z : Reg n × Fin 2) :
    hcGateSplit L (hcGateInput L z) = (z, ZeroStr (2*L.length+1)) := by
  apply Prod.ext
  · apply Prod.ext
    · funext i
      change hcGateInput L z (hcGateDataWire L i) = z.1 i
      exact hcGateInput_data L z i
    · change boolEquivFin2 (hcGateInput L z (hcGateEnvWire L)) = z.2
      rw [hcGateInput_env, Equiv.apply_symm_apply]
  · funext i
    change hcGateInput L z (Fin.natAdd (n+1) i) = false
    have hi := i.isLt
    simp only [hcGateInput, booleanDAGInput, Fin.val_natAdd]
    rw [dif_neg (by omega), dif_pos (by omega)]

/-- Real clean-work frame. Its zero ancillas are an explicit initialization
requirement; this matrix is not counted as an elementary gate. -/
noncomputable def hcGateFrame (L : List (Fin n)) :
    Matrix (Reg (hcGateWidth n L.length)) (Reg n × Fin 2) ℂ :=
  (1 : Matrix (Reg (hcGateWidth n L.length)) (Reg (hcGateWidth n L.length)) ℂ).submatrix id
    (hcGateInput L)

theorem hcGateInput_injective (L : List (Fin n)) : Function.Injective (hcGateInput L) := by
  intro z w h
  have he := congrArg (hcGateSplit L) h
  simpa only [hcGateSplit_input, Prod.mk.injEq, and_true] using he

theorem hcGateFrame_isometry (L : List (Fin n)) : (hcGateFrame L).Isometry :=
  Matrix.submatrix_one_id_right_isometry (hcGateInput_injective L)

@[simp] theorem hcGateFrame_apply (L : List (Fin n))
    (y : Reg (hcGateWidth n L.length)) (z : Reg n × Fin 2) :
    hcGateFrame L y z = if y = hcGateInput L z then 1 else 0 := by
  simp [hcGateFrame, Matrix.one_apply]

/-- Discard the final environment and all workspace, without postselection. -/
noncomputable def hcGateDiscard (L : List (Fin n))
    (A : Matrix (Reg (hcGateWidth n L.length)) (Reg (hcGateWidth n L.length)) ℂ) :
    Matrix (Reg n) (Reg n) ℂ :=
  Qatlib.Concepts.TensorRegisters.RegisterModel.partitionReduce
    ((hcGateSplit L).trans (Equiv.prodAssoc (Reg n) (Fin 2) (Reg (2*L.length+1)))) A

theorem hcComputeFiniteWord_legal (L : List (Fin n)) :
    finiteWordLegal (hcGateWidth n L.length) (hcComputeFiniteWord L) = true :=
  finiteBooleanDAGComputeWord_legal (hcAndDAG L) (by simp [hcGateWidth])

theorem hcComputeFiniteWord_length (L : List (Fin n)) :
    (hcComputeFiniteWord L).length = 1+17*L.length := by
  rw [hcComputeFiniteWord, finiteBooleanDAGComputeWord_length_eq (hcAndDAG L)
    (show (n+1)+(2*L.length+1) ≤ hcGateWidth n L.length by simp [hcGateWidth])]
  exact hcAnd_compute_length L

theorem hcMiddleFiniteWord_legal (v : Fin n) (L : List (Fin n)) :
    finiteWordLegal (hcGateWidth n L.length) (hcMiddleFiniteWord v L) = true :=
  finiteFredkinWord_legal _ _ _ (hcGate_wires_distinct v L).1
    (hcGate_wires_distinct v L).2.1 (hcGate_wires_distinct v L).2.2

theorem hcSwapFiniteWord_legal (v : Fin n) (L : List (Fin n)) :
    finiteWordLegal (hcGateWidth n L.length) (hcSwapFiniteWord v L) = true := by
  have hadj := (finite_gate_word_paid_adjoint_semantics (hcGateWidth n L.length)
    (hcComputeFiniteWord L) (fun _ => 0) (hcComputeFiniteWord_legal L)).1
  simp only [hcSwapFiniteWord, hcFiniteWordLegal_append, hcComputeFiniteWord_legal,
    hcMiddleFiniteWord_legal, hadj, Bool.true_and]

/-- Matrix order of the actual generated instructions, on the entire physical
register. The inverse is the full paid code list, not an inverse oracle. -/
theorem hcSwapFiniteWord_matrix (v : Fin n) (L : List (Fin n)) :
    finiteCodeWordMatrix (hcGateWidth n L.length) (hcSwapFiniteWord v L) =
      (finiteCodeWordMatrix (hcGateWidth n L.length) (hcComputeFiniteWord L))ᴴ *
        finiteCodeWordMatrix (hcGateWidth n L.length) (hcMiddleFiniteWord v L) *
        finiteCodeWordMatrix (hcGateWidth n L.length) (hcComputeFiniteWord L) := by
  simp only [hcSwapFiniteWord, hcWordMatrix_append,
    hcWordMatrix_adjoint _ _ (hcComputeFiniteWord_legal L), Matrix.mul_assoc]

theorem hcSwapFiniteWord_length (v : Fin n) (L : List (Fin n)) :
    (hcSwapFiniteWord v L).length = 19+34*L.length := by
  simp only [hcSwapFiniteWord, List.length_append, hcMiddleFiniteWord, finiteFredkinWord_length,
    finiteWordAdjoint, List.length_map, List.length_reverse, hcComputeFiniteWord_length]
  omega

/-- The elementary-gate count includes the entire inverse computation. -/
theorem hcSwapFiniteWord_counts (v : Fin n) (L : List (Fin n)) :
    QueryCount (finiteCodeCircuit (hcGateWidth n L.length) (hcSwapFiniteWord v L)) = 0 ∧
    GateCount (finiteCodeCircuit (hcGateWidth n L.length) (hcSwapFiniteWord v L)) = 19+34*L.length := by
  rw [(finiteCodeCircuit_counts _ _).1, (finiteCodeCircuit_counts _ _).2, hcSwapFiniteWord_length]
  exact ⟨rfl,rfl⟩

theorem hcSwapFiniteWord_degree_count (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (L : List (Fin n)) (hmem : ∀ u, u ∈ L ↔ G.Adj v u) (hnd : L.Nodup) :
    (hcSwapFiniteWord v L).length = 19+34*G.degree v := by
  rw [hcSwapFiniteWord_length, hcNeighborList_length_eq_degree G v L hmem hnd]

theorem hcComputeFiniteWord_basis (L : List (Fin n)) (z : Reg n × Fin 2) :
    Run (1 : Matrix (Reg (hcGateWidth n L.length)) (Reg (hcGateWidth n L.length)) ℂ)
      (finiteCodeCircuit (hcGateWidth n L.length) (hcComputeFiniteWord L))
      (Qatlib.Foundations.PureStateMath.Ket (hcGateInput L z)) = Qatlib.Foundations.PureStateMath.Ket (hcGateComputed L z) := by
  rw [hcComputeFiniteWord, finiteBooleanDAGComputeWord_circuit (hcAndDAG L)
    (show (n+1)+(2*L.length+1) ≤ hcGateWidth n L.length by simp [hcGateWidth])]
  exact boolean_dag_compute_basis (hcAndDAG L) 0 (hcGateSource z) (ZeroStr 0)

theorem hcMiddleFiniteWord_basis (v : Fin n) (L : List (Fin n))
    (x : Reg (hcGateWidth n L.length)) :
    Run (1 : Matrix (Reg (hcGateWidth n L.length)) (Reg (hcGateWidth n L.length)) ℂ)
      (finiteCodeCircuit (hcGateWidth n L.length) (hcMiddleFiniteWord v L)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (hcMiddleFredkin L v x) := by
  exact finiteFredkinWord_basis _ _ _ (hcGate_wires_distinct v L).1
    (hcGate_wires_distinct v L).2.1 (hcGate_wires_distinct v L).2.2 x

/-- Every computational input, legal or illegal, executes the same controlled
swap and returns every workspace qubit to zero. No flag is measured. -/
theorem hcSwapFiniteWord_basis (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (L : List (Fin n)) (hmem : ∀ u, u ∈ L ↔ G.Adj v u) (z : Reg n × Fin 2) :
    Run (1 : Matrix (Reg (hcGateWidth n L.length)) (Reg (hcGateWidth n L.length)) ℂ)
      (finiteCodeCircuit (hcGateWidth n L.length) (hcSwapFiniteWord v L))
      (Qatlib.Foundations.PureStateMath.Ket (hcGateInput L z)) = Qatlib.Foundations.PureStateMath.Ket (hcGateInput L (hcFullSwapBasis G v z)) := by
  have hinv := (finite_gate_word_paid_adjoint_semantics (hcGateWidth n L.length)
    (hcComputeFiniteWord L) (Qatlib.Foundations.PureStateMath.Ket (hcGateInput L (hcFullSwapBasis G v z)))
    (hcComputeFiniteWord_legal L)).2.2.1
  simp only [finiteCodeCircuit, List.map_append, run_append] at hinv
  change Run 1 (finiteCodeCircuit (hcGateWidth n L.length) (finiteWordAdjoint (hcComputeFiniteWord L)))
    (Run 1 (finiteCodeCircuit (hcGateWidth n L.length) (hcComputeFiniteWord L))
      (Qatlib.Foundations.PureStateMath.Ket (hcGateInput L (hcFullSwapBasis G v z)))) = _ at hinv
  rw [hcComputeFiniteWord_basis] at hinv
  simp only [hcSwapFiniteWord, finiteCodeCircuit, List.map_append, run_append]
  change Run 1 (finiteCodeCircuit (hcGateWidth n L.length) (finiteWordAdjoint (hcComputeFiniteWord L)))
    (Run 1 (finiteCodeCircuit (hcGateWidth n L.length) (hcMiddleFiniteWord v L))
      (Run 1 (finiteCodeCircuit (hcGateWidth n L.length) (hcComputeFiniteWord L))
        (Qatlib.Foundations.PureStateMath.Ket (hcGateInput L z)))) = _
  rw [hcComputeFiniteWord_basis, hcMiddleFiniteWord_basis,
    hcMiddleFredkin_computed G v L hmem z]
  exact hinv

/-- Full coherent semantics of the actual finite word; basis inputs are only
a proof technique, not a restriction on the state or reference register. -/
theorem hcSwapFiniteWord_intertwine (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (L : List (Fin n)) (hmem : ∀ u, u ∈ L ↔ G.Adj v u) :
    finiteCodeWordMatrix (hcGateWidth n L.length) (hcSwapFiniteWord v L) * hcGateFrame L =
      hcGateFrame L * hcFullSwap G v := by
  ext y z
  have h := congrFun (hcSwapFiniteWord_basis G v L hmem z) y
  simpa [finite_phase_word_run, ApplyGate, Qatlib.Foundations.PureStateMath.Ket, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, hcGateFrame_apply, hcFullSwap, permMatrix, ite_mul, mul_ite] using h

private theorem hcGateFrame_split (L : List (Fin n)) (s : Reg n × Fin 2)
    (a : Reg (2*L.length+1)) (z : Reg n × Fin 2) :
    hcGateFrame L ((hcGateSplit L).symm (s,a)) z =
      if s = z ∧ a = ZeroStr (2*L.length+1) then 1 else 0 := by
  rw [hcGateFrame_apply]
  have he : (hcGateSplit L).symm (s,a) = hcGateInput L z ↔
      s = z ∧ a = ZeroStr (2*L.length+1) := by
    rw [Equiv.symm_apply_eq, hcGateSplit_input, Prod.mk.injEq]
  simp only [he]

private theorem hcGateFrame_conj_entry (L : List (Fin n))
    (M : Matrix (Reg n × Fin 2) (Reg n × Fin 2) ℂ)
    (s t : Reg n × Fin 2) (a b : Reg (2*L.length+1)) :
    (hcGateFrame L * M * (hcGateFrame L)ᴴ)
      ((hcGateSplit L).symm (s,a)) ((hcGateSplit L).symm (t,b)) =
      if a = ZeroStr (2*L.length+1) ∧ b = ZeroStr (2*L.length+1) then M s t else 0 := by
  by_cases ha : a = ZeroStr (2*L.length+1) <;>
    by_cases hb : b = ZeroStr (2*L.length+1) <;>
    simp [-hcGateFrame_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      hcGateFrame_split, ha, hb, ite_mul, mul_ite]

/-- This is the actual trace over all environment/work values. In particular,
it is not compression by K-adjoint or postselection on a zero-work outcome. -/
theorem hcGateDiscard_frame (L : List (Fin n))
    (M : Matrix (Reg n × Fin 2) (Reg n × Fin 2) ℂ) :
    hcGateDiscard L (hcGateFrame L * M * (hcGateFrame L)ᴴ) = Matrix.traceRight M := by
  ext x y
  change (∑ bw : Fin 2 × Reg (2*L.length+1),
    (hcGateFrame L * M * (hcGateFrame L)ᴴ)
      ((hcGateSplit L).symm ((x,bw.1),bw.2))
      ((hcGateSplit L).symm ((y,bw.1),bw.2))) = ∑ b : Fin 2, M (x,b) (y,b)
  simp only [Fintype.sum_prod_type, hcGateFrame_conj_entry, and_self]
  simp

/-- Ordinary CPTP discard of the environment and the entire work register. -/
noncomputable def hcGateDiscardChannel (L : List (Fin n)) :
    CPTPMap (Reg (hcGateWidth n L.length)) (Reg n) :=
  CPTPMap.compose CPTPMap.traceRight (CPTPMap.ofEquiv
    ((hcGateSplit L).trans (Equiv.prodAssoc (Reg n) (Fin 2) (Reg (2*L.length+1)))))

theorem hcGateDiscardChannel_apply (L : List (Fin n))
    (A : Matrix (Reg (hcGateWidth n L.length)) (Reg (hcGateWidth n L.length)) ℂ) :
    (hcGateDiscardChannel L).map A = hcGateDiscard L A := by
  change traceRightRegisterLM' (A.submatrix _ _) = _
  rw [traceRightRegisterLM'_apply]
  rfl

/-- The environment vector is an explicitly separate preparation input. Only
the clean coherent update is compiled by `hcSwapFiniteWord`. -/
noncomputable def hcWordDilation (v : Fin n) (L : List (Fin n)) (q : Fin 2 → ℂ) :
    Matrix (Reg (hcGateWidth n L.length)) (Reg n) ℂ :=
  finiteCodeWordMatrix (hcGateWidth n L.length) (hcSwapFiniteWord v L) *
    hcGateFrame L * hcFullPrepare (n := n) q

theorem hcWordDilation_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (L : List (Fin n)) (hmem : ∀ u, u ∈ L ↔ G.Adj v u) (q : Fin 2 → ℂ) :
    hcWordDilation v L q = hcGateFrame L * hcFullDilation G v q := by
  rw [hcWordDilation, hcSwapFiniteWord_intertwine G v L hmem, hcFullDilation, Matrix.mul_assoc]

/-- Matrix map obtained from the generated word and physical discard, not from
a source-map equality supplied as a certificate. -/
noncomputable def hcWordStep (v : Fin n) (L : List (Fin n)) (q : Fin 2 → ℂ) :
    MatrixMap (Reg n) (Reg n) ℂ :=
  (hcGateDiscardChannel L).toLinearMap.comp (MatrixMap.conj (hcWordDilation v L q))

theorem hcWordStep_apply (v : Fin n) (L : List (Fin n)) (q : Fin 2 → ℂ)
    (A : Matrix (Reg n) (Reg n) ℂ) :
    hcWordStep v L q A = hcGateDiscard L (hcWordDilation v L q * A * (hcWordDilation v L q)ᴴ) := by
  change (hcGateDiscardChannel L).map _ = _
  rw [hcGateDiscardChannel_apply]
  rfl

/-- The actual code/discard operation realizes the prescribed full-register
physical map on every complex operator, including illegal-sector coherences. -/
theorem hcWordStep_eq_full (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (L : List (Fin n)) (hmem : ∀ u, u ∈ L ↔ G.Adj v u) (q : Fin 2 → ℂ)
    (A : Matrix (Reg n) (Reg n) ℂ) : hcWordStep v L q A = hcFullStep G v q A := by
  rw [hcWordStep_apply, hcWordDilation_eq G v L hmem, Matrix.conjTranspose_mul]
  have he : (hcGateFrame L * hcFullDilation G v q) * A *
      ((hcFullDilation G v q)ᴴ * (hcGateFrame L)ᴴ) =
      hcGateFrame L * (hcFullDilation G v q * A * (hcFullDilation G v q)ᴴ) * (hcGateFrame L)ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [he, hcGateDiscard_frame, hcFullStep_apply]

theorem hcWordStep_cp (v : Fin n) (L : List (Fin n)) (q : Fin 2 → ℂ) :
    (hcWordStep v L q).IsCompletelyPositive :=
  (MatrixMap.conj_isCompletelyPositive _).comp (hcGateDiscardChannel L).cp

theorem hcWordStep_tp (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (L : List (Fin n)) (hmem : ∀ u, u ∈ L ↔ G.Adj v u)
    (q : Fin 2 → ℂ) (hq : Qatlib.Foundations.PureStateMath.Normalized q) : (hcWordStep v L q).IsTracePreserving := by
  intro A
  rw [hcWordStep_eq_full G v L hmem]
  exact hcFullStep_tp G v q hq A

noncomputable def hcWordChannel (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (L : List (Fin n)) (hmem : ∀ u, u ∈ L ↔ G.Adj v u)
    (q : Fin 2 → ℂ) (hq : Qatlib.Foundations.PureStateMath.Normalized q) : CPTPMap (Reg n) (Reg n) where
  toLinearMap := hcWordStep v L q
  cp := hcWordStep_cp v L q
  TP := hcWordStep_tp G v L hmem q hq

/-- Same original source, now with the coherent control implemented by actual
finite tags. The remaining preparation cost is the known two-amplitude q. -/
theorem hcWordStep_source {N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam)
    (v : Fin n) (L : List (Fin n)) (hmem : ∀ u, u ∈ L ↔ G.Adj v u) (A : Operator N) :
    hcWordStep v L (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment (hcFugacityProbability lam)) (hcEmbed G e A) =
      hcEmbed G e (couplingLift (hcGibbsCode G e lam) (hcSiteCoupling G e lam v) A) := by
  rw [hcWordStep_eq_full G v L hmem]
  exact hcFullStep_source G e lam hlam v A

/-- Uniform selection of the generated conditional words. The finite random
selector is still a separate controller obligation, not one quantum gate. -/
noncomputable def hcWordAverageMap (L : Fin n → List (Fin n)) (q : Fin 2 → ℂ) :
    MatrixMap (Reg n) (Reg n) ℂ := (1/(n : ℂ)) • ∑ v : Fin n, hcWordStep v (L v) q

theorem hcWordAverageMap_eq_full (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Fin n → List (Fin n)) (hmem : ∀ v u, u ∈ L v ↔ G.Adj v u) (q : Fin 2 → ℂ) :
    hcWordAverageMap L q = hcFullAverageMap G q := by
  unfold hcWordAverageMap hcFullAverageMap
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  apply LinearMap.ext
  intro A
  exact hcWordStep_eq_full G v (L v) (hmem v) q A

noncomputable def hcWordAverageChannel (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Fin n → List (Fin n)) (hmem : ∀ v u, u ∈ L v ↔ G.Adj v u)
    (q : Fin 2 → ℂ) (hq : Qatlib.Foundations.PureStateMath.Normalized q) (hn : 0 < n) : CPTPMap (Reg n) (Reg n) where
  toLinearMap := hcWordAverageMap L q
  cp := by rw [hcWordAverageMap_eq_full G L hmem]; exact hcFullAverageMap_cp G q
  TP := by rw [hcWordAverageMap_eq_full G L hmem]; exact hcFullAverageMap_tp G q hq hn

/-- Nominal channel whose coherent control is the actual generated word.
Its known two-amplitude environment and random vertex choice remain separately
charged preparation/controller stages. -/
noncomputable def hcCompiledPhysicalChannel (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Fin n → List (Fin n)) (hmem : ∀ v u, u ∈ L v ↔ G.Adj v u)
    (lam : ℝ) (hlam : 0 < lam) (hn : 0 < n) : CPTPMap (Reg n) (Reg n) :=
  hcWordAverageChannel G L hmem (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment (hcFugacityProbability lam))
    (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment_normalized _ (hcFugacityProbability_pos lam hlam).le
      (hcFugacityProbability_lt_one lam hlam).le) hn

theorem hcCompiledPhysicalChannel_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Fin n → List (Fin n)) (hmem : ∀ v u, u ∈ L v ↔ G.Adj v u)
    (lam : ℝ) (hlam : 0 < lam) (hn : 0 < n) :
    hcCompiledPhysicalChannel G L hmem lam hlam hn = hcPhysicalChannel G lam hlam hn := by
  apply CPTPMap.ext
  exact hcWordAverageMap_eq_full G L hmem _

/-- A worst-case bound for any actual sequence of selected vertices. The bill
is a sum of generated instruction lengths, not a supplied macro cost field. -/
theorem hcWord_coherent_budget {m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Fin n → List (Fin n)) (hmem : ∀ v u, u ∈ L v ↔ G.Adj v u)
    (hnd : ∀ v, (L v).Nodup) (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ) (select : Fin m → Fin n) :
    (∑ j : Fin m, (hcSwapFiniteWord (select j) (L (select j))).length) ≤ m*(19+34*Δ) := by
  calc
    _ = ∑ j : Fin m, (19+34*G.degree (select j)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact hcSwapFiniteWord_degree_count G (select j) (L (select j)) (hmem (select j)) (hnd (select j))
    _ ≤ ∑ _j : Fin m, (19+34*Δ) := by
      apply Finset.sum_le_sum
      intro j _
      have h := hdeg (select j)
      omega
    _ = m*(19+34*Δ) := by simp [Nat.mul_comm]

theorem hcWord_space_bound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (L : List (Fin n)) (hmem : ∀ u, u ∈ L ↔ G.Adj v u) (hnd : L.Nodup)
    (Δ : ℕ) (hdeg : G.degree v ≤ Δ) : hcGateWidth n L.length ≤ n+2*Δ+2 := by
  rw [hcNeighborList_length_eq_degree G v L hmem hnd]
  unfold hcGateWidth
  omega

/-- The existing paid endpoint now accepts errors against the generated-word
nominal channel. Environment and finite-random implementation errors must still
be supplied by their actual subsequent implementations. -/
theorem hcWord_implemented_at_budget {N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Fin n → List (Fin n)) (hmem : ∀ v u, u ∈ L v ↔ G.Adj v u)
    (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam)
    (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ) (hn : 0 < n)
    (hc : 0 < 1-(Δ : ℝ)*hcFugacityProbability lam) (ε : ℝ) (hε : 0 < ε)
    (S : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (hS : ∀ j, S j ∈ Matrix.colStochastic ℝ (Fin N))
    (U : ℕ → CPTPMap (Reg n) (Reg n)) (ρ : Matrix (Reg n) (Reg n) ℂ)
    (hρ : ρ.PosSemidef) (htrρ : Matrix.trace ρ = 1) (ηP ηT ηload : ℝ)
    (hclassicalStep : ∀ j < hcStageBudget n ((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ)) ε,
      ∀ y : Fin N, Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV (fun i => S j i y)
        (fun i => hcMarginal G e (hcFugacityProbability lam) i y) ≤ ηP)
    (hquantumStep : ∀ j < hcStageBudget n ((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ)) ε,
      ∀ X : Matrix (Reg n) (Reg n) ℂ, X.PosSemidef → Matrix.trace X = 1 →
        Matrix.traceNorm ((U j).map X - (hcCompiledPhysicalChannel G L hmem lam hlam hn).map X)/2 ≤ ηT)
    (hload : Matrix.traceNorm (ρ - hcEmbed G e (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal
      (classicalRun S (classicalPointMass (e.symm (hcEmpty G)))
        (hcStageBudget n ((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ)) ε))))/2 ≤ ηload) :
    let k := hcStageBudget n ((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ)) ε
    Matrix.traceNorm ((hcFullRun U k).map ρ - outerProduct (hcRegisterQsample G lam))/2 ≤
      ε/2+(k : ℝ)*ηP+(k : ℝ)*ηT+ηload := by
  apply hcPhysical_implemented_at_budget G e lam hlam Δ hdeg hn hc ε hε S hS U ρ hρ htrρ
    ηP ηT ηload hclassicalStep _ hload
  simpa only [hcCompiledPhysicalChannel_eq] using hquantumStep

end QuantumAlgorithmResearch.CouplingWarmStart
