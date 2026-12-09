import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelObserved
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanResultCellWrite
import Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedInstrument
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedRelabel
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! A typed standard addressed-wire measurement and its same-outcome native
write diagram. The actual observed program generates both leaves, including
the leaf reporting false. Here `accepted` stores the returned bit, not a
success or postselection filter. No native control handoff or address decoder
is implemented by these identities, and no quantum tape model is introduced. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanMeasurementPort
set_option autoImplicit false
open Turing
open Matrix
variable {N : ℕ}

/-- The original single-wire measurement, in the instrument's finite carrier.
Its terminal Bool is used solely as a report of that measurement outcome. -/
noncomputable def program (w : Fin N) : ObservedCircuit (Fin (2^N)) :=
  relabelObserved (bitVecEquiv N)
    (.measure 2 (FixedAngle.labelReadWire w) (fun o => .halt (decide (o≠0))))

theorem wellFormed (w : Fin N) : observedWellFormed (program w) := by
  simp [program,relabelObserved,observedWellFormed]

theorem leafCount (w : Fin N) : observedLeafCount (program w)=2 := by
  simp [program,relabelObserved,observedLeafCount]

/-- A structural leaf index, independent of the input state or its mass. -/
noncomputable def index (w : Fin N) (o : Fin 2) : Fin (observedLeafCount (program w)) :=
  Fin.cast (leafCount w).symm o
theorem index_val (w : Fin N) (o : Fin 2) : (index w o).val=o.val := rfl
theorem index_injective (w : Fin N) : Function.Injective (index w) := by
  intro a b h
  apply Fin.ext
  exact congrArg (fun i : Fin (observedLeafCount (program w)) => i.val) h
theorem index_surjective (w : Fin N) : Function.Surjective (index w) := by
  intro i
  refine ⟨Fin.cast (leafCount w) i,?_⟩
  apply Fin.ext
  rfl

noncomputable def leaf (w : Fin N) (o : Fin 2) : ObservedKrausLeaf (2^N) :=
  observedLeaf 1 (program w) (index w o)
noncomputable def projector (w : Fin N) (o : Fin 2) : Operator (2^N) :=
  Projector (Finset.univ.filter (fun i : Fin (2^N) =>
    FixedAngle.labelReadWire w ((bitVecEquiv N).symm i)=o))
noncomputable def instrument (w : Fin N) :
    Instrument (Fin (observedLeafCount (program w))) (2^N) (2^N) :=
  observedInstrument 1 (by simp) (program w) (wellFormed w)

private theorem leaf_eq (w : Fin N) (o : Fin 2) :
    leaf w o = ⟨projector w o,decide (o≠0),0,0,1,[(2,o.val)]⟩ := by
  fin_cases o <;>
    simp [leaf,observedLeaf,index,program,relabelObserved,observedKrausLeaves,
      Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedKrausLeaf.prepend,projector,List.ofFn_succ,List.get_eq_getElem]
  all_goals
    ext i j
    simp [Projector]

theorem leaf_operator (w : Fin N) (o : Fin 2) : (leaf w o).operator=projector w o := by
  rw [leaf_eq]
theorem leaf_accepted (w : Fin N) (o : Fin 2) : (leaf w o).accepted=decide (o≠0) := by
  rw [leaf_eq]
theorem leaf_outcomes (w : Fin N) (o : Fin 2) : (leaf w o).outcomes=[(2,o.val)] := by
  rw [leaf_eq]
theorem leaf_counts (w : Fin N) (o : Fin 2) :
    (leaf w o).queries=0 ∧ (leaf w o).gates=0 ∧ (leaf w o).measurements=1 := by
  simp [leaf_eq]

/-- Full branch maps agree, so within-fiber coherences are preserved.
This is not the coarsening of a full computational-basis measurement. -/
theorem branch_eq (w : Fin N) (o : Fin 2) :
    (instrument w).branch (index w o)=conjBranch (projector w o) := by
  change conjBranch (leaf w o).operator=conjBranch (projector w o)
  rw [leaf_operator]

/-- The same actual leaf report determines the entry of the single fixed
write table. This diagram charges one real write at the reserved head-zero
cell; transferring quantum control to that entry is still not implemented. -/
theorem run_write (w : Fin N) (o : Fin 2) (tail : Bits) :
    run RegisteredScanResultCellWrite.program 1
        ⟨RegisteredScanResultCellWrite.latched (leaf w o).accepted,
          Tape.mk₁ ((false::tail).map some)⟩ =
      some ⟨2,Tape.mk₁ ((decide (o≠0)::tail).map some)⟩ ∧
    offset RegisteredScanResultCellWrite.program
        ⟨RegisteredScanResultCellWrite.latched (leaf w o).accepted,
          Tape.mk₁ ((false::tail).map some)⟩ 1=0 ∧
    TM0.step RegisteredScanResultCellWrite.program
      ⟨2,Tape.mk₁ ((decide (o≠0)::tail).map some)⟩=none := by
  rw [leaf_accepted]
  exact RegisteredScanResultCellWrite.run_write tail (decide (o≠0))

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanMeasurementPort
