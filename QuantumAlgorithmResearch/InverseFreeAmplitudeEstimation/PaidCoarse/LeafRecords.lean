import Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedInstrument
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! # Oracle-independent structural leaf records

Only the Kraus operator depends on the oracle. The ordered classical history
at a fixed structural leaf is the same for every oracle, including zero-mass
leaves. A decoder table can consequently be frozen using the identity oracle.
-/
set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PaidCoarse

open Matrix

variable {d : ℕ}

private theorem kraus_history_oracle_independent (U V : Operator d)
    (P : ObservedCircuit (Fin d)) :
    (observedKrausLeaves U P).map Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedKrausLeaf.outcomes =
      (observedKrausLeaves V P).map Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedKrausLeaf.outcomes := by
  induction P with
  | halt accepted => rfl
  | step s next ih =>
    cases s <;>
      simpa [observedKrausLeaves, List.map_map, Function.comp_def,
        Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedKrausLeaf.prepend] using ih
  | measure n label next ih =>
    simp only [observedKrausLeaves, List.map_flatten, List.map_ofFn, List.map_map,
      Function.comp_def, Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedKrausLeaf.prepend]
    congr 1
    apply congrArg List.ofFn
    funext o
    simpa only [List.map_map, Function.comp_def] using
      congrArg (List.map (fun h => [(n, o.val)] ++ h)) (ih o)
  | project Q onFalse onTrue ihFalse ihTrue =>
    simp only [observedKrausLeaves, List.map_append, List.map_map,
      Function.comp_def, Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedKrausLeaf.prepend]
    exact congrArg₂ (fun a b => a ++ b)
      (by simpa only [List.map_map, Function.comp_def] using
        congrArg (List.map (fun h => [(2, 0)] ++ h)) ihFalse)
      (by simpa only [List.map_map, Function.comp_def] using
        congrArg (List.map (fun h => [(2, 1)] ++ h)) ihTrue)

/-- Structural leaf history does not read the unknown oracle matrix. -/
theorem observed_leaf_history_oracle_independent (U V : Operator d)
    (P : ObservedCircuit (Fin d)) (i : Fin (observedLeafCount P)) :
    (observedLeaf U P i).outcomes = (observedLeaf V P i).outcomes := by
  have h := kraus_history_oracle_independent U V P
  rw [← observedLeaf_ofFn U P, ← observedLeaf_ofFn V P, List.map_ofFn, List.map_ofFn] at h
  exact congrFun (List.ofFn_injective h) i

/-- The history table is computed from known syntax, using a known identity. -/
noncomputable def leafRecord (P : ObservedCircuit (Fin d))
    (i : Fin (observedLeafCount P)) : List (ℕ × ℕ) :=
  (observedLeaf (1 : Operator d) P i).outcomes

/-- The frozen table agrees with the record of every actual oracle execution. -/
theorem observed_leaf_record (U : Operator d) (P : ObservedCircuit (Fin d))
    (i : Fin (observedLeafCount P)) : (observedLeaf U P i).outcomes = leafRecord P i :=
  observed_leaf_history_oracle_independent U 1 P i

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PaidCoarse
