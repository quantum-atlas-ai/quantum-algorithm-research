import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWPlannedSourceModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWParameterEndpoint
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWKernelSourceEndpoint
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

theorem rhw_scheduled_words_value (d k s : ℕ) (a : GaussianDyadicArray d) :
    rhwScheduledWords d k s (rhwDyadicCondition d a) a=
      ⟨rhwFixedPhaseWords (rhwFixedGuardedRun d k s a),
       (rhwKernelGuardedRun d k s a).charge,
       (rhwParameterSchedule d k s (rhwDyadicCondition d a)).charge⟩ := by
  simp only [rhwScheduledWords,rhw_parameter_schedule_value,rhw_kernel_loop_value,
    rhwFixedGuardedRun,rhwFixedRun,rhwKernelGuardedRun,rhwKernelRun,
    rhwDyadicGuard,rhwDyadicIterations,rhwFixedPrecision]

theorem rhw_planned_source_value (d b u s : ℕ) (w : Vector ℤ (d+1)) :
    (rhwPlannedSourceRun d b u s w).previous=rhwKernelSourceRun d b u s w := by
  simp only [rhwPlannedSourceRun,rhwKernelSourceRun,rhw_parameter_condition_value,
    rhw_scheduled_words_value,Vector.map_ofFn,Function.comp_def,
    rhwKernelGuardedRun,rhw_kernel_run_value,rhwFixedGuardedRun]

theorem rhw_planned_source_condition (d b u s : ℕ) (w : Vector ℤ (d+1)) :
    (rhwPlannedSourceRun d b u s w).condition=rhwParameterCondition d
      (rhwPlannedSourceRun d b u s w).previous.previous.projection.output := rfl

theorem rhw_planned_source_schedule (d b u s : ℕ) (w : Vector ℤ (d+1)) (j : Fin (d+1)) :
    (rhwPlannedSourceRun d b u s w).scheduleCharges[j.val]'(j.isLt)=
      (rhwParameterSchedule d j.val (rhwQSPBridgeTarget d (s+2))
        (rhwPlannedSourceRun d b u s w).condition.value).charge := by
  simp only [rhwPlannedSourceRun,Vector.getElem_map,Vector.getElem_ofFn]
  rfl

theorem rhw_parameter_shared_charge (d s : ℕ) (a : GaussianDyadicArray d) :
    (rhwParameterCondition d a).charge+
      (∑ j : Fin (d+1),(rhwParameterSchedule d j.val s (rhwParameterCondition d a).value).charge)≤
      rhwParameterSourceBudget d s a := by
  unfold rhwParameterSourceBudget
  refine Nat.add_le_add (rhw_parameter_condition_certificate d a).2.2.2 ?_
  apply Finset.sum_le_sum
  intro j _
  rw [rhw_parameter_condition_value]
  exact (rhw_parameter_schedule_certificate d j.val s (rhwDyadicCondition d a)).2.2.2.2

theorem rhw_planned_source_parameter_charge (d b u s : ℕ) (w : Vector ℤ (d+1)) :
    (rhwPlannedSourceRun d b u s w).parameterCharge≤
      rhwParameterSourceBudget d (rhwQSPBridgeTarget d (s+2))
        (rhwPlannedSourceRun d b u s w).previous.previous.projection.output := by
  let r := rhwPlannedSourceRun d b u s w
  change r.condition.charge+(∑ j : Fin (d+1),r.scheduleCharges[j.val])≤_
  have hs : (∑ j : Fin (d+1),r.scheduleCharges[j.val])=
      ∑ j : Fin (d+1),(rhwParameterSchedule d j.val (rhwQSPBridgeTarget d (s+2)) r.condition.value).charge := by
    exact Finset.sum_congr rfl (fun j _ => rhw_planned_source_schedule d b u s w j)
  rw [hs,rhw_planned_source_condition]
  exact rhw_parameter_shared_charge d _ _

theorem rhw_planned_source_kernel_charge (d b u s : ℕ) (w : Vector ℤ (d+1)) :
  let r := rhwPlannedSourceRun d b u s w
  let data := r.previous.previous.projection.output
  let g := rhwDyadicGuard d (rhwQSPBridgeTarget d (s+2)) data
  r.previous.kernelCharge≤∑ j : Fin (d+1),
    rhwKernelLoopBound d j.val g (rhwDyadicIterations d g data) data := by
  dsimp only
  rw [rhw_planned_source_value]
  change (∑ j : Fin (d+1),(rhwKernelSourceRun d b u s w).kernelCharges[j.val])≤_
  apply Finset.sum_le_sum
  intro j _
  rw [rhw_kernel_source_charge]
  exact (rhw_kernel_guarded_certificate d j.val _ _).2.1

theorem rhw_planned_closed_value (d b s : ℕ) (w : Vector ℤ (d+1)) :
    (rhwPlannedClosedRun d b s w).previous=rhwClosedSourceRun d b s w := by
  simp only [rhwPlannedClosedRun,rhwClosedSourceRun,rhw_planned_source_value,rhw_kernel_source_value]


theorem rhw_planned_closed_resources (d b s : ℕ) (w : Vector ℤ (d+1)) :
  let r := rhwPlannedClosedRun d b s w
  let q := rhwQSPBridgeTarget d ((s+1)+2)
  let data := r.planned.previous.previous.projection.output
  let g := rhwDyadicGuard d q data
  r.previous.previous=r.planned.previous.previous ∧
    r.planned.condition=rhwParameterCondition d data ∧
    r.planned.parameterCharge≤rhwParameterSourceBudget d q data ∧
    r.planned.parameterCharge+r.planned.previous.kernelCharge≤rhwParameterSourceBudget d q data+
      ∑ j : Fin (d+1),rhwKernelLoopBound d j.val g (rhwDyadicIterations d g data) data := by
  dsimp only [rhwPlannedClosedRun]
  generalize hv : s+1=v
  refine ⟨rfl,rhw_planned_source_condition d (b+v) v v (rhwClosedScaleWords v w),?_,?_⟩
  · exact rhw_planned_source_parameter_charge d (b+v) v v (rhwClosedScaleWords v w)
  · exact Nat.add_le_add (rhw_planned_source_parameter_charge d (b+v) v v (rhwClosedScaleWords v w))
      (rhw_planned_source_kernel_charge d (b+v) v v (rhwClosedScaleWords v w))

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
