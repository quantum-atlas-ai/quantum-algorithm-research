import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedPairedExecution
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonDefectBound
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonQuerySafety
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality

/-! # Actual finite-tree Poisson overlap

The structural pairing retains every original record. Node safety and node
mass are derived from the actual executions; neither alignment nor a desired
output law is supplied as a certificate. The cap controls no-wrap support,
whereas the error is charged to each world's own expected number of queries.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical

private theorem overlap_list_mono {α : Type*} (xs : List α) (f g : α → ℝ)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private theorem overlap_list_norm {α : Type*} (xs : List α) (f : α → ℂ) :
    ‖(xs.map f).sum‖ ≤ (xs.map (fun x => ‖f x‖)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simpa only [List.map_cons, List.sum_cons] using
      (norm_add_le (f x) (xs.map f).sum).trans (add_le_add (le_refl _) ih)

variable {N n d : ℕ}

/-- Both members of every structural query pair are actual safe visits. -/
theorem poisson_paired_visits_safe (rho : ℝ)
    (select : Fin d → Option (Fin n)) (P : ObservedCircuit (Fin d))
    (hcap : observedQueryBudget P ≤ N+1) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2))) ×
      Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2))))
    (hv : v ∈ observedPairedVisits
      (poissonSelectedClock select (poissonClock N (-rho)))
      (poissonSelectedClock select (poissonClock N rho))
      (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
      (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2)))))
      (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2)))))) :
    PoissonNoWrap v.1 ∧ PoissonNoWrap v.2 := by
  have hl := List.mem_map_of_mem (f := Prod.fst) hv
  have hr := List.mem_map_of_mem (f := Prod.snd) hv
  rw [observedPairedVisits_left] at hl
  rw [observedPairedVisits_right] at hr
  obtain ⟨u,hu,heu⟩ := List.mem_map.mp hl
  obtain ⟨w,hw,hew⟩ := List.mem_map.mp hr
  constructor
  · rw [← heu]
    exact (poisson_actual_query_safety (-rho) select P hcap psi u hu).2.2
  · rw [← hew]
    exact (poisson_actual_query_safety rho select P hcap psi w hw).2.2

/-- The full adaptive overlap error is charged to both actual expected costs.
The arbitrary input need not be normalized. The syntactic cap is only for safety. -/
theorem poisson_actual_overlap_bound (rho : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1)
    (select : Fin d → Option (Fin n)) (P : ObservedCircuit (Fin d))
    (hP : observedWellFormed P) (hcap : observedQueryBudget P ≤ N+1)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) :
    let A := poissonSelectedClock select (poissonClock N (-rho))
    let B := poissonSelectedClock select (poissonClock N rho)
    let L := liftObservedEnvironment (E := Fin n → Fin (N+2)) P
    let xi := TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2))))
    ‖((observedPairedTraces A B L xi xi).map
      (fun t => Qatlib.Foundations.PureStateMath.Inner t.1.state t.2.state)).sum - Qatlib.Foundations.PureStateMath.Inner xi xi‖ ≤
      2*rho^2 * (Real.sqrt (expectedObservedQueries A L xi) *
        Real.sqrt (expectedObservedQueries B L xi)) := by
  let A := poissonSelectedClock select (poissonClock N (-rho))
  let B := poissonSelectedClock select (poissonClock N rho)
  let L := liftObservedEnvironment (E := Fin n → Fin (N+2)) P
  let xi := TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2))))
  let vs := observedPairedVisits A B L xi xi
  change ‖((observedPairedTraces A B L xi xi).map
    (fun t => Qatlib.Foundations.PureStateMath.Inner t.1.state t.2.state)).sum - Qatlib.Foundations.PureStateMath.Inner xi xi‖ ≤ _
  have hL : observedWellFormed L := liftObservedEnvironment_wellFormed P hP
  have ha : |(-rho)| ≤ 1 := by rw [abs_neg, abs_of_nonneg h0]; exact h1
  have hb : |rho| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1
  have hA := poisson_selected_clock_unitary select _ (poissonClock_unitary N (-rho) ha)
  have hB := poisson_selected_clock_unitary select _ (poissonClock_unitary N rho hb)
  have hml : (vs.map (fun v => branchMass v.1)).sum =
      expectedObservedQueries A L xi := by
    have h := congrArg (fun xs => (xs.map branchMass).sum)
      (observedPairedVisits_left A B L xi xi)
    simp only [List.map_map, Function.comp_def] at h
    exact h.trans (observedQueryVisits_mass A hA L hL xi)
  have hmr : (vs.map (fun v => branchMass v.2)).sum =
      expectedObservedQueries B L xi := by
    have h := congrArg (fun xs => (xs.map branchMass).sum)
      (observedPairedVisits_right A B L xi xi)
    simp only [List.map_map, Function.comp_def] at h
    exact h.trans (observedQueryVisits_mass B hB L hL xi)
  let f := fun v : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2))) ×
      Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2))) =>
    Qatlib.Foundations.PureStateMath.Inner (ApplyGate A v.1) (ApplyGate B v.2) - Qatlib.Foundations.PureStateMath.Inner v.1 v.2
  let g := fun v : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2))) ×
      Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2))) =>
    Real.sqrt (branchMass v.1) * Real.sqrt (branchMass v.2)
  have hlocal : ∀ v ∈ vs, ‖f v‖ ≤ 2*rho^2 * g v := by
    intro v hv
    have hs := poisson_paired_visits_safe rho select P hcap psi v hv
    exact poisson_selected_safe_defect_norm rho h0 h1 select v.1 v.2 hs.1 hs.2
  rw [observed_paired_inner_telescope A B L hL xi xi, add_sub_cancel_left]
  calc
    ‖(vs.map f).sum‖ ≤ (vs.map (fun v => ‖f v‖)).sum := overlap_list_norm vs f
    _ ≤ (vs.map (fun v => 2*rho^2*g v)).sum :=
      overlap_list_mono vs _ _ hlocal
    _ = 2*rho^2 * (vs.map g).sum := List.sum_map_mul_left vs g (2*rho^2)
    _ ≤ 2*rho^2 * (Real.sqrt ((vs.map (fun v => branchMass v.1)).sum) *
        Real.sqrt ((vs.map (fun v => branchMass v.2)).sum)) :=
      mul_le_mul_of_nonneg_left (poisson_pair_mass_cauchy vs) (by positivity)
    _ = _ := by rw [hml, hmr]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
