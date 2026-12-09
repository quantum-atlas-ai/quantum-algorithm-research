import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonTreeOverlap
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonPairDistance
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveQuery.RawProcess
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! # Full-record distance and actual event bounds

The same structural pairs are summed before any record is discarded. Physical
completeness gives each marginal mass one; the event reads only the original
acceptance bit and observed history. No alignment or output law is assumed.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical
variable {N n d : ℕ}

/-- The squared distance of the complete aligned record states. -/
theorem poisson_actual_record_distance (rho : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1)
    (select : Fin d → Option (Fin n)) (P : ObservedCircuit (Fin d))
    (hP : observedWellFormed P) (hcap : observedQueryBudget P ≤ N+1)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi) :
    let A := poissonSelectedClock select (poissonClock N (-rho))
    let B := poissonSelectedClock select (poissonClock N rho)
    let L := liftObservedEnvironment (E := Fin n → Fin (N+2)) P
    let xi := TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2))))
    ((observedPairedTraces A B L xi xi).map
      (fun t => branchMass (t.1.state-t.2.state))).sum ≤
      4*rho^2 * (Real.sqrt (expectedObservedQueries A L xi) *
        Real.sqrt (expectedObservedQueries B L xi)) := by
  let A := poissonSelectedClock select (poissonClock N (-rho))
  let B := poissonSelectedClock select (poissonClock N rho)
  let L := liftObservedEnvironment (E := Fin n → Fin (N+2)) P
  let xi := TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2))))
  let ts := observedPairedTraces A B L xi xi
  have hL : observedWellFormed L := liftObservedEnvironment_wellFormed P hP
  have hxi : Qatlib.Foundations.PureStateMath.Normalized xi := normalized_tensorState hpsi (normalized_ket _)
  have hA := poisson_selected_clock_unitary select _
    (poissonClock_unitary N (-rho) (by rw [abs_neg, abs_of_nonneg h0]; exact h1))
  have hB := poisson_selected_clock_unitary select _
    (poissonClock_unitary N rho (by rw [abs_of_nonneg h0]; exact h1))
  have hl : (ts.map (fun t => branchMass t.1.state)).sum = 1 := by
    have h := congrArg (fun xs => (xs.map (fun t => branchMass t.state)).sum)
      (observedPairedTraces_left A B L xi xi)
    simp only [List.map_map, Function.comp_def] at h
    exact h.trans ((observedTraces_mass A hA L hL xi).trans (measureProb_univ hxi))
  have hr : (ts.map (fun t => branchMass t.2.state)).sum = 1 := by
    have h := congrArg (fun xs => (xs.map (fun t => branchMass t.state)).sum)
      (observedPairedTraces_right A B L xi xi)
    simp only [List.map_map, Function.comp_def] at h
    exact h.trans ((observedTraces_mass B hB L hL xi).trans (measureProb_univ hxi))
  have hov := poisson_actual_overlap_bound rho h0 h1 select P hP hcap psi
  change ‖(ts.map (fun t => Qatlib.Foundations.PureStateMath.Inner t.1.state t.2.state)).sum - Qatlib.Foundations.PureStateMath.Inner xi xi‖ ≤ _ at hov
  rw [(normalized_iff_inner_self xi).mp hxi] at hov
  have hre := Complex.re_le_norm (1-(ts.map (fun t => Qatlib.Foundations.PureStateMath.Inner t.1.state t.2.state)).sum)
  rw [norm_sub_rev] at hre
  simp only [Complex.sub_re, Complex.one_re] at hre
  change (ts.map (fun t => branchMass (t.1.state-t.2.state))).sum ≤ _
  rw [poisson_pair_distance_identity ts (fun t => t.1.state) (fun t => t.2.state), hl, hr]
  nlinarith [hre.trans hov]

/-- Every actual observed-history event is controlled by the same expected costs. -/
theorem poisson_actual_event_bound (rho : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1)
    (select : Fin d → Option (Fin n)) (P : ObservedCircuit (Fin d))
    (hP : observedWellFormed P) (hcap : observedQueryBudget P ≤ N+1)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (event : Bool → List (ℕ × ℕ) → Bool) :
    let A := poissonSelectedClock select (poissonClock N (-rho))
    let B := poissonSelectedClock select (poissonClock N rho)
    let L := liftObservedEnvironment (E := Fin n → Fin (N+2)) P
    let xi := TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2))))
    |observedEventMass A L xi (fun t => event t.accepted t.outcomes) -
      observedEventMass B L xi (fun t => event t.accepted t.outcomes)| ≤
      Real.sqrt (4*rho^2 * (Real.sqrt (expectedObservedQueries A L xi) *
        Real.sqrt (expectedObservedQueries B L xi))) := by
  let A := poissonSelectedClock select (poissonClock N (-rho))
  let B := poissonSelectedClock select (poissonClock N rho)
  let L := liftObservedEnvironment (E := Fin n → Fin (N+2)) P
  let xi := TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2))))
  let ts := observedPairedTraces A B L xi xi
  have hL : observedWellFormed L := liftObservedEnvironment_wellFormed P hP
  have hxi : Qatlib.Foundations.PureStateMath.Normalized xi := normalized_tensorState hpsi (normalized_ket _)
  have hA := poisson_selected_clock_unitary select _
    (poissonClock_unitary N (-rho) (by rw [abs_neg, abs_of_nonneg h0]; exact h1))
  have hB := poisson_selected_clock_unitary select _
    (poissonClock_unitary N rho (by rw [abs_of_nonneg h0]; exact h1))
  have hl : (ts.map (fun t => branchMass t.1.state)).sum = 1 := by
    have h := congrArg (fun xs => (xs.map (fun t => branchMass t.state)).sum)
      (observedPairedTraces_left A B L xi xi)
    simp only [List.map_map, Function.comp_def] at h
    exact h.trans ((observedTraces_mass A hA L hL xi).trans (measureProb_univ hxi))
  have hr : (ts.map (fun t => branchMass t.2.state)).sum = 1 := by
    have h := congrArg (fun xs => (xs.map (fun t => branchMass t.state)).sum)
      (observedPairedTraces_right A B L xi xi)
    simp only [List.map_map, Function.comp_def] at h
    exact h.trans ((observedTraces_mass B hB L hL xi).trans (measureProb_univ hxi))
  let pick := fun t : BranchTrace (Fin d × (Fin n → Fin (N+2))) ×
      BranchTrace (Fin d × (Fin n → Fin (N+2))) => event t.1.accepted t.1.outcomes
  have hel : observedEventMass A L xi (fun t => event t.accepted t.outcomes) =
      (ts.map (fun t => if pick t then branchMass t.1.state else 0)).sum := by
    rw [observedEventMass, ← observedPairedTraces_left A B L xi xi]
    simp only [List.map_map, Function.comp_def]
    rfl
  have her : observedEventMass B L xi (fun t => event t.accepted t.outcomes) =
      (ts.map (fun t => if pick t then branchMass t.2.state else 0)).sum := by
    rw [observedEventMass, ← observedPairedTraces_right A B L xi xi]
    simp only [List.map_map, Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    have hm := observedPairedTraces_metadata A B L xi xi t ht
    simp only [pick, hm.1, hm.2.2.2.2]
  change |observedEventMass A L xi _ - observedEventMass B L xi _| ≤ _
  rw [hel, her]
  exact (poisson_pair_event_distance ts (fun t => t.1.state) (fun t => t.2.state)
    pick hl hr).trans (Real.sqrt_le_sqrt
      (poisson_actual_record_distance rho h0 h1 select P hP hcap psi hpsi))

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
