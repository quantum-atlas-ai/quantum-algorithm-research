import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonPhaseConcentration
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonAdaptiveEvent
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-! # The same produced finite priors are concentrated and hard to distinguish

The witnesses are selected once, before all algorithm and table parameters.
Concentration and the actual adaptive comparison use those identical witnesses.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical

/-- A prescribed sample-size condition gives the original 23/24 good mass. -/
theorem poisson_phase_good_mass {X : Type*} [Fintype X] [DecidableEq X]
    (p : FinDist X) (z : X → ℂ) (s : ℝ) (hz : ∀ j, ‖z j‖=1)
    (hs : (∑ j, (p.prob j:ℂ)*z j)=(s:ℂ))
    (n : ℕ) (hn : 0<n) (rho : ℝ) (hr : 0<rho)
    (hsize : 384 ≤ (n:ℝ)*rho^2) :
    (23/24:ℝ) ≤ p.probEvent
      (fun w : Fin n → X => ‖poissonPhaseMean z w-(s:ℂ)‖≤rho/4) := by
  have hc := poisson_phase_concentration p z s hz hs n hn (rho/4) (by positivity)
  have hd : 0 < (n:ℝ)*(rho/4)^2 := by positivity
  have hb : (1-s^2)/((n:ℝ)*(rho/4)^2) ≤ (1/24:ℝ) := by
    apply (div_le_iff₀ hd).2
    nlinarith [sq_nonneg s]
  linarith

/-- Joint source production: concentration does not reselect the hard priors. -/
theorem poisson_concentrated_adaptive_priors (N : ℕ) (rho : ℝ)
    (hr : 0<rho) (hr1 : rho≤1) :
    ∃ (pm : FinDist (Fin (N+2))) (zm : Fin (N+2) → ℂ)
      (pp : FinDist (Fin (N+2))) (zp : Fin (N+2) → ℂ),
      (∀ j, ‖zm j‖=1) ∧ (∀ j, ‖zp j‖=1) ∧
      (∀ n : ℕ, 0<n → 384≤(n:ℝ)*rho^2 →
        (23/24:ℝ)≤pm.probEvent
          (fun w : Fin n → Fin (N+2) => ‖poissonPhaseMean zm w-(-rho:ℂ)‖≤rho/4) ∧
        (23/24:ℝ)≤pp.probEvent
          (fun w : Fin n → Fin (N+2) => ‖poissonPhaseMean zp w-(rho:ℂ)‖≤rho/4)) ∧
      ∀ (n d : ℕ) (select : Fin d → Option (Fin n))
        (P : ObservedCircuit (Fin d)), observedWellFormed P →
        observedQueryBudget P≤N+1 → ∀ psi : Qatlib.Foundations.PureStateMath.QState (Fin d),
        Qatlib.Foundations.PureStateMath.Normalized psi → ∀ event : Bool → List (ℕ×ℕ) → Bool,
        |poissonPriorEvent pm zm select P psi event-
          poissonPriorEvent pp zp select P psi event| ≤
          Real.sqrt (4*rho^2*(Real.sqrt (poissonPriorCost pm zm select P psi)*
            Real.sqrt (poissonPriorCost pp zp select P psi))) := by
  obtain ⟨pm,zm,pp,zp,hzm,hzp,hmm,hmp,hcompare⟩ :=
    poisson_finite_adaptive_event_bound N rho hr.le hr1
  have hmeanm : (∑ j, (pm.prob j:ℂ)*zm j)=(-rho:ℂ) := by
    simpa using hmm 0 1 (by omega) (by omega)
  have hmeanp : (∑ j, (pp.prob j:ℂ)*zp j)=(rho:ℂ) := by
    simpa using hmp 0 1 (by omega) (by omega)
  refine ⟨pm,zm,pp,zp,hzm,hzp,?_,hcompare⟩
  intro n hn hsize
  constructor
  · have hm' : (∑ j, (pm.prob j:ℂ)*zm j)=((-rho:ℝ):ℂ) := by simpa using hmeanm
    simpa only [Complex.ofReal_neg] using
      poisson_phase_good_mass pm zm (-rho) hzm hm' n hn rho hr hsize
  · exact poisson_phase_good_mass pp zp rho hzp hmeanp n hn rho hr hsize

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
