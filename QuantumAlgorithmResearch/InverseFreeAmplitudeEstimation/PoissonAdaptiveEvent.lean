import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonTreeDistance
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonClockMixture
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! # Produced finite priors and actual adaptive discrimination

Both priors are chosen before all algorithm parameters. Each table is drawn
once for the entire original execution. The comparison uses the common clock
basis, not an identification of unrelated spectral labels. The query cap is
needed for safety; the displayed quantitative bound uses actual prior costs.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical

/-- Original unconditional cost averaged over one fixed hidden table. -/
noncomputable def poissonPriorCost {m n d : ℕ} (p : FinDist (Fin m))
    (z : Fin m → ℂ) (select : Fin d → Option (Fin n))
    (P : ObservedCircuit (Fin d)) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) : ℝ :=
  ∑ omega : Fin n → Fin m, p.probOf omega *
    expectedObservedQueries (poissonSelectedPhase select z omega) P psi

/-- Original observed event averaged over the same once-sampled table. -/
noncomputable def poissonPriorEvent {m n d : ℕ} (p : FinDist (Fin m))
    (z : Fin m → ℂ) (select : Fin d → Option (Fin n))
    (P : ObservedCircuit (Fin d)) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (event : Bool → List (ℕ × ℕ) → Bool) : ℝ :=
  ∑ omega : Fin n → Fin m, p.probOf omega *
    observedEventMass (poissonSelectedPhase select z omega) P psi
      (fun t => event t.accepted t.outcomes)

/-- Actual finite adaptive event comparison for two produced opposite-sign priors.
Neither source correctness, no-wrap support nor a desired output law is an input. -/
theorem poisson_finite_adaptive_event_bound (N : ℕ) (rho : ℝ)
    (h0 : 0 ≤ rho) (h1 : rho ≤ 1) :
    ∃ (pm : FinDist (Fin (N+2))) (zm : Fin (N+2) → ℂ)
      (pp : FinDist (Fin (N+2))) (zp : Fin (N+2) → ℂ),
      (∀ j, ‖zm j‖=1) ∧ (∀ j, ‖zp j‖=1) ∧
      (∀ a b : ℕ, a ≤ N+1 → b ≤ N+1 →
        (∑ j, (pm.prob j : ℂ)*star (zm j^a)*zm j^b)=
          (-rho:ℂ)^(a-b+(b-a))) ∧
      (∀ a b : ℕ, a ≤ N+1 → b ≤ N+1 →
        (∑ j, (pp.prob j : ℂ)*star (zp j^a)*zp j^b)=
          (rho:ℂ)^(a-b+(b-a))) ∧
      ∀ (n d : ℕ) (select : Fin d → Option (Fin n))
        (P : ObservedCircuit (Fin d)), observedWellFormed P →
        observedQueryBudget P ≤ N+1 → ∀ psi : Qatlib.Foundations.PureStateMath.QState (Fin d),
        Qatlib.Foundations.PureStateMath.Normalized psi → ∀ event : Bool → List (ℕ × ℕ) → Bool,
        |poissonPriorEvent pm zm select P psi event -
          poissonPriorEvent pp zp select P psi event| ≤
          Real.sqrt (4*rho^2 * (Real.sqrt (poissonPriorCost pm zm select P psi) *
            Real.sqrt (poissonPriorCost pp zp select P psi))) := by
  have hm : |(-rho)| ≤ 1 := by rw [abs_neg, abs_of_nonneg h0]; exact h1
  have hp : |rho| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1
  obtain ⟨pm,zm,hzm,hmm,hsm⟩ := poisson_clock_source_statistics N (-rho) hm
  obtain ⟨pp,zp,hzp,hmp,hsp⟩ := poisson_clock_source_statistics N rho hp
  refine ⟨pm,zm,pp,zp,hzm,hzp,?_,hmp,?_⟩
  · simpa only [Complex.ofReal_neg] using hmm
  · intro n d select P hP hcap psi hpsi event
    have h := poisson_actual_event_bound rho h0 h1 select P hP hcap psi hpsi event
    dsimp only at h
    rw [(hsm n d select P psi).1, (hsp n d select P psi).1,
      (hsm n d select P psi).2 event, (hsp n d select P psi).2 event] at h
    exact h

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
