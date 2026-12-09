import Qatlib.Concepts.AdversaryBounds.AdvDuality.InstrumentMachineEnsemble
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonComplementProtocol
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-!
# Complementary reports on actual infinite native execution

Only the known scalar report is changed. Each seed keeps its original machine,
control, input and ordinary oracle. Event inclusion is proved on actual positive
native branch states, then lifted through each seed's halt supremum and the
original ENNReal seed weights. Pending traces never count as successful halts.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open Qatlib Matrix
open scoped Classical ComplexOrder ENNReal

private theorem complement_sum_map_mono {A : Type*} (xs : List A) (f g : A → ℝ)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

private theorem complement_halt_event_mono {D : ℕ} {C : Type*}
    (M : InstrumentMachine D C) (O : Operator D) (T : ℕ) (c : C) (rho : Operator D)
    (hrho : rho.PosSemidef) (E F : C → Bool → List (ℕ×ℕ) → Bool)
    (hEF : ∀ e b rec, E e b rec = true → F e b rec = true) :
    instrumentMachineHaltMass M O T c rho E ≤ instrumentMachineHaltMass M O T c rho F := by
  unfold instrumentMachineHaltMass
  apply complement_sum_map_mono
  intro t ht
  have hn : 0 ≤ mixedMass t.toMixedBranchTrace :=
    (RCLike.nonneg_iff.mp
      (instrumentMachineTraces_posSemidef M O T c rho hrho t ht).trace_nonneg).1
  by_cases hh : t.endpoint.halted = true
  · by_cases he : E t.endpoint.control t.accepted t.outcomes = true
    · have hf := hEF t.endpoint.control t.accepted t.outcomes he
      simp [hh, he, hf]
    · by_cases hf : F t.endpoint.control t.accepted t.outcomes = true
      · simpa [hh, he, hf] using hn
      · simp [hh, he, hf]
  · simp [hh]

private theorem complement_seed_infinite_event_mono {D r : ℕ} {C : Type*}
    (p : FinDist (Fin r)) (M : Fin r → InstrumentMachine D C) (O : Operator D)
    (c : Fin r → C) (rho : Fin r → Operator D) (hrho : ∀ j, (rho j).PosSemidef)
    (E F : Fin r → C → Bool → List (ℕ×ℕ) → Bool)
    (hEF : ∀ j e b rec, E j e b rec = true → F j e b rec = true) :
    instrumentMachineSeedInfiniteHaltMass p M O c rho E ≤
      instrumentMachineSeedInfiniteHaltMass p M O c rho F := by
  unfold instrumentMachineSeedInfiniteHaltMass
  apply Finset.sum_le_sum
  intro j _
  have h : instrumentMachineInfiniteHaltMass (M j) O (c j) (rho j) (E j) ≤
      instrumentMachineInfiniteHaltMass (M j) O (c j) (rho j) (F j) := by
    unfold instrumentMachineInfiniteHaltMass
    apply iSup_mono
    intro T
    apply ENNReal.ofReal_le_ofReal
    exact complement_halt_event_mono (M j) O T (c j) (rho j) (hrho j) (E j) (F j) (hEF j)
  exact mul_le_mul_right h _

/-- Accurate original reports imply accurate complementary reports on the same
actual native infinite execution, for arbitrary ENNReal success thresholds. -/
theorem instrument_machine_complement_success_transport {d r : ℕ} {C : Type*}
    (Pi : Operator d) (hPi : IsOrthogonalProjector Pi)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (alpha beta epsilon : ℝ) (prob : ℝ≥0∞)
    (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1) (he : 0 ≤ epsilon)
    (k : ℕ) (p : FinDist (Fin r)) (M : Fin r → InstrumentMachine (d*k) C)
    (c : Fin r → C) (rho : Fin r → Operator (d*k))
    (hrho : ∀ j, (rho j).PosSemidef)
    (decode : Fin r → C → Bool → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      prob ≤ instrumentMachineSeedInfiniteHaltMass p M (amplitudeOracleLift k U) c rho
        (fun j e b rec => decide (|decode j e b rec-poissonBlockAmplitude Pi v U| ≤ epsilon))) :
    ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      Real.sqrt (1-beta^2) ≤ poissonBlockAmplitude (1-Pi) v U →
      poissonBlockAmplitude (1-Pi) v U ≤ Real.sqrt (1-alpha^2) →
      prob ≤ instrumentMachineSeedInfiniteHaltMass p M (amplitudeOracleLift k U) c rho
        (fun j e b rec => decide
          (|poissonComplementReport alpha beta (decode j e b rec)-
            poissonBlockAmplitude (1-Pi) v U| ≤ (beta/Real.sqrt (1-beta^2))*epsilon)) := by
  intro U hU hl hh
  obtain ⟨halpha,hbeta⟩ := poisson_complement_promise Pi U hPi hU v hv
    alpha beta ha hab hb hl hh
  apply (hsuccess U hU halpha hbeta).trans
  apply complement_seed_infinite_event_mono p M (amplitudeOracleLift k U) c rho hrho
  intro j e b rec ht
  apply decide_eq_true
  rw [poisson_complement_amplitude Pi U hPi hU v hv]
  exact poisson_complement_report_error alpha beta (poissonBlockAmplitude Pi v U)
    (decode j e b rec) epsilon ha hab hb halpha hbeta he (of_decide_eq_true ht)

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
