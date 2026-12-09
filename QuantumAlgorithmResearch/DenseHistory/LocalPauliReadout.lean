import QuantumAlgorithmResearch.DenseHistory.IsingReadout
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
import Qatlib.Foundations.PureStateMath.Tensor
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-! The actual fair-axis Born law can be marginalized over an unrecorded
environment. Expectations, variance and the integral estimator depend only on
the axis, the center result and the local sector result. The full input state
still has to be prepared; marginalization does not supply a classical state
description or remove its preparation and space costs. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

open scoped Classical

variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]

/-- The actual probability law when the environment outcome is not recorded. -/
noncomputable def localPauliLaw (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    FinDist (Bool × (Bool × S)) where
  prob o := ∑ e : E, (fairPauliLaw ψ hψ).prob (o.1, (o.2.1, (o.2.2, e)))
  nonneg o := Finset.sum_nonneg (fun e _ => (fairPauliLaw ψ hψ).nonneg _)
  sum_one := by
    simpa only [Fintype.sum_prod_type] using (fairPauliLaw ψ hψ).sum_one

/-- Reassociate the actual rotated state into the measured local register and
the unmeasured environment register, without assuming a product input state. -/
noncomputable def localMeasuredState (a : Bool) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E))) :
    Qatlib.Foundations.PureStateMath.QState ((Bool × S) × E) :=
  fun p => fairPauliState a ψ (p.1.1, (p.1.2, p.2))

/-- The recorded law is a local projective measurement, with the environment
left unmeasured. The factor one half is the independent fair axis choice. -/
theorem local_pauli_probability_marginal (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E)))
    (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (a z : Bool) (s : S) :
    (localPauliLaw ψ hψ).prob (a, (z, s)) =
      MarginalProbLeft (localMeasuredState a ψ) {(z, s)} / 2 := by
  simp [localPauliLaw, fairPauliLaw, MarginalProbLeft, Qatlib.Foundations.PureStateMath.MeasureProb,
    localMeasuredState, BornProb, ← Finset.sum_div]

/-- The actual local-outcome projector acts as the identity on the environment. -/
theorem local_pauli_projector_tensor (z : Bool) (s : S) :
    Projector (({(z, s)} : Finset (Bool × S)) ×ˢ (Finset.univ : Finset E)) =
      TensorGate (Projector {(z, s)}) (1 : Matrix E E ℂ) := by
  ext ⟨u, e⟩ ⟨v, f⟩
  by_cases huv : u = v <;> by_cases hef : e = f <;>
    simp [Projector, TensorGate, Prod.mk.injEq, huv, hef, eq_comm]

/-- The local Lüders branch's norm-squared mass equals twice the fair-axis
record probability, using the existing actual projector/Born rule. -/
theorem local_pauli_projector_mass (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E)))
    (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (a z : Bool) (s : S) :
    (∑ p : (Bool × S) × E,
      ‖Collapse (localMeasuredState a ψ)
        (({(z, s)} : Finset (Bool × S)) ×ˢ (Finset.univ : Finset E)) p‖ ^ 2) =
      2 * (localPauliLaw ψ hψ).prob (a, (z, s)) := by
  rw [sum_normSq_collapse, local_pauli_probability_marginal]
  unfold MarginalProbLeft
  ring

private theorem local_pauli_expect_pullback (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E)))
    (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (f : Bool × (Bool × S) → ℝ) :
    (localPauliLaw ψ hψ).expect f =
      (fairPauliLaw ψ hψ).expect (fun o => f (o.1, (o.2.1, o.2.2.1))) := by
  simp only [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.expect, localPauliLaw, Fintype.sum_prod_type, Finset.sum_mul]

private theorem local_pauli_variance_pullback (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E)))
    (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (f : Bool × (Bool × S) → ℝ) :
    (localPauliLaw ψ hψ).variance f =
      (fairPauliLaw ψ hψ).variance (fun o => f (o.1, (o.2.1, o.2.2.1))) := by
  unfold Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.variance
  rw [local_pauli_expect_pullback ψ hψ f]
  exact local_pauli_expect_pullback ψ hψ
    (fun o => (f o - (fairPauliLaw ψ hψ).expect
      (fun r => f (r.1, (r.2.1, r.2.2.1)))) ^ 2)

/-- Forgetting the environment leaves every local Pauli score expectation intact. -/
theorem local_pauli_expect (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ)
    (c d : S → ℝ) :
    (localPauliLaw ψ hψ).expect (pauliScore c d) =
      (fairPauliLaw ψ hψ).expect
        (pauliScore (fun j => c j.1) (fun j => d j.1)) := by
  exact local_pauli_expect_pullback ψ hψ (pauliScore c d)

/-- The actual local record has the same variance guarantee as the full record. -/
theorem local_pauli_variance_bound (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ)
    (c d : S → ℝ) (A : ℝ) (hcd : ∀ s, c s ^ 2 + d s ^ 2 ≤ A ^ 2) :
    (localPauliLaw ψ hψ).variance (pauliScore c d) ≤ 2 * A ^ 2 := by
  rw [local_pauli_variance_pullback ψ hψ (pauliScore c d)]
  exact fair_pauli_variance_bound ψ hψ (fun j => c j.1) (fun j => d j.1) A
    (fun j => hcd j.1)

/-- The local recorded score reads the full physical Ising integral. -/
theorem local_pauli_integral_mean (base : S × E → ℝ) (field : S → ℝ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (T : ℝ) :
    (localPauliLaw ψ hψ).expect
      (pauliScore (isingCosCoeff field T) (isingSinCoeff field T)) =
        isingIntegral base (fun j => field j.1) ψ T := by
  rw [local_pauli_expect]
  exact ising_integral_mean base (fun j => field j.1) ψ hψ T

/-- Fresh independent local records estimate the physical integral with a
radius derived from the effective-field gap. The environment is absent from
the output record type and remains present in the input-state promise. -/
theorem local_pauli_integral_median_error (base : S × E → ℝ) (field : S → ℝ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ)
    (T Δ ε : ℝ) (L M : ℕ) (hΔ : 0 < Δ) (hgap : ∀ s, Δ ≤ |field s|)
    (hL : 0 < L) (hM : 0 < M) (hε : 0 < ε)
    (hsamples : 8 * (min |T| (1 / Δ)) ^ 2 ≤ (L : ℝ) * ε ^ 2) :
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin M → Fin L → Bool × (Bool × S) =>
        ε < |(localPauliLaw ψ hψ).medianOfMeans
          (pauliScore (isingCosCoeff field T) (isingSinCoeff field T)) ω -
            isingIntegral base (fun j => field j.1) ψ T|),
      ∏ m, (localPauliLaw ψ hψ).probOf (ω m)) ≤ 3 ^ (M / 2) / 2 ^ M := by
  rw [← local_pauli_integral_mean base field ψ hψ T]
  apply Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.median_of_means_concentration _ _ hL hM ε hε
  have hv := local_pauli_variance_bound ψ hψ (isingCosCoeff field T)
    (isingSinCoeff field T) (min |T| (1 / Δ))
    (ising_coeff_radius_bound field T Δ hΔ hgap)
  linarith

end QuantumAlgorithmResearch.DenseHistory
