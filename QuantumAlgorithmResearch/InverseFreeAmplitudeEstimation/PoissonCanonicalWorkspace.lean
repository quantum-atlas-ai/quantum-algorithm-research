import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonCanonicalLower
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudeWorkspace
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! # Canonical original-amplitude lower bound with an identity auxiliary register

The oracle is the existing `amplitudeOracleLift k U`, namely the fixed relabeling
of `U ⊗ I`. The amplitude target stays on the original `n + 1` data coordinates.
The observed program may start in any normalized joint pure state, including an
entangled state. No product-state, target-identity or adaptive-source certificate
is an input to the endpoint. Empty auxiliary registers are allowed algebraically.

The selected-phase transport is entrywise. The canonical proof then uses the
same concentrated finite priors and actual right-factor compiler as the data-only
proof, applying their arbitrary-visible-dimension interface to `(n + 1) * k`.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open Matrix
open scoped Classical

/-- The existing ordinary-oracle lift preserves multiplication, also at `k = 0`. -/
theorem poisson_amplitude_lift_mul {d : ℕ} (k : ℕ) (A B : Operator d) :
    amplitudeOracleLift k (A * B) = amplitudeOracleLift k A * amplitudeOracleLift k B := by
  simp only [amplitudeOracleLift, relabelGate, Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv, tensorGate_mul, Matrix.one_mul]

/-- Only the data coordinate selects a hidden phase; the auxiliary coordinate is idle. -/
def poissonWorkspaceSelector (n k : ℕ) : Fin ((n + 1) * k) → Option (Fin n) :=
  fun i => poissonOffsetSelector n (finProdFinEquiv.symm i).1

/-- The actual tensor-identity oracle is the selected diagonal on the joint space.
This algebraic equality requires no unit-modulus or nonempty-register assumption. -/
theorem poisson_workspace_selected_phase {n k m : ℕ}
    (z : Fin m → ℂ) (omega : Fin n → Fin m) :
    amplitudeOracleLift k (poissonSelectedPhase (poissonOffsetSelector n) z omega) =
      poissonSelectedPhase (poissonWorkspaceSelector n k) z omega := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [amplitudeOracleLift, relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply,
      TensorGate, Matrix.kroneckerMap_apply, Matrix.one_apply,
      poissonSelectedPhase, Matrix.diagonal_apply, poissonWorkspaceSelector]
  · by_cases hdata : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
    · have haux : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := by
        intro h
        apply hij
        exact finProdFinEquiv.symm.injective (Prod.ext hdata h)
      change i.divNat = j.divNat at hdata
      change i.modNat ≠ j.modNat at haux
      simp [amplitudeOracleLift, relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply,
        TensorGate, Matrix.kroneckerMap_apply, Matrix.one_apply,
        poissonSelectedPhase, Matrix.diagonal_apply, hij, hdata, haux]
    · change i.divNat ≠ j.divNat at hdata
      simp [amplitudeOracleLift, relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply,
        TensorGate, Matrix.kroneckerMap_apply, Matrix.one_apply,
        poissonSelectedPhase, Matrix.diagonal_apply, hij, hdata]

private theorem workspace_prior_cost_le_budget {s n d : ℕ} (p : FinDist (Fin s))
    (z : Fin s → ℂ) (hz : ∀ j, ‖z j‖ = 1) (sel : Fin d → Option (Fin n))
    (P : ObservedCircuit (Fin d)) (hP : observedWellFormed P)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi) :
    poissonPriorCost p z sel P psi ≤ observedQueryBudget P := by
  unfold poissonPriorCost
  calc
    _ ≤ ∑ w : Fin n → Fin s, p.probOf w * (observedQueryBudget P : ℝ) := by
      apply Finset.sum_le_sum
      intro w _
      apply mul_le_mul_of_nonneg_left
        (expectedObservedQueries_le_structural _
          (poisson_selected_phase_unitary sel z hz w) P hP hpsi)
      exact Finset.prod_nonneg (fun j _ => p.nonneg (w j))
    _ = _ := by rw [← Finset.sum_mul, p.sum_probOf n, one_mul]

/-- Original promised canonical amplitude estimation with an arbitrary finite
identity auxiliary register and arbitrary normalized joint pure input forces
the same inverse-square phase-gap query lower bound. -/
theorem poisson_canonical_workspace_lower (n : ℕ) (hn : 0 < n)
    (alpha beta epsilon rho : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hr : 0 < rho) (hr1 : rho ≤ 1)
    (hsep : 2 * epsilon ≤ (1 - (alpha + beta) / 2) * rho)
    (hwidth : 5 * ((1 - (alpha + beta) / 2) * rho) ≤ 2 * (beta - alpha))
    (hsize : 384 ≤ (n : ℝ) * rho ^ 2)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ)
    (P : ObservedCircuit (Fin ((n + 1) * k))) (hP : observedWellFormed P)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin ((n + 1) * k))) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (decode : List (ℕ × ℕ) → ℝ)
    (hsuccess : ∀ U : Operator (n + 1), U ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ →
      alpha ≤ poissonCanonicalAmplitude ((alpha + beta) / 2) v U →
      poissonCanonicalAmplitude ((alpha + beta) / 2) v U ≤ beta →
      (2 / 3 : ℝ) ≤ observedEventMass (amplitudeOracleLift k U) P psi (fun t => decide
        (|decode t.outcomes - poissonCanonicalAmplitude ((alpha + beta) / 2) v U| ≤ epsilon))) :
    (25 : ℝ) / (1296 * rho ^ 2) ≤ observedQueryBudget P := by
  let m := (alpha + beta) / 2
  have hm0 : 0 ≤ m := by dsimp [m]; linarith
  have hm1 : m ≤ 1 := by dsimp [m]; linarith
  let K := poissonOffsetPreparation n m v
  let K' := amplitudeOracleLift k K
  let R := observedQueryRightFactor K' P
  let sel := poissonWorkspaceSelector n k
  have hKdata := (poisson_offset_preparation n hn m hm0 hm1 v hv).1
  have hK := amplitude_oracle_lift_unitary k K hKdata
  have hR : observedWellFormed R := observedQueryRightFactor_wellFormed K' hK P hP
  have hbudget : observedQueryBudget R = observedQueryBudget P :=
    observedQueryRightFactor_budget K' P
  obtain ⟨pm, zm, pp, zp, hzm, hzp, hgood, hcompare⟩ :=
    poisson_concentrated_adaptive_priors (observedQueryBudget P) rho hr hr1
  obtain ⟨hgm, hgp⟩ := hgood n hn hsize
  let f := fun (z : Fin (observedQueryBudget P + 2) → ℂ)
      (w : Fin n → Fin (observedQueryBudget P + 2)) =>
    observedEventMass (poissonSelectedPhase sel z w) R psi
      (fun t => decide (m < decode t.outcomes))
  have haeq (z : Fin (observedQueryBudget P + 2) → ℂ)
      (w : Fin n → Fin (observedQueryBudget P + 2)) :
      poissonCanonicalAmplitude m v
          (poissonSelectedPhase (poissonOffsetSelector n) z w * K) =
        poissonOffsetValue m (poissonPhaseMean z w) := by
    have hd := poisson_offset_diagonal_selected_phase z w
    rw [← hd]
    exact poisson_offset_amplitude n hn m hm0 hm1 v hv (fun j => z (w j))
  have hlift (z : Fin (observedQueryBudget P + 2) → ℂ)
      (w : Fin n → Fin (observedQueryBudget P + 2)) :
      amplitudeOracleLift k (poissonSelectedPhase (poissonOffsetSelector n) z w * K) =
        poissonSelectedPhase sel z w * K' := by
    change amplitudeOracleLift k
        (poissonSelectedPhase (poissonOffsetSelector n) z w * K) =
      poissonSelectedPhase (poissonWorkspaceSelector n k) z w * amplitudeOracleLift k K
    rw [poisson_amplitude_lift_mul, poisson_workspace_selected_phase]
  have hc := poisson_offset_promise_clusters alpha beta epsilon rho
    ha hab hb he hr.le hsep hwidth
  have hlow : ∀ w : Fin n → Fin (observedQueryBudget P + 2),
      ‖poissonPhaseMean zm w - (-rho : ℂ)‖ ≤ rho / 4 → f zm w ≤ 1 - (2 / 3 : ℝ) := by
    intro w hw
    have c := hc.1 (poissonPhaseMean zm w) hw
    have hU := (Matrix.unitaryGroup (Fin (n + 1)) ℂ).mul_mem
      (poisson_selected_phase_unitary (poissonOffsetSelector n) zm hzm w) hKdata
    have hs := hsuccess (poissonSelectedPhase (poissonOffsetSelector n) zm w * K) hU
      (by rw [haeq]; exact c.1) (by rw [haeq]; exact c.2.1)
    rw [haeq] at hs
    dsimp only [f, R]
    rw [observedQueryRightFactor_event (event := fun _ rec => decide (m < decode rec)),
      ← hlift]
    apply poisson_report_event_upper _ (amplitude_oracle_lift_unitary k _ hU)
      P hP psi hpsi decode (poissonOffsetValue m (poissonPhaseMean zm w))
      epsilon m (2 / 3) ?_ hs
    exact c.2.2 (poissonOffsetValue m (poissonPhaseMean zm w) + epsilon)
      (by simp [m, abs_of_pos he])
  have hhigh : ∀ w : Fin n → Fin (observedQueryBudget P + 2),
      ‖poissonPhaseMean zp w - (rho : ℂ)‖ ≤ rho / 4 → (2 / 3 : ℝ) ≤ f zp w := by
    intro w hw
    have c := hc.2 (poissonPhaseMean zp w) hw
    have hU := (Matrix.unitaryGroup (Fin (n + 1)) ℂ).mul_mem
      (poisson_selected_phase_unitary (poissonOffsetSelector n) zp hzp w) hKdata
    have hs := hsuccess (poissonSelectedPhase (poissonOffsetSelector n) zp w * K) hU
      (by rw [haeq]; exact c.1) (by rw [haeq]; exact c.2.1)
    rw [haeq] at hs
    dsimp only [f, R]
    rw [observedQueryRightFactor_event (event := fun _ rec => decide (m < decode rec)),
      ← hlift]
    apply poisson_report_event_lower _ P psi decode
      (poissonOffsetValue m (poissonPhaseMean zp w)) epsilon m (2 / 3) ?_ hs
    exact c.2.2 (poissonOffsetValue m (poissonPhaseMean zp w) - epsilon)
      (by simp [m, abs_of_pos he])
  have hL := poisson_good_expect_upper pm
    (fun w : Fin n → Fin (observedQueryBudget P + 2) =>
      ‖poissonPhaseMean zm w - (-rho : ℂ)‖ ≤ rho / 4) (f zm) (2 / 3)
    (fun w => observedEventMass_le_one _
      (poisson_selected_phase_unitary sel zm hzm w) R hR hpsi _) hlow
  have hH := poisson_good_expect_lower pp
    (fun w : Fin n → Fin (observedQueryBudget P + 2) =>
      ‖poissonPhaseMean zp w - (rho : ℂ)‖ ≤ rho / 4) (f zp) (2 / 3)
    (fun w => observedEventMass_nonneg _ R psi _) hhigh
  let event : Bool → List (ℕ × ℕ) → Bool := fun _ rec => decide (m < decode rec)
  have hgap : (5 / 18 : ℝ) ≤ poissonPriorEvent pp zp sel R psi event -
      poissonPriorEvent pm zm sel R psi event := by
    change (5 / 18 : ℝ) ≤ (∑ w, pp.probOf w * f zp w) - (∑ w, pm.probOf w * f zm w)
    linarith
  have hmCost := workspace_prior_cost_le_budget pm zm hzm sel R hR psi hpsi
  have hpCost := workspace_prior_cost_le_budget pp zp hzp sel R hR psi hpsi
  rw [hbudget] at hmCost hpCost
  have hproduct : Real.sqrt (poissonPriorCost pm zm sel R psi) *
      Real.sqrt (poissonPriorCost pp zp sel R psi) ≤ (observedQueryBudget P : ℝ) := by
    calc
      _ ≤ Real.sqrt (observedQueryBudget P : ℝ) * Real.sqrt (observedQueryBudget P : ℝ) :=
        mul_le_mul (Real.sqrt_le_sqrt hmCost) (Real.sqrt_le_sqrt hpCost)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hcompare' := hcompare n ((n + 1) * k) sel R hR
    (by rw [hbudget]; omega) psi hpsi event
  have hbound := hcompare'.trans (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hproduct (by positivity : 0 ≤ 4 * rho ^ 2)))
  have hsq := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).2 hbound
  rw [sq_abs, Real.sq_sqrt (by positivity)] at hsq
  have hgap0 : 0 ≤ poissonPriorEvent pp zp sel R psi event -
      poissonPriorEvent pm zm sel R psi event := (by norm_num : (0 : ℝ) ≤ 5 / 18).trans hgap
  have hgapSq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 5 / 18) hgap0).2 hgap
  apply (div_le_iff₀ (by positivity : 0 < 1296 * rho ^ 2)).2
  nlinarith

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
