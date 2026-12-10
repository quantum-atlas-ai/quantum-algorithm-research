module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Order.OrderClosed

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Quartic tail bound for marked Bloch modes

The real-valued sequence represents differences between marked and empty modal energies.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

/-- The quartic modal envelope is bounded by a telescoping cubic difference. -/
public theorem reciprocal_fourth_step (x : ℝ) (hx : 0 < x) :
    1 / (x + 1)^4 ≤ (1 / x^3 - 1 / (x + 1)^3) / 3 := by
  have hx1 : 0 < x + 1 := by positivity
  field_simp
  nlinarith [sq_nonneg x, pow_nonneg hx.le 3]

/-- Every finite block of marked-minus-empty positive modes obeys the same
certified tail bound, regardless of the upper truncation index. -/
public theorem marked_tail_bound
    (term : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (K n : ℕ) (hK : 0 < K)
    (hterm : ∀ (i : ℕ), |term (K + i + 1)| ≤ C / ((K : ℝ) + i + 1)^4) :
    |∑ i ∈ Finset.range n, term (K + i + 1)| ≤ C / (3 * (K : ℝ)^3) := by
  have hKreal : 0 < (K : ℝ) := by exact_mod_cast hK
  have telescoping (m : ℕ) :
      |∑ i ∈ Finset.range m, term (K + i + 1)| ≤
        C * (1 / (K : ℝ)^3 - 1 / ((K : ℝ) + m)^3) / 3 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hstep := reciprocal_fourth_step ((K : ℝ) + m)
        (add_pos_of_pos_of_nonneg hKreal (Nat.cast_nonneg m))
      have hmode := hterm m
      have hscaled := mul_le_mul_of_nonneg_left hstep hC
      rw [Nat.cast_succ, ← add_assoc]
      calc
        _ ≤ |∑ i ∈ Finset.range m, term (K + i + 1)| + |term (K + m + 1)| :=
          abs_add_le _ _
        _ ≤ C * (1 / (K : ℝ)^3 - 1 / ((K : ℝ) + m)^3) / 3
            + C / ((K : ℝ) + m + 1)^4 := add_le_add ih hmode
        _ ≤ _ := by
          ring_nf at hscaled ⊢
          linarith
  have hnonneg : 0 ≤ C * (1 / ((K : ℝ) + n)^3) := by positivity
  have hcompare := telescoping n
  ring_nf at hnonneg hcompare ⊢
  linarith


/-- Ritz upper error is quadratic when the cross term is evaluated at the true eigenvector. -/
public theorem bloch_ritz_gap (eigenvalue massErr energyErr crossApprox massApprox energyApprox : ℝ)
    (hl : 0 ≤ eigenvalue) (hm : 0 ≤ massErr) (hv : 0 < massApprox)
    (hMass : massApprox = 1 + 2 * crossApprox + massErr)
    (hEnergy : energyApprox = eigenvalue + 2 * eigenvalue * crossApprox + energyErr) :
    energyApprox / massApprox - eigenvalue ≤ energyErr / massApprox := by
  have hId : energyApprox - eigenvalue * massApprox = energyErr - eigenvalue * massErr := by
    rw [hEnergy, hMass]
    ring
  calc
    energyApprox / massApprox - eigenvalue =
        (energyApprox - eigenvalue * massApprox) / massApprox := by
      rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hv)]
    _ = (energyErr - eigenvalue * massErr) / massApprox := by rw [hId]
    _ ≤ energyErr / massApprox :=
      div_le_div_of_nonneg_right (sub_le_self _ (mul_nonneg hl hm)) hv.le

/-- A certified sample and a global frequency modulus give a band phase certificate. -/
public theorem bloch_between_samples (truth atNode output distance speed sampleError horizon eps : ℝ)
    (hTime : 0 ≤ horizon) (hMod : |truth - atNode| ≤ speed * distance)
    (hNode : |atNode - output| ≤ sampleError)
    (hBudget : horizon * (speed * distance + sampleError) ≤ eps) :
    horizon * |truth - output| ≤ eps := by
  have h : |truth - output| ≤ speed * distance + sampleError := calc
    |truth - output| ≤ |truth - atNode| + |atNode - output| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add hMod hNode
  exact (mul_le_mul_of_nonneg_left h hTime).trans hBudget

/-- The cross-test envelope gives a certified truncation of the actual infinite modal sum.
The finite approximation includes mode zero and all positive modes up to `K`. -/
public theorem marked_series_truncation
    (term : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (K : ℕ) (hK : 0 < K)
    (hterm : ∀ j : ℕ, 0 < j → |term j| ≤ C / (j : ℝ)^4) :
    |(∑' j, term j) - ∑ j ∈ Finset.range (K + 1), term j| ≤ C / (3 * (K : ℝ)^3) := by
  have majorant : Summable (fun j : ℕ => C / (j : ℝ)^4) := by
    simpa only [div_eq_mul_inv] using
      ((Real.summable_nat_pow_inv (p := 4)).2 (by decide)).mul_left C
  have tailMajorant := (summable_nat_add_iff 1).2 majorant
  have tailSummable : Summable (fun j => term (j + 1)) := by
    refine Summable.of_norm_bounded tailMajorant fun j => ?_
    rw [Real.norm_eq_abs]
    exact hterm (j + 1) (Nat.succ_pos j)
  have summableTerm := (summable_nat_add_iff 1).1 tailSummable
  have summableAfter := (summable_nat_add_iff (K + 1)).2 summableTerm
  rw [← summableTerm.sum_add_tsum_nat_add (K + 1), add_sub_cancel_left]
  apply le_of_tendsto' summableAfter.hasSum.tendsto_sum_nat.abs
  intro n
  have finite := marked_tail_bound term C hC K n hK (fun i => by
    simpa only [Nat.cast_add, Nat.cast_one] using hterm (K + i + 1) (Nat.succ_pos _))
  simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using finite

/-- The square root of the variational energy infimum, evaluated as the infimum of
weighted magnetic-gradient norms over normalized trial states. -/
@[expose] public noncomputable def trialFrequency {U E : Type*} [Norm E] [SMul ℝ E] [Add E]
    (weightedGradient weightedState : U → E) (θ : ℝ) : ℝ :=
  ⨅ u, ‖weightedGradient u + θ • weightedState u‖

/-- The lowest variational frequency is Lipschitz in the magnetic parameter, with
the uniform norm of the weighted states as a modulus. No minimizing state is required. -/
public theorem trialFrequency_lipschitz {U E : Type*} [Nonempty U]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (weightedGradient weightedState : U → E) (bound θ φ : ℝ)
    (hbound : ∀ u, ‖weightedState u‖ ≤ bound) :
    |trialFrequency weightedGradient weightedState θ -
      trialFrequency weightedGradient weightedState φ| ≤ bound * |θ - φ| := by
  have oneSided (x y : ℝ) :
      trialFrequency weightedGradient weightedState x -
        trialFrequency weightedGradient weightedState y ≤ bound * |x - y| := by
    have lower : trialFrequency weightedGradient weightedState x - bound * |x - y| ≤
        trialFrequency weightedGradient weightedState y := by
      apply le_ciInf
      intro u
      have hx : trialFrequency weightedGradient weightedState x ≤
          ‖weightedGradient u + x • weightedState u‖ :=
        ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact norm_nonneg _⟩ u
      have step : ‖weightedGradient u + x • weightedState u‖ ≤
          ‖weightedGradient u + y • weightedState u‖ + bound * |x - y| := calc
        _ = ‖(weightedGradient u + y • weightedState u) + (x - y) • weightedState u‖ := by
          rw [sub_smul, add_assoc, add_comm (y • weightedState u), sub_add_cancel]
        _ ≤ ‖weightedGradient u + y • weightedState u‖ + ‖(x - y) • weightedState u‖ :=
          norm_add_le _ _
        _ ≤ _ := by
          rw [norm_smul, Real.norm_eq_abs, mul_comm bound]
          exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hbound u) (abs_nonneg _))
      linarith
    linarith
  exact abs_sub_le_iff.mpr ⟨oneSided θ φ, by simpa only [abs_sub_comm φ θ] using oneSided φ θ⟩

/-- A certified node of the variational frequency controls the phase at any other
parameter by an explicit distance and time budget. -/
public theorem variational_band_phase {U E : Type*} [Nonempty U]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (weightedGradient weightedState : U → E) (bound θ node output radius horizon : ℝ)
    (hbound : ∀ u, ‖weightedState u‖ ≤ bound)
    (hnode : |trialFrequency weightedGradient weightedState node - output| ≤ radius)
    (htime : 0 ≤ horizon) :
    horizon * |trialFrequency weightedGradient weightedState θ - output| ≤
      horizon * (bound * |θ - node| + radius) :=
  bloch_between_samples _ _ output _ bound radius horizon _ htime
    (trialFrequency_lipschitz weightedGradient weightedState bound θ node hbound) hnode le_rfl

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
