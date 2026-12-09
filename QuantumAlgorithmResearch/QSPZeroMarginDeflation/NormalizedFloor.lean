module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.MassCertificate
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RegularizedCoefficients
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentGram

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

/-! # Normalized profile of the same actual DC-regularized run

The executed coefficient producer is unchanged.  Positive rational DC addition
produces nonnegative coefficients with mass `B + η`.  Division by that positive
mass gives an analysis-side profile with mass one and whole-circle bounds.
The real division below is not part of the rational primitive ledger and is not
claimed to be an implemented free normalization or a finite-bit FFT producer.
-/

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open scoped BigOperators


/-- At one, the Laurent evaluator is exactly the central-plus-paired-sign mass.
This algebraic identity has no positivity assumption and retains bandwidth zero. -/
theorem laurent_eval_one_mass (m : ℕ) (c : Fin (m + 1) → ℝ) :
    (laurentEval c 1).re =
      c 0 + 2 * (∑ i : Fin (m + 1), if i.val = 0 then 0 else c i) := by
  classical
  have hzero (i : Fin (m + 1)) : i.val = 0 ↔ i = (0 : Fin (m + 1)) := by
    constructor
    · intro hi
      apply Fin.ext
      simpa using hi
    · rintro rfl
      rfl
  have hcentral : (∑ i : Fin (m + 1), if i.val = 0 then c i else 0) = c 0 := by
    simp [hzero]
  unfold laurentEval
  rw [Complex.re_sum]
  calc
    _ = (∑ i : Fin (m + 1), if i.val = 0 then c i else 0) +
        2 * (∑ i : Fin (m + 1), if i.val = 0 then 0 else c i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val = 0 <;> simp [hi, two_mul, mul_add]
    _ = _ := by rw [hcentral]

/-- Real coefficient division commutes with the finite Laurent evaluator.
This is an analysis identity, not a counted rational normalization algorithm. -/
theorem laurent_eval_div (m : ℕ) (c : Fin (m + 1) → ℝ) (D : ℝ) (z : ℂ) :
    laurentEval (fun l => c l / D) z = laurentEval c z / (D : ℂ) := by
  classical
  unfold laurentEval
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hl : l.val = 0
  · simp only [hl, if_true, Complex.ofReal_div]
  · simp only [hl, if_false, Complex.ofReal_div]
    ring

/-- G23: the same actual regularized output has positive mass and gives a
normalized profile whose whole-circle real part lies between `η / (B + η)`
and one.  Real normalization is separate from the producer's arithmetic ledger. -/
theorem regularized_profile_normalized :
    ∀ (n : ℕ) (p : Fin (n + 2) → ℚ) (η : ℚ), convexAccept p = true → 0 < η →
      let v := (regularizedConvexCoefficientsRun p η).value
      let D : ℝ := ((convexBudget p + η : ℚ) : ℝ)
      let c : Fin (n + 1) → ℝ := fun l => (v l : ℝ) / D
      (∀ l, 0 ≤ (v l : ℝ)) ∧
      ((v 0 : ℝ) + 2 * (∑ l : Fin (n + 1), if l.val = 0 then 0 else (v l : ℝ))) = D ∧
      0 < D ∧ (∀ l, 0 ≤ c l) ∧
      (c 0 + 2 * (∑ l : Fin (n + 1), if l.val = 0 then 0 else c l)) = 1 ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        laurentEval c z = ((((convexProfile p z + (η : ℝ)) / D : ℝ)) : ℂ) ∧
        (η : ℝ) / D ≤ (laurentEval c z).re ∧
        (laurentEval c z).re ≤ 1) := by
  intro n p η haccept hη
  classical
  let v := (regularizedConvexCoefficientsRun p η).value
  let D : ℝ := ((convexBudget p + η : ℚ) : ℝ)
  let c : Fin (n + 1) → ℝ := fun l => (v l : ℝ) / D
  have hbase := convex_run_mass_certificate n p haccept
  have hdata := convex_input_certificate n p haccept
  have hηr : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη
  have hDsum : D = (convexBudget p : ℝ) + (η : ℝ) := by
    dsimp only [D]
    rw [Rat.cast_add]
  have hD : 0 < D := by rw [hDsum]; exact add_pos hbase.2.2 hηr
  have hv : ∀ l, 0 ≤ (v l : ℝ) := by
    intro l
    dsimp only [v]
    rw [regularized_convex_coefficients_run_value]
    by_cases hl : l = 0
    · subst l
      simp only [Function.update_self, Rat.cast_add]
      exact add_nonneg (hbase.1 0) hηr.le
    · rw [Function.update_of_ne hl]
      exact hbase.1 l
  have heval (z : ℂ) (hz : ‖z‖ = 1) :
      laurentEval (fun l => (v l : ℝ)) z =
        ((convexProfile p z + (η : ℝ) : ℝ) : ℂ) :=
    regularized_convex_coefficients_run_laurent_correct n p η z hz
  have hvalue : convexProfile p 1 + (η : ℝ) = D := by
    rw [hdata.2.2.2.1, hDsum]
  have hmass : (v 0 : ℝ) +
      2 * (∑ l : Fin (n + 1), if l.val = 0 then 0 else (v l : ℝ)) = D := by
    calc
      _ = (laurentEval (fun l => (v l : ℝ)) 1).re :=
        (laurent_eval_one_mass n (fun l => (v l : ℝ))).symm
      _ = convexProfile p 1 + (η : ℝ) := by rw [heval 1 (by simp), Complex.ofReal_re]
      _ = D := hvalue
  have hc : ∀ l, 0 ≤ c l := by
    intro l
    exact div_nonneg (hv l) hD.le
  have hevalc (z : ℂ) (hz : ‖z‖ = 1) :
      laurentEval c z = ((((convexProfile p z + (η : ℝ)) / D : ℝ)) : ℂ) := by
    change laurentEval (fun l => (v l : ℝ) / D) z = _
    rw [laurent_eval_div, heval z hz, Complex.ofReal_div]
  have hmassc : c 0 + 2 * (∑ l : Fin (n + 1), if l.val = 0 then 0 else c l) = 1 := by
    calc
      _ = (laurentEval c 1).re := (laurent_eval_one_mass n c).symm
      _ = (convexProfile p 1 + (η : ℝ)) / D := by
        rw [hevalc 1 (by simp), Complex.ofReal_re]
      _ = 1 := by rw [hvalue]; exact div_self hD.ne'
  change (∀ l, 0 ≤ (v l : ℝ)) ∧
    ((v 0 : ℝ) + 2 * (∑ l : Fin (n + 1), if l.val = 0 then 0 else (v l : ℝ))) = D ∧
    0 < D ∧ (∀ l, 0 ≤ c l) ∧
    (c 0 + 2 * (∑ l : Fin (n + 1), if l.val = 0 then 0 else c l)) = 1 ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      laurentEval c z = ((((convexProfile p z + (η : ℝ)) / D : ℝ)) : ℂ) ∧
      (η : ℝ) / D ≤ (laurentEval c z).re ∧ (laurentEval c z).re ≤ 1)
  refine ⟨hv, hmass, hD, hc, hmassc, ?_⟩
  intro z hz
  have hbounds := hdata.2.2.2.2 z hz
  have hnonneg : 0 ≤ convexProfile p z := hdata.2.2.1.le.trans hbounds.1
  refine ⟨hevalc z hz, ?_, ?_⟩
  · rw [hevalc z hz, Complex.ofReal_re]
    exact div_le_div_of_nonneg_right (by linarith) hD.le
  · rw [hevalc z hz, Complex.ofReal_re]
    apply (div_le_iff₀ hD).mpr
    rw [hDsum]
    linarith [hbounds.2.1]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
