import Qatlib.Concepts.MonteCarloMean.FinDistBounds.Estimator
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-!
# Finite concentration of the Poisson phase mean

The source supplies a finite distribution of unit phases whose complex mean
is the real scalar `s`. The existing product-record law `FinDist.probOf` and
real empirical second moments give the exact complex mean-square error
`(1 - s²) / n`. A finite weighted Markov estimate then gives the probability
of the closed error ball. Both statistical conclusions require `0 < n`.

This module consumes the source's first-moment identity; it does not impose
measurability or introduce a separate sampling law.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open scoped Classical BigOperators

/-- The empirical complex phase mean on the existing finite sample records. -/
noncomputable def poissonPhaseMean {X : Type*} {n : ℕ}
    (z : X → ℂ) (omega : Fin n → X) : ℂ :=
  (∑ j, z (omega j)) / (n : ℂ)

private theorem poissonPhaseMean_components {X : Type*} {n : ℕ}
    (z : X → ℂ) (omega : Fin n → X) :
    (poissonPhaseMean z omega).re = Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg (fun j => (z j).re) omega ∧
      (poissonPhaseMean z omega).im = Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg (fun j => (z j).im) omega := by
  simp [poissonPhaseMean, Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg, ← Complex.ofReal_natCast]

private theorem poisson_phase_component_variance {X : Type*}
    [Fintype X] [DecidableEq X] (p : FinDist X) (z : X → ℂ) (s : ℝ)
    (hz : ∀ j, ‖z j‖ = 1)
    (hre : p.expect (fun j => (z j).re) = s)
    (him : p.expect (fun j => (z j).im) = 0) :
    p.variance (fun j => (z j).re) + p.variance (fun j => (z j).im) = 1 - s ^ 2 := by
  have hunit (j : X) : (z j).re ^ 2 + (z j).im ^ 2 = 1 := by
    calc
      (z j).re ^ 2 + (z j).im ^ 2 = Complex.normSq (z j) := by
        simp only [Complex.normSq_apply, pow_two]
      _ = 1 := by rw [Complex.normSq_eq_norm_sq, hz j, one_pow]
  have hterm (j : X) :
      p.prob j * ((z j).re - s) ^ 2 + p.prob j * (z j).im ^ 2 =
        p.prob j - 2 * s * (p.prob j * (z j).re) + s ^ 2 * p.prob j := by
    calc
      _ = p.prob j * ((z j).re ^ 2 + (z j).im ^ 2) -
          2 * s * (p.prob j * (z j).re) + s ^ 2 * p.prob j := by ring
      _ = _ := by rw [hunit, mul_one]
  unfold Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.variance
  rw [hre, him]
  simp only [sub_zero, Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.expect, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [p.sum_one, mul_one]
  change 1 - 2 * s * p.expect (fun j => (z j).re) + s ^ 2 = 1 - s ^ 2
  rw [hre]
  ring

/-- Exact complex mean-square error for a positive number of independent
finite unit-phase samples with real mean `s`. -/
theorem poisson_phase_mean_square {X : Type*} [Fintype X] [DecidableEq X]
    (p : FinDist X) (z : X → ℂ) (s : ℝ) (hz : ∀ j, ‖z j‖ = 1)
    (hs : (∑ j, (p.prob j : ℂ) * z j) = (s : ℂ)) (n : ℕ) (hn : 0 < n) :
    (∑ omega : Fin n → X,
      p.probOf omega * ‖poissonPhaseMean z omega - (s : ℂ)‖ ^ 2) =
      (1 - s ^ 2) / (n : ℝ) := by
  have hre : p.expect (fun j => (z j).re) = s := by
    simpa [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.expect, Complex.mul_re] using congrArg Complex.re hs
  have him : p.expect (fun j => (z j).im) = 0 := by
    simpa [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.expect, Complex.mul_im] using congrArg Complex.im hs
  have herr (omega : Fin n → X) :
      ‖poissonPhaseMean z omega - (s : ℂ)‖ ^ 2 =
        (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg (fun j => (z j).re) omega - p.expect (fun j => (z j).re)) ^ 2 +
        (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg (fun j => (z j).im) omega - p.expect (fun j => (z j).im)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      (poissonPhaseMean_components z omega).1, (poissonPhaseMean_components z omega).2,
      Complex.ofReal_re, Complex.ofReal_im, hre, him, sub_zero, pow_two]
  calc
    (∑ omega : Fin n → X,
        p.probOf omega * ‖poissonPhaseMean z omega - (s : ℂ)‖ ^ 2) =
        (∑ omega : Fin n → X, p.probOf omega *
          (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg (fun j => (z j).re) omega - p.expect (fun j => (z j).re)) ^ 2) +
        (∑ omega : Fin n → X, p.probOf omega *
          (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg (fun j => (z j).im) omega - p.expect (fun j => (z j).im)) ^ 2) := by
      simp_rw [herr, mul_add]
      rw [Finset.sum_add_distrib]
    _ = (p.variance (fun j => (z j).re) + p.variance (fun j => (z j).im)) /
        (n : ℝ) := by
      rw [p.expect_avg_sub_sq _ hn, p.expect_avg_sub_sq _ hn, add_div]
    _ = (1 - s ^ 2) / (n : ℝ) := by
      rw [poisson_phase_component_variance p z s hz hre him]

/-- The closed error ball has the finite Chebyshev lower bound, obtained from
the exact complex second moment without a coordinate union bound. -/
theorem poisson_phase_concentration {X : Type*} [Fintype X] [DecidableEq X]
    (p : FinDist X) (z : X → ℂ) (s : ℝ) (hz : ∀ j, ‖z j‖ = 1)
    (hs : (∑ j, (p.prob j : ℂ) * z j) = (s : ℂ)) (n : ℕ) (hn : 0 < n)
    (r : ℝ) (hr : 0 < r) :
    1 - (1 - s ^ 2) / ((n : ℝ) * r ^ 2) ≤
      p.probEvent (fun omega : Fin n → X =>
        ‖poissonPhaseMean z omega - (s : ℂ)‖ ≤ r) := by
  have hnn (omega : Fin n → X) : 0 ≤ p.probOf omega :=
    Finset.prod_nonneg (fun j _ => p.nonneg (omega j))
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hmarkov :
      r ^ 2 * p.probEvent (fun omega : Fin n → X =>
        r < ‖poissonPhaseMean z omega - (s : ℂ)‖) ≤ (1 - s ^ 2) / (n : ℝ) := by
    unfold Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.probEvent
    rw [Finset.mul_sum]
    calc
      (∑ omega ∈ Finset.univ.filter (fun omega : Fin n → X =>
          r < ‖poissonPhaseMean z omega - (s : ℂ)‖), r ^ 2 * p.probOf omega) ≤
          ∑ omega ∈ Finset.univ.filter (fun omega : Fin n → X =>
            r < ‖poissonPhaseMean z omega - (s : ℂ)‖),
            p.probOf omega * ‖poissonPhaseMean z omega - (s : ℂ)‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro omega homega
        have hbad : r < ‖poissonPhaseMean z omega - (s : ℂ)‖ :=
          (Finset.mem_filter.mp homega).2
        have hsq : r ^ 2 ≤ ‖poissonPhaseMean z omega - (s : ℂ)‖ ^ 2 := by
          nlinarith [norm_nonneg (poissonPhaseMean z omega - (s : ℂ))]
        rw [mul_comm (r ^ 2) (p.probOf omega)]
        exact mul_le_mul_of_nonneg_left hsq (hnn omega)
      _ ≤ ∑ omega : Fin n → X,
          p.probOf omega * ‖poissonPhaseMean z omega - (s : ℂ)‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun omega _ _ => mul_nonneg (hnn omega) (sq_nonneg _))
      _ = (1 - s ^ 2) / (n : ℝ) := poisson_phase_mean_square p z s hz hs n hn
  have htail :
      p.probEvent (fun omega : Fin n → X =>
        r < ‖poissonPhaseMean z omega - (s : ℂ)‖) ≤
        (1 - s ^ 2) / ((n : ℝ) * r ^ 2) := by
    rw [← div_div]
    apply (le_div_iff₀ hr2).mpr
    simpa only [mul_comm] using hmarkov
  have hsplit :
      p.probEvent (fun omega : Fin n → X =>
        ‖poissonPhaseMean z omega - (s : ℂ)‖ ≤ r) +
      p.probEvent (fun omega : Fin n → X =>
        r < ‖poissonPhaseMean z omega - (s : ℂ)‖) = 1 := by
    have hcompl :
        p.probEvent (fun omega : Fin n → X =>
          ‖poissonPhaseMean z omega - (s : ℂ)‖ ≤ r) +
        p.probEvent (fun omega : Fin n → X =>
          ¬ ‖poissonPhaseMean z omega - (s : ℂ)‖ ≤ r) = 1 := by
      unfold Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.probEvent
      rw [Finset.sum_filter_add_sum_filter_not]
      exact p.sum_probOf n
    simpa only [not_le] using hcompl
  linarith

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
