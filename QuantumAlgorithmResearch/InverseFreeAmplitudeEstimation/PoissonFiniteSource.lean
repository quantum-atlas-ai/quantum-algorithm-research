import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonClock
import Qatlib.Concepts.MpsAdaptation.MpsTransfer.UnitaryMoments
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MpsAdaptation.MpsTransfer

/-! # A finite hidden phase source with exact truncated Poisson moments

The source is produced from a literal finite unitary, not from assumed Fourier
moments. The same sampled phase is used in both powers. Only degrees at most
N+1 are certified; no infinite-horizon, adaptive-execution or query lower bound
is asserted by this module.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical

/-- A unit phase cancels between two nonnegative powers. -/
theorem phase_power_cross_of_le (z : ℂ) (hz : ‖z‖=1)
    (a b : ℕ) (hab : a ≤ b) : star (z^a)*z^b=z^(b-a) := by
  have hu : star z*z=(1:ℂ) := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, hz]
    norm_num
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add, ← mul_assoc, star_pow, ← mul_pow, hu]
  simp

/-- Literal clock and actual unitary spectral weights supply positive moments. -/
theorem poisson_finite_positive_moments (N : ℕ) (s : ℝ) (hs : |s| ≤ 1) :
    ∃ (p : FinDist (Fin (N+2))) (z : Fin (N+2) → ℂ),
      (∀ j, ‖z j‖=1) ∧ ∀ t : ℕ, t ≤ N+1 →
        ∑ j, (p.prob j : ℂ)*z j^t=(s:ℂ)^t := by
  obtain ⟨p,z,hz,hm⟩ := unitary_coordinate_moments (poissonClock N s)
    (poissonClock_unitary N s hs) 0
  exact ⟨p,z,hz,fun t ht => (hm t).trans (poissonClock_return N s t ht)⟩

/-- The produced finite source has the entire low-degree sesquilinear Gram law. -/
theorem poisson_finite_source (N : ℕ) (s : ℝ) (hs : |s| ≤ 1) :
    ∃ (p : FinDist (Fin (N+2))) (z : Fin (N+2) → ℂ),
      (∀ j, ‖z j‖=1) ∧
      ∀ a b : ℕ, a ≤ N+1 → b ≤ N+1 →
        ∑ j, (p.prob j : ℂ)*star (z j^a)*z j^b =
          (s:ℂ)^(a-b+(b-a)) := by
  obtain ⟨p,z,hz,hm⟩ := poisson_finite_positive_moments N s hs
  refine ⟨p,z,hz,?_⟩
  intro a b ha hb
  by_cases hab : a ≤ b
  · have he (j : Fin (N+2)) :
        (p.prob j : ℂ)*star (z j^a)*z j^b = (p.prob j : ℂ)*z j^(b-a) := by
      rw [mul_assoc, phase_power_cross_of_le (z j) (hz j) a b hab]
    simp_rw [he]
    rw [hm (b-a) (by omega), Nat.sub_eq_zero_of_le hab, zero_add]
  · have hba : b ≤ a := by omega
    have he (j : Fin (N+2)) : star (z j^a)*z j^b=star (z j^(a-b)) := by
      have h := congrArg star (phase_power_cross_of_le (z j) (hz j) b a hba)
      simpa [star_mul, mul_comm] using h
    simp_rw [mul_assoc, he]
    have hs' : (∑ j, (p.prob j : ℂ)*star (z j^(a-b))) =
        star (∑ j, (p.prob j : ℂ)*z j^(a-b)) := by
      simp [map_sum, star_mul, mul_comm]
    rw [hs', hm (a-b) (by omega), Nat.sub_eq_zero_of_le hba, add_zero]
    simp

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
