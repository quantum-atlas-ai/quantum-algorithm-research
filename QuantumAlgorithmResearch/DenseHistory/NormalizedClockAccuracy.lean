import QuantumAlgorithmResearch.DenseHistory.SincKernel
import QuantumAlgorithmResearch.DenseHistory.FilteredClockAccuracy
set_option backward.isDefEq.respectTransparency false
/-! Original mixed-state integral with a proved normalized kernel and explicit tail.
The remaining stationarity and locality premises are not supplied by normalization. -/

set_option autoImplicit false

noncomputable section
open MeasureTheory Matrix Set
open scoped Matrix.Norms.L2Operator Interval ComplexOrder

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The original mixed-state time integral, with explicit kernel and finite-clock error terms.
This consumes the analytic normalizer `4/A_m`; its finite rational producer is separate. -/
theorem hamiltonian_normalized_polynomial_clock_budget
    (H K : Matrix I I ℂ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (O ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1)
    (N m d : ℕ) (hN : 0 < N) (hm : 1 ≤ m) (hd : Odd d) (g T S α ζ : ℝ)
    (hg : Clock.sincNormalizer m ≤ g) (hT : 0 ≤ T) (hS : 0 < S)
    (hα : ‖K‖ ≤ α) (hζ : 0 ≤ ζ)
    (hstationary : ∀ t, (hamiltonianDynamics H hH).flow t
      ((hamiltonianDynamics H hH).fullFilter
        (Clock.scaledSincKernel m (Clock.sincNormalizer m) S) O) =
      (hamiltonianDynamics H hH).fullFilter
        (Clock.scaledSincKernel m (Clock.sincNormalizer m) S) O)
    (hloc : ∀ t, |t| ≤ T+S →
      ‖(hamiltonianDynamics H hH).flow t O-(hamiltonianDynamics K hK).flow t O‖ ≤ ζ) :
    |(∫ t in 0..T, (Matrix.trace ((hamiltonianDynamics H hH).flow t O*ρ)).re)-
      (Matrix.trace (Clock.polynomialClock (hamiltonianDynamics K hK) N m d g T S O*ρ)).re| ≤
        (9*T/(4 : ℝ)^m)*‖O‖ + (T+2*S)*ζ +
          ((g-Clock.sincNormalizer m)+g*((m+1+2*α*S)/N+(2*m : ℕ)*
            ((2 : ℝ)^(2*d+2)/(Nat.factorial (2*d+3) : ℝ))))*(T+2*S)*‖O‖ := by
  have h := hamiltonian_local_polynomial_clock_budget H K hH hK O ρ hρ ht N m d hN hd
    (Clock.sincNormalizer m) g T S α ζ (Clock.sincNormalizer_pos m hm).le hg hT hS hα hζ
    (Clock.scaledSincKernel_integrable m hm _ S (ne_of_gt hS))
    (Clock.normalizedSincKernel_integral m hm S hS) hstationary hloc
  apply h.trans
  apply add_le_add _ (le_refl _)
  apply add_le_add _ (le_refl _)
  calc
    _ ≤ 3*T*(3/(4 : ℝ)^m)*‖O‖ := by
      gcongr
      exact Clock.normalizedSincKernel_tail m hm S hS
    _ = (9*T/(4 : ℝ)^m)*‖O‖ := by ring

/-- The identity mode is preserved by the actual normalized filter. -/
theorem hamiltonian_normalized_filter_identity (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (m : ℕ) (hm : 1 ≤ m) (S : ℝ) (hS : 0 < S) :
    (hamiltonianDynamics H hH).fullFilter
      (Clock.scaledSincKernel m (Clock.sincNormalizer m) S) 1 = 1 := by
  simp only [Dynamics.fullFilter, hamiltonian_identity_stationary]
  rw [integral_smul_const, Clock.normalizedSincKernel_integral m hm S hS, one_smul]

end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution
