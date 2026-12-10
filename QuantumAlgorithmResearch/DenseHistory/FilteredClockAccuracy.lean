import QuantumAlgorithmResearch.DenseHistory.FilteredQuadrature
import QuantumAlgorithmResearch.DenseHistory.FilteredHamiltonian
import Mathlib.Analysis.Calculus.MeanValue
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Concepts.TrotterFormula.LieStrang

/-! Quantitative finite-clock consumers for actual Hermitian Hamiltonians. -/

set_option autoImplicit false

noncomputable section
open MeasureTheory Matrix Set
open scoped Matrix.Norms.L2Operator Interval ComplexOrder

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Orbit regularity follows from the actual conjugation derivative and operator norm. -/
theorem hamiltonian_flow_lipschitz (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (O : Matrix I I ℂ) (α : ℝ) (hα : ‖H‖ ≤ α) (s t : ℝ) :
    ‖(hamiltonianDynamics H hH).flow s O-(hamiltonianDynamics H hH).flow t O‖ ≤
      2*α*‖O‖*|s-t| := by
  have hskew := imaginary_hermitian_skew H hH
  have hnorm : ‖Complex.I • H‖ = ‖H‖ := by simp [norm_smul]
  have hcomm : ‖pfComm (Complex.I • H) O‖ ≤ 2*α*‖O‖ := by
    calc
      _ ≤ ‖(Complex.I • H)*O‖ + ‖O*(Complex.I • H)‖ := norm_sub_le _ _
      _ ≤ ‖Complex.I • H‖*‖O‖ + ‖O‖*‖Complex.I • H‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ α*‖O‖ + ‖O‖*α := by rw [hnorm]; gcongr
      _ = _ := by ring
  have hd (u : ℝ) := pfConjExp_hasDerivAt (Complex.I • H) O u
  have hb (u : ℝ) : ‖pfConjExp (Complex.I • H) (pfComm (Complex.I • H) O) u‖ ≤ 2*α*‖O‖ :=
    (pfConjExp_norm_skew _ _ u hskew).trans hcomm
  change ‖pfConjExp (Complex.I • H) O s - pfConjExp (Complex.I • H) O t‖ ≤
    2*α*‖O‖*|s-t|
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := (Set.univ : Set ℝ))
      (fun u _ => (hd u).hasDerivWithinAt) (fun u _ => hb u)
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (mem_univ t) (mem_univ s)

/-- The local original window versus the actual finite polynomial clock, with no `hquad` input. -/
theorem hamiltonian_polynomial_window_error (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (O : Matrix I I ℂ) (N m d : ℕ) (hN : 0 < N) (hd : Odd d)
    (γ g T S α : ℝ) (hγ : 0 ≤ γ) (hγg : γ ≤ g) (hT : 0 ≤ T) (hS : 0 < S) (hα : ‖H‖ ≤ α) :
    ‖(hamiltonianDynamics H hH).windowEstimate (Clock.scaledSincKernel m γ S) T S O-
      Clock.polynomialClock (hamiltonianDynamics H hH) N m d g T S O‖ ≤
        ((g-γ)+g*((m+1+2*α*S)/N+(2*m : ℕ)*
          ((2 : ℝ)^(2*d+2)/(Nat.factorial (2*d+3) : ℝ))))*(T+2*S)*‖O‖ :=
  Clock.scaledSinc_polynomialClock_error (hamiltonianDynamics H hH) N m d hN hd
    γ g T S α hγ hγg hT hS ((norm_nonneg H).trans hα) O
    (hamiltonian_flow_lipschitz H hH O α hα)

/-- Original mixed-state integral to the local polynomial clock, now with explicit finite errors.
The full kernel integral and stationarity, and the full/cut locality bound, remain separate inputs. -/
theorem hamiltonian_local_polynomial_clock_budget
    (H K : Matrix I I ℂ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (O ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1)
    (N m d : ℕ) (hN : 0 < N) (hd : Odd d) (γ g T S α ζ : ℝ)
    (hγ : 0 ≤ γ) (hγg : γ ≤ g) (hT : 0 ≤ T) (hS : 0 < S) (hα : ‖K‖ ≤ α) (hζ : 0 ≤ ζ)
    (hki : Integrable (Clock.scaledSincKernel m γ S))
    (hk1 : ∫ s, Clock.scaledSincKernel m γ S s = 1)
    (hstationary : ∀ t, (hamiltonianDynamics H hH).flow t
      ((hamiltonianDynamics H hH).fullFilter (Clock.scaledSincKernel m γ S) O) =
        (hamiltonianDynamics H hH).fullFilter (Clock.scaledSincKernel m γ S) O)
    (hloc : ∀ t, |t| ≤ T+S →
      ‖(hamiltonianDynamics H hH).flow t O-(hamiltonianDynamics K hK).flow t O‖ ≤ ζ) :
    |(∫ t in 0..T, (Matrix.trace ((hamiltonianDynamics H hH).flow t O*ρ)).re)-
      (Matrix.trace (Clock.polynomialClock (hamiltonianDynamics K hK) N m d g T S O*ρ)).re| ≤
        3*T*(1-Dynamics.windowMass (Clock.scaledSincKernel m γ S) S)*‖O‖ + (T+2*S)*ζ +
          ((g-γ)+g*((m+1+2*α*S)/N+(2*m : ℕ)*
            ((2 : ℝ)^(2*d+2)/(Nat.factorial (2*d+3) : ℝ))))*(T+2*S)*‖O‖ := by
  have hk0 : ∀ s, 0 ≤ Clock.scaledSincKernel m γ S s := by
    intro s
    dsimp [Clock.scaledSincKernel, Clock.sincPower]
    exact mul_nonneg (div_nonneg hγ (by positivity)) (Even.pow_nonneg ⟨m, by omega⟩ _)
  exact hamiltonian_local_clock_budget H K hH hK O ρ hρ ht (Clock.scaledSincKernel m γ S)
    (Clock.scaledSincKernel_continuous m γ S) hki hk0 hk1 N (Clock.polynomialWeight N m d)
    g T S ζ _ hT hS.le hζ hstationary hloc
    (hamiltonian_polynomial_window_error K hK O N m d hN hd γ g T S α hγ hγg hT hS hα)

end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution
