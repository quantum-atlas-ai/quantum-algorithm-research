import QuantumAlgorithmResearch.DenseHistory.BohrGapFilter
set_option backward.isDefEq.respectTransparency false
/-! Literal Fourier and physical consumers of the original projector-gap promise.
The cutoff test includes its endpoints, and the diagonal matrix test retains an
off-diagonal coupling inside a degenerate energy eigenspace. -/

set_option autoImplicit false

noncomputable section
open MeasureTheory Matrix Set
open scoped BigOperators Interval Matrix.Norms.L2Operator ComplexOrder FourierTransform
open QuantumAlgorithmResearch.DenseHistory.FilteredEvolution

namespace QuantumAlgorithmResearchTests.DenseHistoryBohrGapRegression

example (ξ : ℝ) : 𝓕 Clock.tent ξ = (Real.sinc (Real.pi*ξ) : ℂ)^2 := congrFun Clock.fourier_tent ξ

example (m : ℕ) (hm : 1 ≤ m) (γ S : ℝ) (hS : 0 < S) :
    (∫ s : ℝ, (Clock.scaledSincKernel m γ S s : ℂ)*
      Complex.exp (((((4*m : ℝ)/S)*s : ℝ) : ℂ)*Complex.I)) = 0 ∧
    (∫ s : ℝ, (Clock.scaledSincKernel m γ S s : ℂ)*
      Complex.exp ((((-((4*m : ℝ)/S))*s : ℝ) : ℂ)*Complex.I)) = 0 := by
  have hcut : 0 ≤ (4*m : ℝ)/S := by positivity
  constructor
  · exact Clock.scaledSincKernel_angular_zero m hm γ S _ hS (by rw [abs_of_nonneg hcut])
  · exact Clock.scaledSincKernel_angular_zero m hm γ S _ hS (by rw [abs_neg, abs_of_nonneg hcut])

variable {I : Type} [Fintype I] [DecidableEq I]

example (H : Matrix I I ℂ) (hH : H.IsHermitian) (E : ℝ) :
    (energyProjector H hH E).IsHermitian ∧
      energyProjector H hH E*energyProjector H hH E = energyProjector H hH E ∧
      H*energyProjector H hH E = (E : ℂ) • energyProjector H hH E :=
  ⟨energyProjector_hermitian H hH E, energyProjector_idempotent H hH E,
    energyProjector_eigenvalue H hH E⟩

example (H : Matrix I I ℂ) (hH : H.IsHermitian) (O : Matrix I I ℂ)
    (m : ℕ) (hm : 1 ≤ m) (S Δ : ℝ) (hS : 0 < S) (hcut : (4*m : ℝ)/S ≤ Δ)
    (hgap : ∀ E F : ℝ, 0 < |E-F| → |E-F| < Δ → energyProjector H hH E*O*energyProjector H hH F = 0)
    (j k : I) :
    spectralCoordinates H hH
      (∫ s : ℝ, Clock.scaledSincKernel m (Clock.sincNormalizer m) S s •
        (NormedSpace.exp (s • (Complex.I • H))*O*NormedSpace.exp ((-s) • (Complex.I • H)))) j k =
      if hH.eigenvalues j = hH.eigenvalues k then spectralCoordinates H hH O j k else 0 :=
  normalizedFilter_spectral_entries H hH O m hm S Δ hS hcut hgap j k

example (H K : Matrix I I ℂ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (O ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1)
    (N m d : ℕ) (hN : 0 < N) (hm : 1 ≤ m) (hd : Odd d) (Δ g T α ζ : ℝ)
    (hΔ : 0 < Δ) (hg : 4/(∫ u : ℝ, Real.sinc u^(2*m)) ≤ g) (hT : 0 ≤ T)
    (hα : ‖K‖ ≤ α) (hζ : 0 ≤ ζ)
    (hgap : ∀ E F : ℝ, 0 < |E-F| → |E-F| < Δ → energyProjector H hH E*O*energyProjector H hH F = 0)
    (hcut : ∀ t, |t| ≤ T+(4*m : ℝ)/Δ →
      ‖(hamiltonianDynamics H hH).flow t O-(hamiltonianDynamics K hK).flow t O‖ ≤ ζ) :
    let S := (4*m : ℝ)/Δ
    |(∫ t in 0..T, (Matrix.trace
      ((NormedSpace.exp (t • (Complex.I • H))*O*NormedSpace.exp ((-t) • (Complex.I • H)))*ρ)).re)-
      (Matrix.trace (Clock.polynomialClock (hamiltonianDynamics K hK) N m d g T S O*ρ)).re| ≤
        (9*T/(4 : ℝ)^m)*‖O‖ + (T+2*S)*ζ +
          ((g-4/(∫ u : ℝ, Real.sinc u^(2*m)))+g*((m+1+2*α*S)/N+(2*m : ℕ)*
            ((2 : ℝ)^(2*d+2)/(Nat.factorial (2*d+3) : ℝ))))*(T+2*S)*‖O‖ :=
  hamiltonian_bohrGap_polynomial_clock_budget H K hH hK O ρ hρ ht N m d hN hm hd
    Δ g T α ζ hΔ hg hT hα hζ hgap hcut

private def entryCLM (j k : I) : Matrix I I ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A j k
      map_add' := by intro A B; rfl
      map_smul' := by intro c A; rfl }

private theorem diagonal_filter_entry (d : I → ℝ)
    (hd : (Matrix.diagonal (fun i => (d i : ℂ))).IsHermitian) (O : Matrix I I ℂ)
    (j l : I) :
    ((hamiltonianDynamics (Matrix.diagonal (fun i => (d i : ℂ))) hd).fullFilter
      (Clock.scaledSincKernel 2 (Clock.sincNormalizer 2) 8) O) j l =
      (∫ s : ℝ, (Clock.scaledSincKernel 2 (Clock.sincNormalizer 2) 8 s : ℂ)*
        Complex.exp (((s*(d j-d l) : ℝ) : ℂ)*Complex.I))*O j l := by
  let a := hamiltonianDynamics (Matrix.diagonal (fun i => (d i : ℂ))) hd
  let k := Clock.scaledSincKernel 2 (Clock.sincNormalizer 2) 8
  have hi := a.integrable_filter k (Clock.scaledSincKernel_continuous 2 _ 8)
      (Clock.scaledSincKernel_integrable 2 (by decide) _ 8 (by norm_num))
      (fun s => mul_nonneg (div_nonneg (Clock.sincNormalizer_pos 2 (by decide)).le (by norm_num))
        (Clock.sincPower_nonneg 2 _)) O
  change entryCLM j l (∫ s : ℝ, k s • a.flow s O) = _
  calc
    _ = ∫ s : ℝ, entryCLM j l (k s • a.flow s O) := ((entryCLM j l).integral_comp_comm hi).symm
    _ = _ := by
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [] with s
      rw [map_smul]
      change k s • a.flow s O j l = _
      rw [diagonal_hamiltonian_flow_entry, Complex.real_smul]
      ring

def levels : Fin 3 → ℝ := ![0, 0, 1]

def coupledObservable : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1/2, 1/2; 1/2, 0, 0; 1/2, 0, 0]

theorem levels_hermitian : (Matrix.diagonal (fun i => (levels i : ℂ))).IsHermitian := by
  simp [Matrix.isHermitian_diagonal_iff, isSelfAdjoint_iff]

/-- The degenerate off-diagonal survives; the gap endpoint coupling disappears. -/
example :
    let A := (hamiltonianDynamics (Matrix.diagonal (fun i => (levels i : ℂ))) levels_hermitian).fullFilter
      (Clock.scaledSincKernel 2 (Clock.sincNormalizer 2) 8) coupledObservable
    A 0 1 = 1/2 ∧ A 0 2 = 0 := by
  dsimp only
  constructor
  · rw [diagonal_filter_entry]
    norm_num [levels, coupledObservable, integral_complex_ofReal,
      Clock.normalizedSincKernel_integral 2 (by decide) 8 (by norm_num)]
  · rw [diagonal_filter_entry]
    have hz := Clock.scaledSincKernel_angular_zero 2 (by decide) (Clock.sincNormalizer 2) 8 (-1)
      (by norm_num) (by norm_num)
    norm_num [levels, coupledObservable] at *
    simpa using congrArg (fun z : ℂ => z*(1/2)) hz

#print axioms Clock.fourier_tent
#print axioms Clock.scaledSincKernel_angular_zero
#print axioms observableBohrGap_iff
#print axioms normalizedFilter_stationary_of_bohrGap
#print axioms hamiltonian_bohrGap_polynomial_clock_budget

end QuantumAlgorithmResearchTests.DenseHistoryBohrGapRegression
