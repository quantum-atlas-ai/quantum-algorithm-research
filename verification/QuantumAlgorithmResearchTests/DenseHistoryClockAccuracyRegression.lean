import QuantumAlgorithmResearch.DenseHistory.FilteredClockAccuracy
set_option backward.isDefEq.respectTransparency false
/-! Literal consumers for midpoint, polynomial and physical clock accuracy.
The final type contains no quadrature or orbit-regularity premise. It retains
the separate kernel integral, stationary-filter and full/cut locality inputs. -/

set_option autoImplicit false

noncomputable section
open MeasureTheory Matrix Set
open scoped BigOperators Interval Matrix.Norms.L2Operator ComplexOrder
open QuantumAlgorithmResearch.DenseHistory.FilteredEvolution

namespace QuantumAlgorithmResearchTests.DenseHistoryClockAccuracyRegression

example : ‖(∫ t in (0 : ℝ)..1, |t-1/2|)-Clock.midpointMean 1 (fun t : ℝ => |t-1/2|)‖ = 1/4 := by
  have h := Clock.integral_midpoint_distance 0 1 (by norm_num)
  norm_num at h
  norm_num [Clock.midpointMean, Clock.midpoint, h, Fin.sum_univ_succ]

example : Clock.sincPolynomial 1 (-2) = 1/3 ∧ Clock.sincPolynomial 1 2 = 1/3 := by
  norm_num [Clock.sincPolynomial, Finset.sum_range_succ]

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E) (hf : Continuous f) (N : ℕ) (hN : 0 < N) (L : ℝ)
    (hL : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖f s-f t‖ ≤ L*|s-t|) :
    ‖(∫ t in (0 : ℝ)..1, f t) - (N : ℝ)⁻¹ • ∑ j : Fin N, f (((j : ℝ)+1/2)/N)‖ ≤
      L/(4*N) := Clock.midpointMean_error f hf N hN L hL

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℝ → ℝ → E) (hF : Continuous F.uncurry) (N : ℕ) (hN : 0 < N) (Lu Lv : ℝ)
    (hu : ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      ‖F u v-F u' v‖ ≤ Lu*|u-u'|)
    (hv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, ∀ v' ∈ Icc (0 : ℝ) 1,
      ‖F u v-F u v'‖ ≤ Lv*|v-v'|) :
    ‖(∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, F u v) -
      (N : ℝ)⁻¹ • ∑ j : Fin N, (N : ℝ)⁻¹ • ∑ l : Fin N,
        F (((j : ℝ)+1/2)/N) (((l : ℝ)+1/2)/N)‖ ≤ (Lu+Lv)/(4*N) :=
  Clock.midpointMean₂_error F hF N hN Lu Lv hu hv

example (d : ℕ) (hd : Odd d) (u : ℝ) (hu : |u| ≤ 2) :
    1/3 ≤ (∑ r ∈ Finset.range (d+1), ((-1 : ℝ)^r/(Nat.factorial (2*r+1) : ℝ))*u^(2*r)) ∧
      (∑ r ∈ Finset.range (d+1), ((-1 : ℝ)^r/(Nat.factorial (2*r+1) : ℝ))*u^(2*r)) ≤ Real.sinc u :=
  Clock.sincPolynomial_range d hd u hu

example (N m d : ℕ) (hN : 0 < N) (hd : Odd d) (j : Fin N) :
    |Clock.polynomialWeight N m d j| ≤ 1 ∧
      |Clock.polynomialWeight N m d j-Real.sinc (4*(((j : ℝ)+1/2)/N)-2)^(2*m)| ≤
        (2*m : ℕ)*((2 : ℝ)^(2*d+2)/(Nat.factorial (2*d+3) : ℝ)) :=
  ⟨Clock.polynomialWeight_abs N m d hN hd j, Clock.polynomialWeight_error N m d hN hd j⟩

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a : Dynamics E) (x : E) :
    (∫ t in (0 : ℝ)..(-1), a.flow t x) = -(∫ v in (0 : ℝ)..1, a.flow (-v) x) := by
  have h := Clock.timeIntegral_unit a (-1) x
  dsimp [Dynamics.timeIntegral] at h
  simpa using h

variable {I : Type} [Fintype I] [DecidableEq I]

example (H : Matrix I I ℂ) (hH : H.IsHermitian) (O : Matrix I I ℂ)
    (α : ℝ) (hα : ‖H‖ ≤ α) (s t : ℝ) :
    ‖NormedSpace.exp (s • (Complex.I • H))*O*NormedSpace.exp ((-s) • (Complex.I • H))-
      NormedSpace.exp (t • (Complex.I • H))*O*NormedSpace.exp ((-t) • (Complex.I • H))‖ ≤
        2*α*‖O‖*|s-t| := hamiltonian_flow_lipschitz H hH O α hα s t

example (H K : Matrix I I ℂ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (O ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1)
    (N m d : ℕ) (hN : 0 < N) (hd : Odd d) (γ g T S α ζ : ℝ)
    (hγ : 0 ≤ γ) (hγg : γ ≤ g) (hT : 0 ≤ T) (hS : 0 < S) (hα : ‖K‖ ≤ α) (hζ : 0 ≤ ζ)
    (hki : Integrable (fun s : ℝ => γ/(2*S)*Real.sinc (2*s/S)^(2*m)))
    (hk1 : (∫ s : ℝ, γ/(2*S)*Real.sinc (2*s/S)^(2*m)) = 1)
    (hD : ∀ t, (hamiltonianDynamics H hH).flow t
      (∫ s : ℝ, (γ/(2*S)*Real.sinc (2*s/S)^(2*m)) • (hamiltonianDynamics H hH).flow s O) =
      ∫ s : ℝ, (γ/(2*S)*Real.sinc (2*s/S)^(2*m)) • (hamiltonianDynamics H hH).flow s O)
    (hcut : ∀ t, |t| ≤ T+S →
      ‖(hamiltonianDynamics H hH).flow t O-(hamiltonianDynamics K hK).flow t O‖ ≤ ζ) :
    |(∫ t in 0..T, (Matrix.trace
      ((NormedSpace.exp (t • (Complex.I • H))*O*NormedSpace.exp ((-t) • (Complex.I • H)))*ρ)).re) -
      (Matrix.trace (Clock.polynomialClock (hamiltonianDynamics K hK) N m d g T S O*ρ)).re| ≤
        3*T*(1-(∫ s in -S..S, γ/(2*S)*Real.sinc (2*s/S)^(2*m)))*‖O‖ + (T+2*S)*ζ +
          ((g-γ)+g*((m+1+2*α*S)/N+(2*m : ℕ)*
            ((2 : ℝ)^(2*d+2)/(Nat.factorial (2*d+3) : ℝ))))*(T+2*S)*‖O‖ :=
  hamiltonian_local_polynomial_clock_budget H K hH hK O ρ hρ ht N m d hN hd
    γ g T S α ζ hγ hγg hT hS hα hζ hki hk1 hD hcut

/-- A concrete nonempty register and a finite parameter choice, without normalization premises. -/
example (O : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖(hamiltonianDynamics 0 Matrix.isHermitian_zero).windowEstimate
      (Clock.scaledSincKernel 2 1 1) 1 1 O -
      Clock.polynomialClock (hamiltonianDynamics 0 Matrix.isHermitian_zero) 64 2 3 1 1 1 O‖ ≤
        (1/6 : ℝ)*‖O‖ := by
  have h := hamiltonian_polynomial_window_error (0 : Matrix (Fin 2) (Fin 2) ℂ)
    Matrix.isHermitian_zero O 64 2 3 (by norm_num) (by decide)
    1 1 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp)
  norm_num at h
  nlinarith [norm_nonneg O]

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Dynamics E) (N m d : ℕ) (g S : ℝ) (x : E) :
    Clock.polynomialClock a N m d g 0 S x = 0 := by
  simp [Clock.polynomialClock, Clock.weightedFilteredClock]

#print axioms Clock.midpointMean₂_error
#print axioms Clock.sincPolynomial_range
#print axioms Clock.polynomialWeight_error
#print axioms Clock.scaledSinc_polynomialClock_error
#print axioms hamiltonian_flow_lipschitz
#print axioms hamiltonian_local_polynomial_clock_budget

end QuantumAlgorithmResearchTests.DenseHistoryClockAccuracyRegression
