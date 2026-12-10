import QuantumAlgorithmResearch.DenseHistory.FilteredHamiltonian
set_option backward.isDefEq.respectTransparency false
/-! Independent literal consumers of the stationary-filter and local-clock bridge.
The spectral stationarity and local quadrature premises are intentionally visible.
All matrix bounds in this file use the Euclidean operator norm. -/

set_option autoImplicit false

noncomputable section
open MeasureTheory Matrix
open scoped BigOperators Interval Matrix.Norms.L2Operator ComplexOrder
open QuantumAlgorithmResearch.DenseHistory.FilteredEvolution

namespace QuantumAlgorithmResearchTests.DenseHistoryFilteredRegression

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a : Dynamics E) (k : ℝ → ℝ) (hk : Continuous k) (T S : ℝ) (x : E) :
    a.flow T (-(∫ s in -S..S, k s • (∫ t in 0..s, a.flow t x))) -
      (-(∫ s in -S..S, k s • (∫ t in 0..s, a.flow t x))) =
      (∫ s in -S..S, k s) • (∫ t in 0..T, a.flow t x) -
        (∫ t in 0..T, a.flow t (∫ s in -S..S, k s • a.flow s x)) :=
  a.window_endpoint k hk T S x

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a : Dynamics E) (k : ℝ → ℝ) (hk : Continuous k) (hki : Integrable k)
    (hk0 : ∀ s, 0 ≤ k s) (hk1 : ∫ s, k s = 1) (T S : ℝ) (hS : 0 ≤ S) (x : E)
    (hD : ∀ t, a.flow t (∫ s, k s • a.flow s x) = ∫ s, k s • a.flow s x) :
    ‖(∫ t in 0..T, a.flow t x) -
      (T • (∫ s in -S..S, k s • a.flow s x) +
        (a.flow T (-(∫ s in -S..S, k s • (∫ t in 0..s, a.flow t x))) -
          (-(∫ s in -S..S, k s • (∫ t in 0..s, a.flow t x)))) )‖ ≤
        3 * |T| * (1-(∫ s in -S..S, k s)) * ‖x‖ :=
  a.window_error_norm k hk hki hk0 hk1 T S hS x hD

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : Dynamics E) (k : ℝ → ℝ) (hk : Continuous k) (hki : Integrable k)
    (hk0 : ∀ s, 0 ≤ k s) (hk1 : ∫ s, k s = 1) (T S ζ : ℝ)
    (hT : 0 ≤ T) (hS : 0 ≤ S) (hζ : 0 ≤ ζ) (x y : E)
    (h : ∀ t, |t| ≤ T+S → ‖a.flow t x - b.flow t y‖ ≤ ζ) :
    ‖a.windowEstimate k T S x - b.windowEstimate k T S y‖ ≤ (T+2*S)*ζ :=
  a.windowEstimate_locality b k hk hki hk0 hk1 T S ζ hT hS hζ x y h

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : Dynamics E) (N m : ℕ) (hN : 0 < N) (g T S ζ : ℝ)
    (hg : 0 ≤ g) (hT : 0 ≤ T) (hS : 0 ≤ S) (hζ : 0 ≤ ζ) (x y : E)
    (h : ∀ t, |t| ≤ T+S → ‖a.flow t x - b.flow t y‖ ≤ ζ) :
    ‖Clock.filteredClock a N m g T S x - Clock.filteredClock b N m g T S y‖ ≤
      g*(T+2*S)*ζ := Clock.filteredClock_locality a b N m hN g T S ζ hg hT hS hζ x y h

example : Clock.midpoint 2 0 = 1/4 ∧ Clock.midpoint 2 1 = 3/4 ∧
    Clock.symmetricMidpoint 2 0 = -1 ∧ Clock.symmetricMidpoint 2 1 = 1 := by
  norm_num [Clock.midpoint, Clock.symmetricMidpoint]

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Dynamics E) (N m : ℕ) (g S : ℝ) (x : E) :
    Clock.filteredClock a N m g 0 S x = 0 := Clock.filteredClock_zero a N m g S x

variable {I : Type} [Fintype I] [DecidableEq I]

example (H : Matrix I I ℂ) (hH : H.IsHermitian) (O : Matrix I I ℂ) (t : ℝ) :
    (hamiltonianDynamics H hH).flow t O =
      NormedSpace.exp (t • (Complex.I • H)) * O *
        NormedSpace.exp ((-t) • (Complex.I • H)) := rfl

example (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (O ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1)
    (k : ℝ → ℝ) (hk : Continuous k) (hki : Integrable k)
    (hk0 : ∀ s, 0 ≤ k s) (hk1 : ∫ s, k s = 1) (T S : ℝ) (hS : 0 ≤ S)
    (hD : ∀ t, (hamiltonianDynamics H hH).flow t
      ((hamiltonianDynamics H hH).fullFilter k O) = (hamiltonianDynamics H hH).fullFilter k O) :
    |(∫ t in 0..T, (Matrix.trace
      ((NormedSpace.exp (t • (Complex.I • H)) * O *
        NormedSpace.exp ((-t) • (Complex.I • H))) * ρ)).re) -
      (Matrix.trace ((hamiltonianDynamics H hH).windowEstimate k T S O * ρ)).re| ≤
        3 * |T| * (1-(∫ s in -S..S, k s)) * ‖O‖ := by
  simpa only [hamiltonianDynamics_apply, Dynamics.windowMass] using
    hamiltonian_window_readout_error H hH O ρ hρ ht k hk hki hk0 hk1 T S hS hD

example (H K : Matrix I I ℂ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (O ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1)
    (k : ℝ → ℝ) (hk : Continuous k) (hki : Integrable k)
    (hk0 : ∀ s, 0 ≤ k s) (hk1 : ∫ s, k s = 1)
    (N m d : ℕ) (g T S ζ εq : ℝ) (hT : 0 ≤ T) (hS : 0 ≤ S) (hζ : 0 ≤ ζ)
    (hD : ∀ t, (hamiltonianDynamics H hH).flow t
      ((hamiltonianDynamics H hH).fullFilter k O) = (hamiltonianDynamics H hH).fullFilter k O)
    (hcut : ∀ t, |t| ≤ T+S →
      ‖(hamiltonianDynamics H hH).flow t O - (hamiltonianDynamics K hK).flow t O‖ ≤ ζ)
    (hquad : ‖(hamiltonianDynamics K hK).windowEstimate k T S O -
      Clock.polynomialClock (hamiltonianDynamics K hK) N m d g T S O‖ ≤ εq) :
    |(∫ t in 0..T, (Matrix.trace ((hamiltonianDynamics H hH).flow t O * ρ)).re) -
      (Matrix.trace (Clock.polynomialClock (hamiltonianDynamics K hK) N m d g T S O * ρ)).re| ≤
        3*T*(1-(∫ s in -S..S, k s))*‖O‖ + (T+2*S)*ζ + εq :=
  hamiltonian_local_clock_budget H K hH hK O ρ hρ ht k hk hki hk0 hk1 N (Clock.polynomialWeight N m d) g T S ζ εq
    hT hS hζ hD hcut hquad

example (N m d : ℕ) (j : Fin N) :
    Clock.polynomialWeight N m d j =
      (∑ r ∈ Finset.range (d+1),
        ((-1 : ℝ)^r / (Nat.factorial (2*r+1) : ℝ)) *
          (4 * (((j : ℝ)+1/2)/N) - 2)^(2*r))^(2*m) := rfl

example : Clock.polynomialWeight 2 1 1 0 = 25/36 ∧
    Clock.polynomialWeight 2 1 1 1 = 25/36 := by
  norm_num [Clock.polynomialWeight, Clock.symmetricMidpoint, Clock.midpoint, Finset.sum_range_succ]

/-- A nonempty genuine mixed state, used to test the stationary contribution. -/
def halfMixed : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun _ => (1/2 : ℂ))

example : halfMixed.PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  norm_num [Complex.nonneg_iff]

example : Matrix.trace halfMixed = 1 := by
  norm_num [halfMixed, Matrix.trace, Fin.sum_univ_succ]

example (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.IsHermitian)
    (k : ℝ → ℝ) (hk : Continuous k) (T S : ℝ) :
    (Matrix.trace ((hamiltonianDynamics H hH).windowEstimate k T S 1 * halfMixed)).re =
      T * (∫ s in -S..S, k s) := by
  rw [(hamiltonianDynamics H hH).windowEstimate_stationary k hk T S 1
    (hamiltonian_identity_stationary H hH)]
  simp [halfMixed, Dynamics.windowMass, Matrix.trace]
  ring

#print axioms Dynamics.window_endpoint
#print axioms Dynamics.filter_tail_norm
#print axioms Dynamics.window_error_norm
#print axioms Dynamics.windowEstimate_locality
#print axioms Clock.filteredClock_locality
#print axioms hamiltonian_window_readout_error
#print axioms hamiltonian_local_clock_budget

end QuantumAlgorithmResearchTests.DenseHistoryFilteredRegression
