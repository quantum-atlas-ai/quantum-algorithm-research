import QuantumAlgorithmResearch.DenseHistory.RoundedPauliClock
/-! Signed rounding, small-register fallback, loss of the rounded gap, and a
literal original-integral consumer with automatically produced parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
open MeasureTheory Matrix Set
open scoped BigOperators Interval Matrix.Norms.L2Operator ComplexOrder
open QuantumAlgorithmResearch.DenseHistory.FilteredEvolution

namespace QuantumAlgorithmResearchTests.DenseHistoryFiniteInputRegression

example : Clock.dyadicRound 2 (-3/5) = -3/4 := by norm_num [Clock.dyadicRound]
example : Clock.dyadicRound 2 (3/5) = 1/2 := by norm_num [Clock.dyadicRound]

/-- A nonzero two-level frequency at the promised cutoff can fall below it after rounding. -/
example : 0 < 2*Clock.dyadicRound 24 (3/5) ∧ 2*Clock.dyadicRound 24 (3/5) < (6/5:ℚ) := by
  norm_num [Clock.dyadicRound]

example (T ε Δ Jmax : ℚ) : Clock.localityRadius 0 T ε Δ Jmax = 0 := by
  simp [Clock.localityRadius]
example (T ε Δ Jmax : ℚ) : Clock.localityRadius 1 T ε Δ Jmax = 1 := by
  unfold Clock.localityRadius
  omega
example (T ε Δ : ℚ) : Clock.localityRadius 100 T ε Δ 0 = 2 := by
  norm_num [Clock.localityRadius, Clock.radiusExponent, Clock.radiusBits, Clock.dyadicBits]

example (n bits : ℕ) (h J : ℕ → ℚ) :
    PauliChain.cut n 0 (fun j => (h j:ℝ)) (fun j => (J j:ℝ)) =
      PauliChain.cut n 0 (fun j => (PauliChain.roundedCoefficient bits h j:ℝ))
        (fun j => (PauliChain.roundedCoefficient bits J j:ℝ)) := by
  simp [PauliChain.cut]

/-- Precision is a property of the original core, independent of the rounded scale. -/
example (T ε Δ α β : ℚ) :
    (Clock.clockParameters T ε Δ α).m = (Clock.clockParameters T ε Δ β).m ∧
      (Clock.clockParameters T ε Δ α).d = (Clock.clockParameters T ε Δ β).d :=
  Clock.clockParameters_core_independent T ε Δ α β

set_option backward.isDefEq.respectTransparency false in
/-- The density, gap, original exponential evolution and final approximate inputs
are all visible. No rounded-gap, locality, norm, successful-search or state-preparation
oracle is substituted for the actual obligations. -/
example (n : ℕ) (h J : ℕ → ℚ) (T ε Δ Jmax : ℚ)
    (hT : 0 ≤ T) (hε : 0 < ε) (hΔ : 0 < Δ) (hJmax : 0 ≤ Jmax)
    (hh : ∀ j, j < n → |h j| ≤ Jmax) (hJ : ∀ j, j+1 < n → |J j| ≤ Jmax)
    (P ρ σ : PauliChain.Spin n) (hρ : ρ.PosSemidef) (htρ : Matrix.trace ρ = 1)
    (hσ : σ.PosSemidef) (htσ : Matrix.trace σ = 1)
    (hκO : ‖PauliChain.single n .Y 0-P‖ ≤ (Clock.readoutTolerance T ε Δ:ℝ))
    (hκρ : Matrix.traceNorm (ρ-σ) ≤ (Clock.readoutTolerance T ε Δ:ℝ))
    (hgap : ∀ E F : ℝ, 0 < |E-F| → |E-F| < (Δ:ℝ) →
      energyProjector (PauliChain.full n (fun j => (h j:ℝ)) (fun j => (J j:ℝ)))
          (PauliChain.full_hermitian n _ _) E*PauliChain.single n .Y 0*
        energyProjector (PauliChain.full n (fun j => (h j:ℝ)) (fun j => (J j:ℝ)))
          (PauliChain.full_hermitian n _ _) F = 0) :
    let H := PauliChain.full n (fun j => (h j:ℝ)) (fun j => (J j:ℝ))
    let R := Clock.localityRadius n T ε Δ Jmax
    let bits := PauliChain.inputPrecision R T ε Δ
    let hhat := fun j => (PauliChain.roundedCoefficient bits h j:ℝ)
    let Jhat := fun j => (PauliChain.roundedCoefficient bits J j:ℝ)
    let α := PauliChain.roundedNormalization R bits h J+Clock.hamiltonianTolerance T ε Δ
    let p := Clock.clockParameters T ε Δ α
    |(∫ t in (0:ℝ)..T, (Matrix.trace
      ((NormedSpace.exp (t • (Complex.I • H))*PauliChain.single n .Y 0*
        NormedSpace.exp ((-t) • (Complex.I • H)))*ρ)).re)-
      (Matrix.trace (Clock.polynomialClock (hamiltonianDynamics (PauliChain.cut n R hhat Jhat)
        (PauliChain.cut_hermitian n R hhat Jhat)) (2^p.bits) p.m p.d (Clock.rationalNormalizer p.m p.d)
          T (Clock.coreWindow T ε Δ) P*σ)).re| ≤ 5*(ε:ℝ)/16 :=
  PauliChain.rounded_clock_budget n h J T ε Δ Jmax hT hε hΔ hJmax hh hJ P ρ σ hρ htρ hσ htσ hκO hκρ hgap

end QuantumAlgorithmResearchTests.DenseHistoryFiniteInputRegression
