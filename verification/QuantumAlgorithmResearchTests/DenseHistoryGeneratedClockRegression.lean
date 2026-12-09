import QuantumAlgorithmResearch.DenseHistory.GeneratedClockConsumer
set_option backward.isDefEq.respectTransparency false
/-! Executable rational data, guarded scalar selection, and literal physical consumers.
The small values are proved by kernel computation; the generic consumers retain
all original gap, density and locality obligations at their stated scope. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
open MeasureTheory Matrix Set
open scoped BigOperators Interval Matrix.Norms.L2Operator ComplexOrder
open QuantumAlgorithmResearch.DenseHistory.FilteredEvolution

namespace QuantumAlgorithmResearchTests.DenseHistoryGeneratedClockRegression

private theorem coefficients_small : Clock.rationalSincPowerCoefficients 1 2 = [1,-1/3,1/36] := by
  norm_num [Clock.rationalSincPowerCoefficients, Finset.sum_range_succ, List.ofFn_succ]

private theorem mass_small : Clock.rationalNormalizerMass 1 1 = 116/45 := by
  norm_num [Clock.rationalNormalizerMass, coefficients_small, Finset.sum_range_succ]

private theorem normalizer_small : Clock.rationalNormalizer 1 1 = 45/29 := by
  norm_num [Clock.rationalNormalizer, mass_small]

private theorem plan_small : Clock.clockParameters (1/1000) 1 1000 0 = ⟨1,1,0⟩ := by
  decide +kernel

example : Clock.clockParameters? (1/1000) 1 1000 0 = some ⟨1,1,0⟩ := by
  norm_num [Clock.clockParameters?, plan_small]
example : Clock.clockParameters? (-1) 1 1 0 = none := by decide
example : Clock.clockParameters? 1 0 1 0 = none := by decide
example : Clock.clockParameters? 1 1 0 0 = none := by decide
example : Clock.clockParameters? 1 1 1 (-1) = none := by decide

example (m d : ℕ) :
    (Clock.rationalNormalizerMass m d:ℝ) =
      ∫ u in (-2:ℝ)..2, (∑ r ∈ Finset.range (d+1),
        ((-1:ℝ)^r/(Nat.factorial (2*r+1):ℝ))*u^(2*r))^(2*m) :=
  Clock.rationalNormalizerMass_eq m d

example (m d : ℕ) (hm : 1 ≤ m) (hd : Odd d) :
    4/(∫ u : ℝ, Real.sinc u^(2*m)) ≤ (Clock.rationalNormalizer m d:ℝ) ∧
      (Clock.rationalNormalizer m d:ℝ) ≤ 3*Real.sqrt m ∧
      (Clock.rationalNormalizer m d:ℝ)-4/(∫ u : ℝ, Real.sinc u^(2*m)) ≤
        9/(4:ℝ)^m+18*(m:ℝ)^2*((2:ℝ)^(2*d+2)/(Nat.factorial (2*d+3):ℝ)) :=
  ⟨Clock.rationalNormalizer_ge m d hm hd, Clock.rationalNormalizer_upper m d hm hd,
    Clock.rationalNormalizer_error m d hm hd⟩

example (T ε Δ α : ℚ) (hT : 0 ≤ T) (hε : 0 < ε) (hΔ : 0 < Δ) :
    let p := Clock.clockParameters T ε Δ α
    let S : ℝ := (4*p.m:ℝ)/Δ
    18*((T:ℝ)+S)/(4:ℝ)^p.m+
      (Clock.rationalNormalizer p.m p.d:ℝ)*((T:ℝ)+2*S)*(p.m+1+2*(α:ℝ)*S)/(2:ℝ)^p.bits+
      24*(p.m:ℝ)^2*((T:ℝ)+2*S)*((2:ℝ)^(2*p.d+2)/(Nat.factorial (2*p.d+3):ℝ)) ≤ 3*(ε:ℝ)/16 :=
  Clock.generated_error_bound T ε Δ α hT hε hΔ

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem identity_gap (H : Matrix I I ℂ) (hH : H.IsHermitian) (Δ : ℝ) :
    ObservableBohrGap H hH 1 Δ := by
  rw [observableBohrGap_iff]
  intro j k hpos _
  have hjk : j ≠ k := by intro he; subst k; simp at hpos
  simp only [spectralCoordinates, map_one, Matrix.one_apply, ite_eq_right hjk]

/-- A nonzero identity integral consumes the exact generated rational data. -/
example :
    let p := Clock.clockParameters (1/1000) 1 1000 0
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun _ => (1/2:ℂ))
    |(1/1000:ℝ)-(Matrix.trace (Clock.polynomialClock
      (hamiltonianDynamics (0 : Matrix (Fin 2) (Fin 2) ℂ) Matrix.isHermitian_zero)
      (2^p.bits) p.m p.d (Clock.rationalNormalizer p.m p.d) (1/1000) ((4*p.m:ℝ)/1000) 1*ρ)).re| ≤ 3/16 := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun _ => (1/2:ℂ))
  have hρ : ρ.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    norm_num [Complex.nonneg_iff]
  have ht : Matrix.trace ρ = 1 := by norm_num [ρ, Matrix.trace, Fin.sum_univ_succ]
  have h := hamiltonian_generated_clock_budget (0 : Matrix (Fin 2) (Fin 2) ℂ) 0
    Matrix.isHermitian_zero Matrix.isHermitian_zero 1 ρ hρ ht
    (1/1000) 1 1000 0 (by norm_num) (by norm_num) (by norm_num) (by simp)
    0 (by norm_num) (identity_gap 0 Matrix.isHermitian_zero _) (by intro t _; simp)
  simpa only [hamiltonian_identity_stationary, Matrix.one_mul, ht, Complex.one_re,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, norm_one,
    mul_zero, add_zero, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using h

example (H : Matrix I I ℂ) (hH : H.IsHermitian) (O : Matrix I I ℂ) (ε Δ α : ℚ) :
    let p := Clock.clockParameters 0 ε Δ α
    Clock.polynomialClock (hamiltonianDynamics H hH) (2^p.bits) p.m p.d
      (Clock.rationalNormalizer p.m p.d) 0 ((4*p.m:ℝ)/Δ) O = 0 := by
  simp [Clock.polynomialClock, Clock.weightedFilteredClock]

/-- Original arbitrary-chain integral with all scalar parameters produced, not assumed. -/
example (n R : ℕ) (h J : ℕ → ℝ) (hR : 2 ≤ R) (hRn : R ≤ n)
    (Jmax : ℚ) (hJmax : 0 ≤ Jmax)
    (hh : ∀ j, j < n → |h j| ≤ (Jmax:ℝ)) (hJ : ∀ j, j+1 < n → |J j| ≤ (Jmax:ℝ))
    (ρ : PauliChain.Spin n) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1)
    (T ε Δ : ℚ) (hT : 0 ≤ T) (hε : 0 < ε) (hΔ : 0 < Δ)
    (hgap : ∀ E F : ℝ, 0 < |E-F| → |E-F| < (Δ:ℝ) →
      energyProjector (PauliChain.full n h J) (PauliChain.full_hermitian n h J) E*
        PauliChain.single n .Y 0*
          energyProjector (PauliChain.full n h J) (PauliChain.full_hermitian n h J) F = 0) :
    let p := Clock.clockParameters T ε Δ ((2*(R:ℚ)-1)*Jmax)
    let S : ℝ := (4*p.m:ℝ)/Δ
    let ζ := if R = n then 0 else 2*(Jmax:ℝ)*((T:ℝ)+S)*
      Real.exp (8*(Jmax:ℝ)*((T:ℝ)+S))/(2:ℝ)^(R-1)
    |(∫ t in (0:ℝ)..T, (Matrix.trace
      ((NormedSpace.exp (t • (Complex.I • PauliChain.full n h J))*PauliChain.single n .Y 0*
        NormedSpace.exp ((-t) • (Complex.I • PauliChain.full n h J)))*ρ)).re)-
      (Matrix.trace (Clock.polynomialClock
        (hamiltonianDynamics (PauliChain.cut n R h J) (PauliChain.cut_hermitian n R h J))
        (2^p.bits) p.m p.d (Clock.rationalNormalizer p.m p.d) T S (PauliChain.single n .Y 0)*ρ)).re| ≤
      3*(ε:ℝ)/16+((T:ℝ)+2*S)*ζ :=
  PauliChain.generated_clock_budget n R h J hR hRn Jmax hJmax hh hJ ρ hρ ht T ε Δ hT hε hΔ hgap

end QuantumAlgorithmResearchTests.DenseHistoryGeneratedClockRegression
