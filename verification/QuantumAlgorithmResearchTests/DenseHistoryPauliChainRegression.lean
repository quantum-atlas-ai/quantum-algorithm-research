import QuantumAlgorithmResearch.DenseHistory.PauliChainLocality
set_option backward.isDefEq.respectTransparency false
/-! Arbitrary-register consumers and boundary checks for the geometric construction.
Coefficients may be signed, spectators and arbitrary correlated densities remain,
and the term normalization is tested to grow linearly in the retained radius. -/

set_option autoImplicit false

noncomputable section
open MeasureTheory Matrix
open scoped BigOperators Interval Matrix.Norms.L2Operator ComplexOrder
open QuantumAlgorithmResearch.DenseHistory.FilteredEvolution
open QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.PauliChain

namespace QuantumAlgorithmResearchTests.DenseHistoryPauliChainRegression

/-- The actual normalization can attain the radius-dependent upper bound. -/
example (R : ℕ) (hR : 1 ≤ R) :
    normalization R (fun j => (-1:ℝ)^j) (fun j => (-1:ℝ)^(j+1)) = 2*(R:ℝ)-1 := by
  simp only [normalization, abs_pow, abs_neg, abs_one, one_pow,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub hR]
  norm_num
  ring

/-- A large ambient register with a genuine five-site cut and signed coefficients. -/
example (t : ℝ) :
    ‖(hamiltonianDynamics
        (full 17 (fun j => (-1:ℝ)^j) (fun j => (-1:ℝ)^(j+1)))
        (full_hermitian _ _ _)).flow t (PauliChain.single 17 .Y 0)-
      (hamiltonianDynamics
        (cut 17 5 (fun j => (-1:ℝ)^j) (fun j => (-1:ℝ)^(j+1)))
        (cut_hermitian _ _ _ _)).flow t (PauliChain.single 17 .Y 0)‖ ≤
      |t| * Real.exp (8*|t|)/8 := by
  have h := locality_bound 17 5 (fun j => (-1:ℝ)^j) (fun j => (-1:ℝ)^(j+1))
    (by decide) (by decide) 1 (by norm_num)
    (by intro j _; simp [abs_pow]) (by intro j _; simp [abs_pow]) t
  convert h using 1
  norm_num
  ring

/-- The full-cut branch works even before a two-site truncation is possible. -/
example (h J : ℕ → ℝ) (t : ℝ) (O : Spin 0) :
    ‖(hamiltonianDynamics (full 0 h J) (full_hermitian 0 h J)).flow t O-
      (hamiltonianDynamics (cut 0 0 h J) (cut_hermitian 0 0 h J)).flow t O‖ = 0 :=
  full_cut_exact 0 h J t O

example (h J : ℕ → ℝ) (t : ℝ) (O : Spin 1) :
    ‖(hamiltonianDynamics (full 1 h J) (full_hermitian 1 h J)).flow t O-
      (hamiltonianDynamics (cut 1 1 h J) (cut_hermitian 1 1 h J)).flow t O‖ = 0 :=
  full_cut_exact 1 h J t O

/-- All locality and encoding-norm premises are proved from finite coefficient bounds. -/
example (n R : ℕ) (h J : ℕ → ℝ) (hR : 2 ≤ R) (hRn : R ≤ n)
    (Jmax : ℝ) (hJmax : 0 ≤ Jmax)
    (hh : ∀ j, j < n → |h j| ≤ Jmax) (hJ : ∀ j, j+1 < n → |J j| ≤ Jmax)
    (ρ : Spin n) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1)
    (N m d : ℕ) (hN : 0 < N) (hm : 1 ≤ m) (hd : Odd d) (Δ g T : ℝ)
    (hΔ : 0 < Δ) (hg : 4/(∫ u : ℝ, Real.sinc u^(2*m)) ≤ g) (hT : 0 ≤ T)
    (hgap : ∀ E F : ℝ, 0 < |E-F| → |E-F| < Δ →
      energyProjector (full n h J) (full_hermitian n h J) E*PauliChain.single n .Y 0*
        energyProjector (full n h J) (full_hermitian n h J) F = 0) :
    let S := (4*m:ℝ)/Δ
    let ζ := if R = n then 0 else 2*Jmax*(T+S)*Real.exp (8*Jmax*(T+S))/(2:ℝ)^(R-1)
    |(∫ t in 0..T, (Matrix.trace
      ((NormedSpace.exp (t • (Complex.I • full n h J))*PauliChain.single n .Y 0*
        NormedSpace.exp ((-t) • (Complex.I • full n h J)))*ρ)).re)-
      (Matrix.trace (Clock.polynomialClock
        (hamiltonianDynamics (cut n R h J) (cut_hermitian n R h J))
        N m d g T S (PauliChain.single n .Y 0)*ρ)).re| ≤
      9*T/(4:ℝ)^m+(T+2*S)*ζ+
        ((g-4/(∫ u : ℝ, Real.sinc u^(2*m)))+
          g*((m+1+2*((∑ j ∈ Finset.range R, |h j|)+
            ∑ j ∈ Finset.range (R-1), |J j|)*S)/N+(2*m:ℕ)*
              ((2:ℝ)^(2*d+2)/(Nat.factorial (2*d+3):ℝ))))*(T+2*S) :=
  bohrGap_clock_budget n R h J hR hRn Jmax hJmax hh hJ ρ hρ ht
    N m d hN hm hd Δ g T hΔ hg hT hgap

end QuantumAlgorithmResearchTests.DenseHistoryPauliChainRegression
