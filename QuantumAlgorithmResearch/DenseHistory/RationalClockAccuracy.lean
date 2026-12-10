import QuantumAlgorithmResearch.DenseHistory.PolynomialNormalizer
import QuantumAlgorithmResearch.DenseHistory.PauliChainLocality
set_option backward.isDefEq.respectTransparency false
/-! The executable rational normalizer is consumed by the original physical clock.
The Fourier argument uses the full-line sinc filter; all differences introduced
by the finite polynomial normalizer remain in the explicit deterministic budget. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
open MeasureTheory Matrix Set
open scoped BigOperators Interval Matrix.Norms.L2Operator ComplexOrder

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution

namespace Clock

/-- The same finite degree controls the normalizer polynomial and the clock weights. -/
theorem rational_clock_error_bound (N m d : ℕ) (hm : 1 ≤ m) (hd : Odd d)
    (T S α : ℝ) (hT : 0 ≤ T) (hS : 0 ≤ S) :
    9*T/(4:ℝ)^m+
      (((rationalNormalizer m d:ℝ)-sincNormalizer m)+(rationalNormalizer m d:ℝ)*
        ((m+1+2*α*S)/N+(2*m:ℕ)*((2:ℝ)^(2*d+2)/(Nat.factorial (2*d+3):ℝ))))*(T+2*S) ≤
      18*(T+S)/(4:ℝ)^m+
        (rationalNormalizer m d:ℝ)*(T+2*S)*(m+1+2*α*S)/N+
        24*(m:ℝ)^2*(T+2*S)*((2:ℝ)^(2*d+2)/(Nat.factorial (2*d+3):ℝ)) := by
  let g : ℝ := rationalNormalizer m d
  let r : ℝ := (2:ℝ)^(2*d+2)/(Nat.factorial (2*d+3):ℝ)
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hsqrt : Real.sqrt m ≤ (m:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith⟩
  have hg : g ≤ 3*m := (rationalNormalizer_upper m d hm hd).trans
    (mul_le_mul_of_nonneg_left hsqrt (by norm_num))
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hp : g*(2*m:ℕ)*r ≤ 6*(m:ℝ)^2*r := by
    apply mul_le_mul_of_nonneg_right _ hr
    push_cast
    nlinarith
  have he : (g-sincNormalizer m)+g*((m+1+2*α*S)/N+(2*m:ℕ)*r) ≤
      9/(4:ℝ)^m+g*(m+1+2*α*S)/N+24*(m:ℝ)^2*r := by
    have hn := rationalNormalizer_error m d hm hd
    change g-sincNormalizer m ≤ 9/(4:ℝ)^m+18*(m:ℝ)^2*r at hn
    calc
      _ = (g-sincNormalizer m)+g*(m+1+2*α*S)/N+g*(2*m:ℕ)*r := by ring
      _ ≤ (9/(4:ℝ)^m+18*(m:ℝ)^2*r)+g*(m+1+2*α*S)/N+6*(m:ℝ)^2*r := by linarith
      _ = _ := by ring
  calc
    _ ≤ 9*T/(4:ℝ)^m+
        (9/(4:ℝ)^m+g*(m+1+2*α*S)/N+24*(m:ℝ)^2*r)*(T+2*S) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ T+2*S))
    _ = _ := by dsimp [g,r]; ring

end Clock

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Original mixed-state integral with a computed rational normalizer, not a supplied real oracle. -/
theorem hamiltonian_rational_clock_budget
    (H K : Matrix I I ℂ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (O ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1)
    (N m d : ℕ) (hN : 0 < N) (hm : 1 ≤ m) (hd : Odd d) (Δ T α ζ : ℝ)
    (hΔ : 0 < Δ) (hT : 0 ≤ T) (hα : ‖K‖ ≤ α) (hζ : 0 ≤ ζ)
    (hgap : ObservableBohrGap H hH O Δ)
    (hloc : ∀ t, |t| ≤ T+(4*m:ℝ)/Δ →
      ‖(hamiltonianDynamics H hH).flow t O-(hamiltonianDynamics K hK).flow t O‖ ≤ ζ) :
    let S := (4*m:ℝ)/Δ
    |(∫ t in 0..T, (Matrix.trace ((hamiltonianDynamics H hH).flow t O*ρ)).re)-
      (Matrix.trace (Clock.polynomialClock (hamiltonianDynamics K hK) N m d
        (Clock.rationalNormalizer m d) T S O*ρ)).re| ≤
      (18*(T+S)/(4:ℝ)^m+(Clock.rationalNormalizer m d:ℝ)*(T+2*S)*(m+1+2*α*S)/N+
        24*(m:ℝ)^2*(T+2*S)*((2:ℝ)^(2*d+2)/(Nat.factorial (2*d+3):ℝ)))*‖O‖+(T+2*S)*ζ := by
  let S : ℝ := (4*m:ℝ)/Δ
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have h := hamiltonian_bohrGap_polynomial_clock_budget H K hH hK O ρ hρ ht
    N m d hN hm hd Δ (Clock.rationalNormalizer m d) T α ζ hΔ
    (Clock.rationalNormalizer_ge m d hm hd) hT hα hζ hgap hloc
  have he := mul_le_mul_of_nonneg_right
    (Clock.rational_clock_error_bound N m d hm hd T S α hT hS) (norm_nonneg O)
  dsimp only at h ⊢
  dsimp [S] at he
  nlinarith

namespace PauliChain

/-- The arbitrary-chain consumer has no external locality, local-norm or normalizer premise. -/
theorem rational_clock_budget (n R : ℕ) (h J : ℕ → ℝ) (hR : 2 ≤ R) (hRn : R ≤ n)
    (Jmax : ℝ) (hJmax : 0 ≤ Jmax)
    (hh : ∀ j, j < n → |h j| ≤ Jmax) (hJ : ∀ j, j+1 < n → |J j| ≤ Jmax)
    (ρ : Spin n) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1)
    (N m d : ℕ) (hN : 0 < N) (hm : 1 ≤ m) (hd : Odd d) (Δ T : ℝ)
    (hΔ : 0 < Δ) (hT : 0 ≤ T)
    (hgap : ObservableBohrGap (full n h J) (full_hermitian n h J) (single n .Y 0) Δ) :
    let S := (4*m:ℝ)/Δ
    let ζ := if R = n then 0 else 2*Jmax*(T+S)*Real.exp (8*Jmax*(T+S))/(2:ℝ)^(R-1)
    |(∫ t in 0..T, (Matrix.trace
      ((hamiltonianDynamics (full n h J) (full_hermitian n h J)).flow t (single n .Y 0)*ρ)).re)-
      (Matrix.trace (Clock.polynomialClock
        (hamiltonianDynamics (cut n R h J) (cut_hermitian n R h J))
        N m d (Clock.rationalNormalizer m d) T S (single n .Y 0)*ρ)).re| ≤
      18*(T+S)/(4:ℝ)^m+
        (Clock.rationalNormalizer m d:ℝ)*(T+2*S)*(m+1+2*normalization R h J*S)/N+
        24*(m:ℝ)^2*(T+2*S)*((2:ℝ)^(2*d+2)/(Nat.factorial (2*d+3):ℝ))+(T+2*S)*ζ := by
  let S : ℝ := (4*m:ℝ)/Δ
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hb := bohrGap_clock_budget n R h J hR hRn Jmax hJmax hh hJ ρ hρ ht
    N m d hN hm hd Δ (Clock.rationalNormalizer m d) T hΔ
    (Clock.rationalNormalizer_ge m d hm hd) hT hgap
  have he := Clock.rational_clock_error_bound N m d hm hd T S (normalization R h J) hT hS
  dsimp only at hb ⊢
  dsimp [S] at he
  linarith

end PauliChain
end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution
