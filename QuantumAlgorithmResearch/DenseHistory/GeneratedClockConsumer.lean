import QuantumAlgorithmResearch.DenseHistory.RationalClockParameters
set_option backward.isDefEq.respectTransparency false
/-! The terminating scalar producer feeds the original physical integral and the
arbitrary-chain consumer. Locality remains explicit; preparation, gate synthesis,
readout, finite-input perturbation and final rounding are separate budgets. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
open MeasureTheory Matrix Set
open scoped BigOperators Interval Matrix.Norms.L2Operator ComplexOrder

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution

variable {I : Type} [Fintype I] [DecidableEq I]

/-- No free clock size, degree, kernel order or normalizer: all four come from the finite producer. -/
theorem hamiltonian_generated_clock_budget
    (H K : Matrix I I ℂ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (O ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1)
    (T ε Δ α : ℚ) (hT : 0 ≤ T) (hε : 0 < ε) (hΔ : 0 < Δ)
    (hα : ‖K‖ ≤ (α:ℝ)) (ζ : ℝ) (hζ : 0 ≤ ζ)
    (hgap : ObservableBohrGap H hH O Δ)
    (hloc : ∀ t, |t| ≤ (T:ℝ)+(4*(Clock.clockParameters T ε Δ α).m:ℝ)/Δ →
      ‖(hamiltonianDynamics H hH).flow t O-(hamiltonianDynamics K hK).flow t O‖ ≤ ζ) :
    let p := Clock.clockParameters T ε Δ α
    let S : ℝ := (4*p.m:ℝ)/Δ
    |(∫ t in (0:ℝ)..T, (Matrix.trace ((hamiltonianDynamics H hH).flow t O*ρ)).re)-
      (Matrix.trace (Clock.polynomialClock (hamiltonianDynamics K hK) (2^p.bits) p.m p.d
        (Clock.rationalNormalizer p.m p.d) T S O*ρ)).re| ≤
      (3*(ε:ℝ)/16)*‖O‖+((T:ℝ)+2*S)*ζ := by
  let p := Clock.clockParameters T ε Δ α
  have hs := Clock.clockParameters_spec T ε Δ α hT hε hΔ
  change 1 ≤ p.m ∧ _ at hs
  have hb := hamiltonian_rational_clock_budget H K hH hK O ρ hρ ht
    (2^p.bits) p.m p.d hs.2.2.1 hs.1 hs.2.1 Δ T α ζ
    (by exact_mod_cast hΔ) (by exact_mod_cast hT) hα hζ hgap hloc
  have he := mul_le_mul_of_nonneg_right
    (Clock.generated_error_bound T ε Δ α hT hε hΔ) (norm_nonneg O)
  dsimp only at hb he ⊢
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hb
  nlinarith

namespace PauliChain

/-- A rational bound derived from the actual finite coefficient promise. -/
def parameterNormalization (R : ℕ) (Jmax : ℚ) : ℚ := (2*(R:ℚ)-1)*Jmax

/-- Actual arbitrary-size chain and its produced scalar parameters; the local norm
bound is derived, while the full-system gap stays the original promise. -/
theorem generated_clock_budget (n R : ℕ) (h J : ℕ → ℝ) (hR : 2 ≤ R) (hRn : R ≤ n)
    (Jmax : ℚ) (hJmax : 0 ≤ Jmax)
    (hh : ∀ j, j < n → |h j| ≤ (Jmax:ℝ)) (hJ : ∀ j, j+1 < n → |J j| ≤ (Jmax:ℝ))
    (ρ : Spin n) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1)
    (T ε Δ : ℚ) (hT : 0 ≤ T) (hε : 0 < ε) (hΔ : 0 < Δ)
    (hgap : ObservableBohrGap (full n h J) (full_hermitian n h J) (single n .Y 0) Δ) :
    let α := parameterNormalization R Jmax
    let p := Clock.clockParameters T ε Δ α
    let S : ℝ := (4*p.m:ℝ)/Δ
    let ζ := if R = n then 0 else 2*(Jmax:ℝ)*((T:ℝ)+S)*
      Real.exp (8*(Jmax:ℝ)*((T:ℝ)+S))/(2:ℝ)^(R-1)
    |(∫ t in (0:ℝ)..T, (Matrix.trace
      ((hamiltonianDynamics (full n h J) (full_hermitian n h J)).flow t (single n .Y 0)*ρ)).re)-
      (Matrix.trace (Clock.polynomialClock
        (hamiltonianDynamics (cut n R h J) (cut_hermitian n R h J))
        (2^p.bits) p.m p.d (Clock.rationalNormalizer p.m p.d) T S (single n .Y 0)*ρ)).re| ≤
      3*(ε:ℝ)/16+((T:ℝ)+2*S)*ζ := by
  let α := parameterNormalization R Jmax
  let p := Clock.clockParameters T ε Δ α
  let S : ℝ := (4*p.m:ℝ)/Δ
  let ζ : ℝ := if R = n then 0 else 2*(Jmax:ℝ)*((T:ℝ)+S)*
    Real.exp (8*(Jmax:ℝ)*((T:ℝ)+S))/(2:ℝ)^(R-1)
  have hT' : (0:ℝ) ≤ T := by exact_mod_cast hT
  have hJmax' : (0:ℝ) ≤ Jmax := by exact_mod_cast hJmax
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hα : ‖cut n R h J‖ ≤ (α:ℝ) := by
    apply (cut_norm_le n R h J).trans
    have hb := normalization_le R (by omega) h J Jmax
      (fun j hj => hh j (by omega)) (fun j hj => hJ j (by omega))
    simpa only [α, parameterNormalization, Rat.cast_mul, Rat.cast_sub, Rat.cast_ofNat,
      Rat.cast_natCast, Rat.cast_one] using hb
  have hζ : 0 ≤ ζ := by dsimp [ζ]; split_ifs <;> positivity
  have hl (t : ℝ) (ht' : |t| ≤ (T:ℝ)+S) :
      ‖(hamiltonianDynamics (full n h J) (full_hermitian n h J)).flow t (single n .Y 0)-
        (hamiltonianDynamics (cut n R h J) (cut_hermitian n R h J)).flow t (single n .Y 0)‖ ≤ ζ := by
    by_cases he : R = n
    · subst R
      simp only [ζ, if_pos rfl, full_cut_exact, le_refl]
    · dsimp [ζ]
      rw [if_neg he]
      apply (locality_bound n R h J hR (lt_of_le_of_ne hRn he) Jmax hJmax' hh hJ t).trans
      gcongr
  have hb := hamiltonian_generated_clock_budget (full n h J) (cut n R h J)
    (full_hermitian n h J) (cut_hermitian n R h J) (single n .Y 0) ρ hρ ht
    T ε Δ α hT hε hΔ hα ζ hζ hgap hl
  simpa only [single_norm, mul_one] using hb

end PauliChain
end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution
