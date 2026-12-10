import QuantumAlgorithmResearch.DenseHistory.GeneratedClockConsumer
import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
set_option backward.isDefEq.respectTransparency false
/-! Finite-input transport for the actual three-signal clock.
Hamiltonians and observables use L2Operator; states use the genuine trace norm.
The spectral promise is never transferred to a rounded Hamiltonian. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

noncomputable section
open MeasureTheory Matrix Set
open scoped BigOperators Interval Matrix.Norms.L2Operator ComplexOrder

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution

namespace Clock

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Separate error budgets preserve the short static and primitive time scales. -/
theorem weightedFilteredClock_three_errors (a b : Dynamics E) (N : ℕ) (hN : 0 < N)
    (w : Fin N → ℝ) (hw : ∀ j, |w j| ≤ 1) (g T S δD δP δQ : ℝ)
    (hg : 0 ≤ g) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (hD0 : 0 ≤ δD) (hP0 : 0 ≤ δP) (hQ0 : 0 ≤ δQ) (x y : E)
    (hD : ∀ j, ‖a.flow (staticTime N S j) x-b.flow (staticTime N S j) y‖ ≤ δD)
    (hP : ∀ j, ‖a.flow (primitiveTime N S j) x-b.flow (primitiveTime N S j) y‖ ≤ δP)
    (hQ : ∀ j, ‖a.flow (T+primitiveTime N S j) x-b.flow (T+primitiveTime N S j) y‖ ≤ δQ) :
    ‖weightedFilteredClock a N w g T S x-weightedFilteredClock b N w g T S y‖ ≤
      g*(T*δD+S*(δQ+δP)) := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  let D := signal w (fun j => a.flow (staticTime N S j) x)-
    signal w (fun j => b.flow (staticTime N S j) y)
  let P := signal (primitiveWeight N w) (fun j => a.flow (primitiveTime N S j) x)-
    signal (primitiveWeight N w) (fun j => b.flow (primitiveTime N S j) y)
  let Q := signal (primitiveWeight N w) (fun j => a.flow (T+primitiveTime N S j) x)-
    signal (primitiveWeight N w) (fun j => b.flow (T+primitiveTime N S j) y)
  have hd : ‖D‖ ≤ δD := signal_error _ _ _ δD hD0 hw hD
  have hp : ‖P‖ ≤ δP := signal_error _ _ _ δP hP0 (primitiveWeight_abs N hN w hw) hP
  have hq : ‖Q‖ ≤ δQ := signal_error _ _ _ δQ hQ0 (primitiveWeight_abs N hN w hw) hQ
  have he : weightedFilteredClock a N w g T S x-weightedFilteredClock b N w g T S y =
      g • (T • D+S • (Q-P)) := by
    dsimp [weightedFilteredClock,D,P,Q]
    module
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hg]
  calc
    _ ≤ g*(T*‖D‖+S*(‖Q‖+‖P‖)) := by
      apply mul_le_mul_of_nonneg_left _ hg
      apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hT, abs_of_nonneg hS]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hS)
    _ ≤ _ := by gcongr

theorem weightedFilteredClock_norm (a : Dynamics E) (N : ℕ) (hN : 0 < N)
    (w : Fin N → ℝ) (hw : ∀ j, |w j| ≤ 1) (g T S : ℝ)
    (hg : 0 ≤ g) (hT : 0 ≤ T) (hS : 0 ≤ S) (x : E) :
    ‖weightedFilteredClock a N w g T S x‖ ≤ g*(T+2*S)*‖x‖ := by
  have h := weightedFilteredClock_three_errors a a N hN w hw g T S ‖x‖ ‖x‖ ‖x‖
    hg hT hS (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) x 0
    (by intro j; simpa only [map_zero, sub_zero] using a.norm_le _ x)
    (by intro j; simpa only [map_zero, sub_zero] using a.norm_le _ x)
    (by intro j; simpa only [map_zero, sub_zero] using a.norm_le _ x)
  have hz : weightedFilteredClock a N w g T S (0:E) = 0 := by
    simp [weightedFilteredClock,signal]
  rw [hz, sub_zero] at h
  convert h using 1
  ring

theorem polynomialClock_norm (a : Dynamics E) (N m d : ℕ) (hN : 0 < N) (hd : Odd d)
    (g T S : ℝ) (hg : 0 ≤ g) (hT : 0 ≤ T) (hS : 0 ≤ S) (x : E) :
    ‖polynomialClock a N m d g T S x‖ ≤ g*(T+2*S)*‖x‖ :=
  weightedFilteredClock_norm a N hN _ (polynomialWeight_abs N m d hN hd) g T S hg hT hS x

end Clock

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Actual Hamiltonian perturbation at every signed time, with no spectral promise. -/
theorem hamiltonian_perturbation (K L O : Matrix I I ℂ) (hK : K.IsHermitian) (hL : L.IsHermitian)
    (t : ℝ) :
    ‖(hamiltonianDynamics K hK).flow t O-(hamiltonianDynamics L hL).flow t O‖ ≤
      2*|t| *‖K-L‖*‖O‖ := by
  have h := hamiltonian_comparison K L O hK hL t (2*‖O‖*‖K-L‖) (by
    intro u _
    simpa only [Dynamics.flow_norm] using commutator_norm ((hamiltonianDynamics L hL).flow u O) (K-L))
  convert h using 1
  ring

/-- Separate times give the sharper 4gS(T+S) coefficient, rather than charging every signal at T+S. -/
theorem polynomialClock_hamiltonian_error (K L O : Matrix I I ℂ)
    (hK : K.IsHermitian) (hL : L.IsHermitian) (N m d : ℕ) (hN : 0 < N) (hd : Odd d)
    (g T S κ : ℝ) (hg : 0 ≤ g) (hT : 0 ≤ T) (hS : 0 ≤ S) (hκ : ‖K-L‖ ≤ κ) :
    ‖Clock.polynomialClock (hamiltonianDynamics K hK) N m d g T S O-
      Clock.polynomialClock (hamiltonianDynamics L hL) N m d g T S O‖ ≤
      4*g*S*(T+S)*κ*‖O‖ := by
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans hκ
  have hb (t : ℝ) (b : ℝ) (ht : |t| ≤ b) :
      ‖(hamiltonianDynamics K hK).flow t O-(hamiltonianDynamics L hL).flow t O‖ ≤ 2*b*κ*‖O‖ := by
    have hb0 : 0 ≤ b := (abs_nonneg t).trans ht
    apply (hamiltonian_perturbation K L O hK hL t).trans
    gcongr
  have h := Clock.weightedFilteredClock_three_errors (hamiltonianDynamics K hK)
    (hamiltonianDynamics L hL) N hN _ (Clock.polynomialWeight_abs N m d hN hd) g T S
    (2*S*κ*‖O‖) (2*S*κ*‖O‖) (2*(T+S)*κ*‖O‖) hg hT hS
    (by positivity) (by positivity) (by positivity) O O
    (fun j => hb _ S (Clock.staticTime_abs N hN S hS j))
    (fun j => hb _ S (Clock.primitiveTime_abs N hN S hS j))
    (fun j => hb _ (T+S) (by
      apply (abs_add_le _ _).trans
      rw [abs_of_nonneg hT]
      exact add_le_add le_rfl (Clock.primitiveTime_abs N hN S hS j)))
  calc
    _ ≤ g*(T*(2*S*κ*‖O‖)+S*(2*(T+S)*κ*‖O‖+2*S*κ*‖O‖)) := h
    _ = _ := by ring

theorem polynomialClock_observable_error (K O P : Matrix I I ℂ) (hK : K.IsHermitian)
    (N m d : ℕ) (hN : 0 < N) (hd : Odd d) (g T S : ℝ)
    (hg : 0 ≤ g) (hT : 0 ≤ T) (hS : 0 ≤ S) :
    ‖Clock.polynomialClock (hamiltonianDynamics K hK) N m d g T S O-
      Clock.polynomialClock (hamiltonianDynamics K hK) N m d g T S P‖ ≤ g*(T+2*S)*‖O-P‖ := by
  have h := Clock.weightedFilteredClock_three_errors (hamiltonianDynamics K hK)
    (hamiltonianDynamics K hK) N hN _ (Clock.polynomialWeight_abs N m d hN hd) g T S
    ‖O-P‖ ‖O-P‖ ‖O-P‖ hg hT hS (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) O P
    (by intro j; rw [← map_sub]; exact (hamiltonianDynamics K hK).norm_le _ _)
    (by intro j; rw [← map_sub]; exact (hamiltonianDynamics K hK).norm_le _ _)
    (by intro j; rw [← map_sub]; exact (hamiltonianDynamics K hK).norm_le _ _)
  calc
    _ ≤ g*(T*‖O-P‖+S*(‖O-P‖+‖O-P‖)) := h
    _ = _ := by ring

/-- Genuine trace-norm input sensitivity, without a Hilbert-space dimension factor. -/
theorem density_input_error (A ρ σ : Matrix I I ℂ) :
    |(Matrix.trace (A*ρ)).re-(Matrix.trace (A*σ)).re| ≤ ‖A‖*Matrix.traceNorm (ρ-σ) := by
  rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub]
  exact (Complex.abs_re_le_norm _).trans ((Matrix.abs_trace_le_traceNorm _).trans
    (Matrix.traceNorm_mul_le_opNorm_traceNorm _ _))

/-- The exact clock and the implemented finite-input clock are compared using one common set of parameters. -/
theorem polynomialClock_input_error (K L O P ρ σ : Matrix I I ℂ)
    (hK : K.IsHermitian) (hL : L.IsHermitian) (hσ : σ.PosSemidef) (htσ : Matrix.trace σ = 1)
    (N m d : ℕ) (hN : 0 < N) (hd : Odd d) (g T S κH κO κρ : ℝ)
    (hg : 0 ≤ g) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (hH : ‖K-L‖ ≤ κH) (hO : ‖O-P‖ ≤ κO) (hρ : Matrix.traceNorm (ρ-σ) ≤ κρ) :
    |(Matrix.trace (Clock.polynomialClock (hamiltonianDynamics K hK) N m d g T S O*ρ)).re-
      (Matrix.trace (Clock.polynomialClock (hamiltonianDynamics L hL) N m d g T S P*σ)).re| ≤
      4*g*S*(T+S)*κH*‖O‖+g*(T+2*S)*κO+g*(T+2*S)*‖O‖*κρ := by
  let A := Clock.polynomialClock (hamiltonianDynamics K hK) N m d g T S O
  let B := Clock.polynomialClock (hamiltonianDynamics L hL) N m d g T S O
  let C := Clock.polynomialClock (hamiltonianDynamics L hL) N m d g T S P
  have hs : |(Matrix.trace (A*ρ)).re-(Matrix.trace (A*σ)).re| ≤ g*(T+2*S)*‖O‖*κρ := by
    apply (density_input_error A ρ σ).trans
    exact mul_le_mul (Clock.polynomialClock_norm _ N m d hN hd g T S hg hT hS O)
      hρ (Matrix.traceNorm_nonneg _) (by positivity)
  have hop : ‖A-C‖ ≤ 4*g*S*(T+S)*κH*‖O‖+g*(T+2*S)*κO := by
    calc
      _ ≤ ‖A-B‖+‖B-C‖ := norm_sub_le_norm_sub_add_norm_sub A B C
      _ ≤ 4*g*S*(T+S)*κH*‖O‖+g*(T+2*S)*‖O-P‖ :=
        add_le_add (polynomialClock_hamiltonian_error K L O hK hL N m d hN hd g T S κH hg hT hS hH)
          (polynomialClock_observable_error L O P hL N m d hN hd g T S hg hT hS)
      _ ≤ _ := by gcongr
  have ht := (density_readout_error A C σ hσ htσ).trans hop
  calc
    _ ≤ |(Matrix.trace (A*ρ)).re-(Matrix.trace (A*σ)).re|+
        |(Matrix.trace (A*σ)).re-(Matrix.trace (C*σ)).re| := abs_sub_le _ _ _
    _ ≤ g*(T+2*S)*‖O‖*κρ+(4*g*S*(T+S)*κH*‖O‖+g*(T+2*S)*κO) := add_le_add hs ht
    _ = _ := by ring

end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution
