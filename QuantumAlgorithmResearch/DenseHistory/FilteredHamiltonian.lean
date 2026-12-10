import QuantumAlgorithmResearch.DenseHistory.FilteredEvolution
import QuantumAlgorithmResearch.DenseHistory.FilteredClock
import Qatlib.Concepts.TrotterFormula.GeneralOrder.ConjugationCommutatorCoefficients
import Qatlib.Concepts.ShadowModels.ShadowChannel.PauliRealMoments
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! Actual finite-matrix consumers of the stationary filtered-evolution estimate.
Every matrix norm here is the Euclidean operator norm, explicitly scoped below.
The Bohr-gap/Fourier proof of stationarity is not assumed to be available. -/

set_option autoImplicit false

noncomputable section
open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator Interval ComplexOrder

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem exponential_add (X : Matrix I I ℂ) (t s : ℝ) :
    NormedSpace.exp ((t+s) • X) =
      NormedSpace.exp (t • X) * NormedSpace.exp (s • X) := by
  rw [add_smul, Matrix.exp_add_of_commute]
  exact ((Commute.refl X).smul_left t).smul_right s

private theorem conjugation_add (X B : Matrix I I ℂ) (t s : ℝ) :
    pfConjExp X B (t+s) = pfConjExp X (pfConjExp X B s) t := by
  simp only [pfConjExp]
  rw [show -(t+s) = -s + -t by ring, exponential_add, exponential_add]
  simp only [Matrix.mul_assoc]

omit [Fintype I] [DecidableEq I] in
theorem imaginary_hermitian_skew (H : Matrix I I ℂ) (hH : H.IsHermitian) :
    (Complex.I • H)ᴴ = -(Complex.I • H) := by
  rw [Matrix.conjTranspose_smul, hH.eq]
  simp

/-- The already-defined physical conjugation packaged with its proved norm bound. -/
def conjugationCLM (X : Matrix I I ℂ) (hX : Xᴴ = -X) (t : ℝ) :
    Matrix I I ℂ →L[ℝ] Matrix I I ℂ :=
  (pfConjExpLinear X t).mkContinuous 1 (fun B => by
    change ‖pfConjExp X B t‖ ≤ 1 * ‖B‖
    simpa only [one_mul] using pfConjExp_norm_skew X B t hX)

/-- Positive-sign Heisenberg evolution for an actual Hermitian matrix. -/
def hamiltonianDynamics (H : Matrix I I ℂ) (hH : H.IsHermitian) :
    Dynamics (Matrix I I ℂ) where
  flow t := conjugationCLM (Complex.I • H) (imaginary_hermitian_skew H hH) t
  zero := by
    apply ContinuousLinearMap.ext
    intro B
    change pfConjExp (Complex.I • H) B 0 = B
    simp [pfConjExp]
  add := by
    intro t s
    apply ContinuousLinearMap.ext
    intro B
    exact conjugation_add (Complex.I • H) B t s
  norm_le := fun t B => pfConjExp_norm_skew _ B t (imaginary_hermitian_skew H hH)
  continuous_orbit := fun B => (pfConjExp_contDiff (Complex.I • H) B).continuous

@[simp] theorem hamiltonianDynamics_apply (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (t : ℝ) (B : Matrix I I ℂ) :
    (hamiltonianDynamics H hH).flow t B =
      NormedSpace.exp (t • (Complex.I • H)) * B *
        NormedSpace.exp ((-t) • (Complex.I • H)) := rfl

/-- Physical-matrix consumer: same integral, same constructed primitive, spectral norm. -/
theorem hamiltonian_window_error (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (O : Matrix I I ℂ) (k : ℝ → ℝ) (hk : Continuous k)
    (hki : Integrable k) (hk0 : ∀ s, 0 ≤ k s) (hk1 : ∫ s, k s = 1)
    (T S : ℝ) (hS : 0 ≤ S)
    (hstationary : ∀ t,
      (hamiltonianDynamics H hH).flow t ((hamiltonianDynamics H hH).fullFilter k O) =
        (hamiltonianDynamics H hH).fullFilter k O) :
    ‖(hamiltonianDynamics H hH).timeIntegral T O -
        (hamiltonianDynamics H hH).windowEstimate k T S O‖ ≤
      3 * |T| * (1 - Dynamics.windowMass k S) * ‖O‖ :=
  (hamiltonianDynamics H hH).window_error_norm k hk hki hk0 hk1 T S hS O hstationary

/-- The identity observable is genuinely stationary for every Hermitian input. -/
theorem hamiltonian_identity_stationary (H : Matrix I I ℂ) (hH : H.IsHermitian) (t : ℝ) :
    (hamiltonianDynamics H hH).flow t 1 = 1 := by
  rw [hamiltonianDynamics_apply, Matrix.mul_one, ← exponential_add]
  simp

/-- The real density expectation on actual matrices, before imposing positivity. -/
def densityReadoutLinear (ρ : Matrix I I ℂ) : Matrix I I ℂ →ₗ[ℝ] ℝ where
  toFun A := (Matrix.trace (A * ρ)).re
  map_add' := by intro A B; simp [Matrix.add_mul, Matrix.trace_add]
  map_smul' := by intro c A; simp [Matrix.trace_smul]

/-- Positivity and trace one supply the genuine dimension-free readout bound. -/
def densityReadoutCLM (ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1) :
    Matrix I I ℂ →L[ℝ] ℝ :=
  (densityReadoutLinear ρ).mkContinuous 1 (fun A => by
    change ‖(Matrix.trace (A * ρ)).re‖ ≤ 1 * ‖A‖
    simpa only [Real.norm_eq_abs, one_mul] using abs_trace_density_le_norm A ρ hρ ht)

@[simp] theorem densityReadoutCLM_apply (ρ : Matrix I I ℂ)
    (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1) (A : Matrix I I ℂ) :
    densityReadoutCLM ρ hρ ht A = (Matrix.trace (A * ρ)).re := rfl

theorem density_readout_error (A B ρ : Matrix I I ℂ)
    (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1) :
    |(Matrix.trace (A*ρ)).re - (Matrix.trace (B*ρ)).re| ≤ ‖A-B‖ := by
  simpa only [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] using
    abs_trace_density_le_norm (A-B) ρ hρ ht

/-- Actual integral of the physical mixed-state expectation equals the operator-integral readout. -/
theorem hamiltonian_integral_readout (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (O ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1) (T : ℝ) :
    (∫ t in 0..T, (Matrix.trace ((hamiltonianDynamics H hH).flow t O * ρ)).re) =
      (Matrix.trace ((hamiltonianDynamics H hH).timeIntegral T O * ρ)).re := by
  simpa only [densityReadoutCLM_apply, Dynamics.timeIntegral] using
    (densityReadoutCLM ρ hρ ht).intervalIntegral_comp_comm
      (((hamiltonianDynamics H hH).continuous_orbit O).intervalIntegrable 0 T)

/-- The finite-window bound consumed by the original mixed-state time integral. -/
theorem hamiltonian_window_readout_error (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (O ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1)
    (k : ℝ → ℝ) (hk : Continuous k) (hki : Integrable k)
    (hk0 : ∀ s, 0 ≤ k s) (hk1 : ∫ s, k s = 1)
    (T S : ℝ) (hS : 0 ≤ S)
    (hstationary : ∀ t,
      (hamiltonianDynamics H hH).flow t ((hamiltonianDynamics H hH).fullFilter k O) =
        (hamiltonianDynamics H hH).fullFilter k O) :
    |(∫ t in 0..T, (Matrix.trace ((hamiltonianDynamics H hH).flow t O * ρ)).re) -
      (Matrix.trace ((hamiltonianDynamics H hH).windowEstimate k T S O * ρ)).re| ≤
        3 * |T| * (1-Dynamics.windowMass k S) * ‖O‖ := by
  rw [hamiltonian_integral_readout H hH O ρ hρ ht T]
  exact (density_readout_error _ _ ρ hρ ht).trans
    (hamiltonian_window_error H hH O k hk hki hk0 hk1 T S hS hstationary)

/-- The local finite-clock error for the same actual density matrix.
The cut Hamiltonian is not required to inherit any spectral gap. -/
theorem hamiltonian_clock_readout_locality
    (H K : Matrix I I ℂ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (O ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1)
    (N m : ℕ) (hN : 0 < N) (g T S ζ : ℝ)
    (hg : 0 ≤ g) (hT : 0 ≤ T) (hS : 0 ≤ S) (hζ : 0 ≤ ζ)
    (hloc : ∀ t, |t| ≤ T+S →
      ‖(hamiltonianDynamics H hH).flow t O - (hamiltonianDynamics K hK).flow t O‖ ≤ ζ) :
    |(Matrix.trace (Clock.filteredClock (hamiltonianDynamics H hH) N m g T S O * ρ)).re -
      (Matrix.trace (Clock.filteredClock (hamiltonianDynamics K hK) N m g T S O * ρ)).re| ≤
        g * (T+2*S) * ζ :=
  (density_readout_error _ _ ρ hρ ht).trans
    (Clock.filteredClock_locality _ _ N m hN g T S ζ hg hT hS hζ O O hloc)

/-- Original full-system mixed-state integral to the actual local finite clock.
The full-filter stationarity and local quadrature error remain explicit obligations.
Locality is proved on the continuous estimator before consuming local quadrature. -/
theorem hamiltonian_local_clock_budget
    (H K : Matrix I I ℂ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (O ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1)
    (k : ℝ → ℝ) (hk : Continuous k) (hki : Integrable k)
    (hk0 : ∀ s, 0 ≤ k s) (hk1 : ∫ s, k s = 1)
    (N : ℕ) (w : Fin N → ℝ) (g T S ζ εq : ℝ) (hT : 0 ≤ T) (hS : 0 ≤ S) (hζ : 0 ≤ ζ)
    (hstationary : ∀ t,
      (hamiltonianDynamics H hH).flow t ((hamiltonianDynamics H hH).fullFilter k O) =
        (hamiltonianDynamics H hH).fullFilter k O)
    (hloc : ∀ t, |t| ≤ T+S →
      ‖(hamiltonianDynamics H hH).flow t O - (hamiltonianDynamics K hK).flow t O‖ ≤ ζ)
    (hquad : ‖(hamiltonianDynamics K hK).windowEstimate k T S O -
      Clock.weightedFilteredClock (hamiltonianDynamics K hK) N w g T S O‖ ≤ εq) :
    |(∫ t in 0..T, (Matrix.trace ((hamiltonianDynamics H hH).flow t O * ρ)).re) -
      (Matrix.trace (Clock.weightedFilteredClock (hamiltonianDynamics K hK) N w g T S O * ρ)).re| ≤
        3 * T * (1-Dynamics.windowMass k S) * ‖O‖ + (T+2*S)*ζ + εq := by
  rw [hamiltonian_integral_readout H hH O ρ hρ ht T]
  apply (density_readout_error _ _ ρ hρ ht).trans
  have htail := hamiltonian_window_error H hH O k hk hki hk0 hk1 T S hS hstationary
  rw [abs_of_nonneg hT] at htail
  have hcut := (hamiltonianDynamics H hH).windowEstimate_locality
    (hamiltonianDynamics K hK) k hk hki hk0 hk1 T S ζ hT hS hζ O O hloc
  have hid : (hamiltonianDynamics H hH).timeIntegral T O -
      Clock.weightedFilteredClock (hamiltonianDynamics K hK) N w g T S O =
      ((hamiltonianDynamics H hH).timeIntegral T O -
        (hamiltonianDynamics H hH).windowEstimate k T S O) +
      ((hamiltonianDynamics H hH).windowEstimate k T S O -
        (hamiltonianDynamics K hK).windowEstimate k T S O) +
      ((hamiltonianDynamics K hK).windowEstimate k T S O -
        Clock.weightedFilteredClock (hamiltonianDynamics K hK) N w g T S O) := by abel
  rw [hid]
  exact ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) (le_refl _))).trans (add_le_add (add_le_add htail hcut) hquad)

end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution
