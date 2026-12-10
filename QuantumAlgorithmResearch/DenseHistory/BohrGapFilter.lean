import QuantumAlgorithmResearch.DenseHistory.TentFourier
import QuantumAlgorithmResearch.DenseHistory.NormalizedClockAccuracy
import Qatlib.Concepts.InteractionEvo.CayleyTransform
import Mathlib.Analysis.Matrix.Spectrum
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Concepts.InteractionEvo.CayleyTransform
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! Observable Bohr-gap filtering for actual finite Hermitian matrices.
Energy-degenerate blocks, including their off-diagonal entries, are retained. -/

set_option autoImplicit false

noncomputable section
open MeasureTheory Matrix Set
open scoped Matrix.Norms.L2Operator Interval ComplexOrder BigOperators

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Actual spectral coordinates, with the canonical unitary supplied by the spectral theorem. -/
def spectralCoordinates (H : Matrix I I ℂ) (hH : H.IsHermitian) (O : Matrix I I ℂ) : Matrix I I ℂ :=
  Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) (star hH.eigenvectorUnitary) O

theorem spectralCoordinates_eq (H : Matrix I I ℂ) (hH : H.IsHermitian) (O : Matrix I I ℂ) :
    spectralCoordinates H hH O =
      (hH.eigenvectorUnitary : Matrix I I ℂ)ᴴ * O * (hH.eigenvectorUnitary : Matrix I I ℂ) := by
  simp only [spectralCoordinates, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose]

theorem hamiltonianDynamics_eq_evolution (H : Matrix I I ℂ) (hH : H.IsHermitian) (O : Matrix I I ℂ) (t : ℝ) :
    (hamiltonianDynamics H hH).flow t O = HamiltonianEvolution H (-t)*O*HamiltonianEvolution H t := by
  rw [hamiltonianDynamics_apply]
  unfold HamiltonianEvolution
  have hp : t • (Complex.I • H) = (-Complex.I*((-t : ℝ) : ℂ)) • H := by
    rw [← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    ring
  have hn : (-t) • (Complex.I • H) = (-Complex.I*(t : ℂ)) • H := by
    rw [← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    ring
  rw [hp, hn]

/-- A coordinate-level physical consumer, useful also for explicit degenerate diagonal inputs. -/
theorem diagonal_hamiltonian_flow_entry (d : I → ℝ)
    (hD : (Matrix.diagonal (fun i => (d i : ℂ))).IsHermitian)
    (O : Matrix I I ℂ) (t : ℝ) (j k : I) :
    (hamiltonianDynamics (Matrix.diagonal (fun i => (d i : ℂ))) hD).flow t O j k =
      Complex.exp (((t*(d j-d k) : ℝ) : ℂ)*Complex.I)*O j k := by
  rw [hamiltonianDynamics_eq_evolution, cayley_evolution_diagonal, cayley_evolution_diagonal,
    Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm, ← Complex.exp_add]
  congr 1
  congr 1
  push_cast
  ring

private theorem spectral_evolution (H : Matrix I I ℂ) (hH : H.IsHermitian) (t : ℝ) :
    HamiltonianEvolution H t =
      (hH.eigenvectorUnitary : Matrix I I ℂ) *
        Matrix.diagonal (fun i => Complex.exp (((-(t*hH.eigenvalues i) : ℝ) : ℂ)*Complex.I)) *
      (hH.eigenvectorUnitary : Matrix I I ℂ)ᴴ := by
  have hs : H = (hH.eigenvectorUnitary : Matrix I I ℂ)*
      Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))*(hH.eigenvectorUnitary : Matrix I I ℂ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, Matrix.mul_assoc] using hH.spectral_theorem
  conv_lhs => rw [hs]
  rw [cayley_evolution_conjugate, cayley_evolution_diagonal]

/-- The physical Heisenberg phase is the energy difference, with no conjugation of the entry. -/
theorem spectralCoordinates_flow (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (O : Matrix I I ℂ) (t : ℝ) (j k : I) :
    spectralCoordinates H hH ((hamiltonianDynamics H hH).flow t O) j k =
      Complex.exp (((t*(hH.eigenvalues j-hH.eigenvalues k) : ℝ) : ℂ)*Complex.I)*
        spectralCoordinates H hH O j k := by
  let U := hH.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) (star U)
  have he (s : ℝ) : φ (HamiltonianEvolution H s) =
      Matrix.diagonal (fun i => Complex.exp (((-(s*hH.eigenvalues i) : ℝ) : ℂ)*Complex.I)) := by
    rw [spectral_evolution H hH s]
    change (Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) (star U))
      ((Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) U)
        (Matrix.diagonal (fun i => Complex.exp (((-(s*hH.eigenvalues i) : ℝ) : ℂ)*Complex.I)))) = _
    rw [← Unitary.conjStarAlgAut_mul_apply]
    simp
  change φ ((hamiltonianDynamics H hH).flow t O) j k = _
  rw [hamiltonianDynamics_eq_evolution, map_mul, map_mul, he, he, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [mul_right_comm, ← Complex.exp_add]
  congr 1
  congr 1
  push_cast
  ring

/-- The actual orthogonal energy projector obtained from the spectral decomposition. -/
def energyProjector (H : Matrix I I ℂ) (hH : H.IsHermitian) (E : ℝ) : Matrix I I ℂ :=
  Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) hH.eigenvectorUnitary
    (Matrix.diagonal (fun j => if hH.eigenvalues j = E then (1 : ℂ) else 0))

theorem spectralCoordinates_injective (H : Matrix I I ℂ) (hH : H.IsHermitian) :
    Function.Injective (spectralCoordinates H hH) :=
  (Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) (star hH.eigenvectorUnitary)).injective

theorem spectralCoordinates_projector (H : Matrix I I ℂ) (hH : H.IsHermitian) (E : ℝ) :
    spectralCoordinates H hH (energyProjector H hH E) =
      Matrix.diagonal (fun j => if hH.eigenvalues j = E then (1 : ℂ) else 0) := by
  rw [spectralCoordinates, energyProjector, ← Unitary.conjStarAlgAut_mul_apply]
  simp

theorem spectralCoordinates_projector_block (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (O : Matrix I I ℂ) (E F : ℝ) (j k : I) :
    spectralCoordinates H hH (energyProjector H hH E*O*energyProjector H hH F) j k =
      if hH.eigenvalues j = E ∧ hH.eigenvalues k = F then spectralCoordinates H hH O j k else 0 := by
  change ((Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) (star hH.eigenvectorUnitary))
    (energyProjector H hH E*O*energyProjector H hH F)) j k = _
  rw [map_mul, map_mul]
  change (spectralCoordinates H hH (energyProjector H hH E)*spectralCoordinates H hH O*
    spectralCoordinates H hH (energyProjector H hH F)) j k = _
  rw [spectralCoordinates_projector, spectralCoordinates_projector, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hj : hH.eigenvalues j = E <;> by_cases hk : hH.eigenvalues k = F <;> simp [hj, hk]

theorem energyProjector_idempotent (H : Matrix I I ℂ) (hH : H.IsHermitian) (E : ℝ) :
    energyProjector H hH E*energyProjector H hH E = energyProjector H hH E := by
  unfold energyProjector
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  congr 2
  funext j
  split_ifs <;> simp

theorem energyProjector_hermitian (H : Matrix I I ℂ) (hH : H.IsHermitian) (E : ℝ) :
    (energyProjector H hH E).IsHermitian := by
  have hd : (Matrix.diagonal (fun j => if hH.eigenvalues j = E then (1 : ℂ) else 0)).IsHermitian := by
    simp [Matrix.isHermitian_diagonal_iff, isSelfAdjoint_iff]
  simpa only [energyProjector, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
    Matrix.isHermitian_mul_mul_conjTranspose (hH.eigenvectorUnitary : Matrix I I ℂ) hd

theorem energyProjector_eigenvalue (H : Matrix I I ℂ) (hH : H.IsHermitian) (E : ℝ) :
    H*energyProjector H hH E = (E : ℂ) • energyProjector H hH E := by
  apply spectralCoordinates_injective H hH
  change (Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) (star hH.eigenvectorUnitary))
    (H*energyProjector H hH E) =
    (Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) (star hH.eigenvectorUnitary))
      ((E : ℂ) • energyProjector H hH E)
  rw [map_mul, map_smul]
  change spectralCoordinates H hH H*spectralCoordinates H hH (energyProjector H hH E) =
    (E : ℂ) • spectralCoordinates H hH (energyProjector H hH E)
  have hh : spectralCoordinates H hH H = Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) := by
    simpa [spectralCoordinates, Unitary.conjStarAlgAut_star_apply,
      Matrix.star_eq_conjTranspose, Function.comp_def, Matrix.mul_assoc] using
      hH.conjStarAlgAut_star_eigenvectorUnitary
  rw [hh, spectralCoordinates_projector, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
  congr 1
  funext j
  by_cases hj : hH.eigenvalues j = E <;> simp [hj]

/-- Original projector formulation: all nonzero observable energy differences below `Δ` vanish. -/
def ObservableBohrGap (H : Matrix I I ℂ) (hH : H.IsHermitian) (O : Matrix I I ℂ) (Δ : ℝ) : Prop :=
  ∀ E F : ℝ, 0 < |E-F| → |E-F| < Δ → energyProjector H hH E*O*energyProjector H hH F = 0

/-- The entry condition is equivalent to the projector promise, including degenerate energies. -/
theorem observableBohrGap_iff (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (O : Matrix I I ℂ) (Δ : ℝ) :
    ObservableBohrGap H hH O Δ ↔ ∀ j k, 0 < |hH.eigenvalues j-hH.eigenvalues k| →
      |hH.eigenvalues j-hH.eigenvalues k| < Δ → spectralCoordinates H hH O j k = 0 := by
  constructor
  · intro h j k h0 hΔ
    have he := congrArg (fun A => spectralCoordinates H hH A j k)
      (h (hH.eigenvalues j) (hH.eigenvalues k) h0 hΔ)
    rw [spectralCoordinates_projector_block] at he
    simpa [spectralCoordinates] using he
  · intro h E F h0 hΔ
    apply spectralCoordinates_injective H hH
    ext j k
    rw [spectralCoordinates_projector_block]
    by_cases hj : hH.eigenvalues j = E
    · by_cases hk : hH.eigenvalues k = F
      · rw [if_pos ⟨hj, hk⟩, h j k (by simpa [hj, hk] using h0) (by simpa [hj, hk] using hΔ)]
        simp [spectralCoordinates]
      · simp [hj, hk, spectralCoordinates]
    · simp [hj, spectralCoordinates]

/-- A finite-dimensional linear coordinate functional; no entrywise norm bound is substituted. -/
def spectralEntryCLM (H : Matrix I I ℂ) (hH : H.IsHermitian) (j k : I) :
    Matrix I I ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun O => spectralCoordinates H hH O j k
      map_add' := by intro A B; simp [spectralCoordinates, Matrix.mul_add, Matrix.add_mul]
      map_smul' := by
        intro c A
        simp [spectralCoordinates, ← Complex.coe_smul] }

theorem spectralCoordinates_fullFilter (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (O : Matrix I I ℂ) (k : ℝ → ℝ) (hk : Continuous k) (hki : Integrable k)
    (hk0 : ∀ s, 0 ≤ k s) (j l : I) :
    spectralCoordinates H hH ((hamiltonianDynamics H hH).fullFilter k O) j l =
      (∫ s : ℝ, (k s : ℂ)*Complex.exp (((s*(hH.eigenvalues j-hH.eigenvalues l) : ℝ) : ℂ)*Complex.I))*
        spectralCoordinates H hH O j l := by
  let L := spectralEntryCLM H hH j l
  have hi := (hamiltonianDynamics H hH).integrable_filter k hk hki hk0 O
  change L (∫ s : ℝ, k s • (hamiltonianDynamics H hH).flow s O) = _
  calc
    _ = ∫ s : ℝ, L (k s • (hamiltonianDynamics H hH).flow s O) := (L.integral_comp_comm hi).symm
    _ = _ := by
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [] with s
      rw [map_smul]
      change k s • spectralCoordinates H hH ((hamiltonianDynamics H hH).flow s O) j l = _
      rw [spectralCoordinates_flow, Complex.real_smul]
      ring

/-- The normalized filter keeps exactly the equal-energy blocks, not just diagonal entries. -/
theorem normalizedFilter_spectral_entries (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (O : Matrix I I ℂ) (m : ℕ) (hm : 1 ≤ m) (S Δ : ℝ) (hS : 0 < S)
    (hcutoff : (4*m : ℝ)/S ≤ Δ) (hgap : ObservableBohrGap H hH O Δ) (j l : I) :
    spectralCoordinates H hH ((hamiltonianDynamics H hH).fullFilter
      (Clock.scaledSincKernel m (Clock.sincNormalizer m) S) O) j l =
      if hH.eigenvalues j = hH.eigenvalues l then spectralCoordinates H hH O j l else 0 := by
  have hk0 : ∀ s, 0 ≤ Clock.scaledSincKernel m (Clock.sincNormalizer m) S s := by
    intro s
    exact mul_nonneg (div_nonneg (Clock.sincNormalizer_pos m hm).le (by positivity))
      (Clock.sincPower_nonneg m _)
  rw [spectralCoordinates_fullFilter H hH O _ (Clock.scaledSincKernel_continuous m _ S)
    (Clock.scaledSincKernel_integrable m hm _ S (ne_of_gt hS)) hk0]
  by_cases heq : hH.eigenvalues j = hH.eigenvalues l
  · simp only [heq, sub_self, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
      ite_true, integral_complex_ofReal, Clock.normalizedSincKernel_integral m hm S hS,
      Complex.ofReal_one, one_mul]
  · rw [if_neg heq]
    by_cases hsmall : |hH.eigenvalues j-hH.eigenvalues l| < Δ
    · rw [(observableBohrGap_iff H hH O Δ).mp hgap j l
        (abs_pos.mpr (sub_ne_zero.mpr heq)) hsmall, mul_zero]
    · have hlarge : (4*m : ℝ)/S ≤ |hH.eigenvalues j-hH.eigenvalues l| :=
        hcutoff.trans (le_of_not_gt hsmall)
      have hz := Clock.scaledSincKernel_angular_zero m hm (Clock.sincNormalizer m) S
        (hH.eigenvalues j-hH.eigenvalues l) hS hlarge
      have hz' : (∫ s : ℝ, (Clock.scaledSincKernel m (Clock.sincNormalizer m) S s : ℂ)*
          Complex.exp (((s*(hH.eigenvalues j-hH.eigenvalues l) : ℝ) : ℂ)*Complex.I)) = 0 := by
        simpa only [mul_comm (hH.eigenvalues j-hH.eigenvalues l)] using hz
      rw [hz', zero_mul]

/-- Full-filter stationarity is derived from the original projector Bohr-gap promise. -/
theorem normalizedFilter_stationary_of_bohrGap (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (O : Matrix I I ℂ) (m : ℕ) (hm : 1 ≤ m) (S Δ : ℝ) (hS : 0 < S)
    (hcutoff : (4*m : ℝ)/S ≤ Δ) (hgap : ObservableBohrGap H hH O Δ) (t : ℝ) :
    (hamiltonianDynamics H hH).flow t ((hamiltonianDynamics H hH).fullFilter
      (Clock.scaledSincKernel m (Clock.sincNormalizer m) S) O) =
      (hamiltonianDynamics H hH).fullFilter
        (Clock.scaledSincKernel m (Clock.sincNormalizer m) S) O := by
  apply spectralCoordinates_injective H hH
  ext j l
  rw [spectralCoordinates_flow]
  simp only [normalizedFilter_spectral_entries H hH O m hm S Δ hS hcutoff hgap]
  by_cases heq : hH.eigenvalues j = hH.eigenvalues l <;> simp [heq]

/-- Original physical integral under its actual full-system observable Bohr-gap promise.
The theorem derives stationarity and uses the chosen window `S = 4m/Δ`.
Locality and the finite rational normalizer implementation remain separate consumers. -/
theorem hamiltonian_bohrGap_polynomial_clock_budget
    (H K : Matrix I I ℂ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (O ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1)
    (N m d : ℕ) (hN : 0 < N) (hm : 1 ≤ m) (hd : Odd d) (Δ g T α ζ : ℝ)
    (hΔ : 0 < Δ) (hg : Clock.sincNormalizer m ≤ g) (hT : 0 ≤ T)
    (hα : ‖K‖ ≤ α) (hζ : 0 ≤ ζ) (hgap : ObservableBohrGap H hH O Δ)
    (hloc : ∀ t, |t| ≤ T+(4*m : ℝ)/Δ →
      ‖(hamiltonianDynamics H hH).flow t O-(hamiltonianDynamics K hK).flow t O‖ ≤ ζ) :
    let S := (4*m : ℝ)/Δ
    |(∫ t in 0..T, (Matrix.trace ((hamiltonianDynamics H hH).flow t O*ρ)).re)-
      (Matrix.trace (Clock.polynomialClock (hamiltonianDynamics K hK) N m d g T S O*ρ)).re| ≤
        (9*T/(4 : ℝ)^m)*‖O‖ + (T+2*S)*ζ +
          ((g-Clock.sincNormalizer m)+g*((m+1+2*α*S)/N+(2*m : ℕ)*
            ((2 : ℝ)^(2*d+2)/(Nat.factorial (2*d+3) : ℝ))))*(T+2*S)*‖O‖ := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hS : 0 < (4*m : ℝ)/Δ := by positivity
  have hband : (4*m : ℝ)/((4*m : ℝ)/Δ) ≤ Δ := by
    have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hmpos
    field_simp
    norm_num
  exact hamiltonian_normalized_polynomial_clock_budget H K hH hK O ρ hρ ht N m d hN hm hd
    g T ((4*m : ℝ)/Δ) α ζ hg hT hS hα hζ
    (normalizedFilter_stationary_of_bohrGap H hH O m hm _ Δ hS hband hgap) hloc

end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution
