import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingCenteredGaussian
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingHighTemperatureComparison
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


/-!
# Even-time deviation O(t²) for the filtered physical DLL proposal energy

The complete filtered physical proposal family
`Q p = physicalFilteredProposal H hH β (localPauliMatrix n p)` retains every
original single-site Pauli, every axis, every word coefficient and every
complex input. This module proves that the even part of its real-time energy
has a genuinely quadratic deviation from the zero-time energy:

`|(F t + F (-t)) / 2 - F 0| ≤
    (B ^ 2 * (exp (κ * |t|) - 1) ^ 2 +
      2 * √2 * B * (exp (κ * |t|) - 1 - κ * |t|)) * F 0`

with `F t = ‖D_(U_t Q) Y‖ ^ 2`, the already derived sharp local rate
`κ = noncommutingPauliSharpRate β K k`, the proved centered error
`η_c = etaCentered β κ < 1`, the conservative signed Gaussian bound
`m = 2 * exp (β ^ 2 * κ ^ 2 / 8)` and `B = m / (1 - η_c)`.

The proof is an exact Hilbert identity: the even energy difference equals the
mean squares of the first increments `D_(U_±t Q - Q) Y` plus the real pairing
`Re ⟨D_(U_t Q + U_-t Q - 2 Q) Y, D_Q Y⟩`. The first increments of the filtered
family are bounded by `m * (exp (κ |t|) - 1) * ‖D_P Y‖` and the centered double
increment by `2 * √2 * m * (exp (κ |t|) - 1 - κ |t|) * ‖D_P Y‖`. Both are
obtained from the actual collective bare time bounds of
`NoncommutingTimeDifference` and `NoncommutingCenteredTime` (the genuine
second-source centered bound) by Gaussian averaging and the bare growth bound;
actual vector covariance and Bochner integrability justify the averaging, and
the proved centered coercivity `(1 - η_c) * ‖D_P Y‖ ≤ ‖D_Q Y‖` transfers the
bare norm to `B`. No unproved collective bound is assumed and no norm upper
bound is differentiated.

`kmsCommutatorVector_filteredLocalPauli_evenTimeEnergy_deviation_le` is the
Hilbert-level filtered-step deviation; the full physical endpoint
`physicalDllTimePlainEnergy_evenTime_deviation_le_noncommuting` retains the
original `H`, the original Gibbs state, the original `normalizedLocalPauli`
proposals with the exact `1 / (6 * n)` factor and every complex input `X`.
This is a genuine even-time deviation result for the filtered physical step,
stated and proved only under the existing local hypotheses; it is not a
completed high-temperature theorem, and no sech-window integration or parent
comparison is claimed here.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open MeasureTheory Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.Elementwise
open scoped ComplexInnerProductSpace

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-! ## Generic Hilbert-space even-energy identity -/

/-- Absolute value of the real part of a complex inner product is at most the
product of the norms (from `re_inner_le_norm` and `⟪x, -y⟫ = -⟪x, y⟫`). -/
theorem abs_re_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : |(⟪x, y⟫ : ℂ).re| ≤ ‖x‖ * ‖y‖ := by
  have h1 : (⟪x, y⟫ : ℂ).re ≤ ‖x‖ * ‖y‖ := re_inner_le_norm (𝕜 := ℂ) x y
  have h2 : -(‖x‖ * ‖y‖) ≤ (⟪x, y⟫ : ℂ).re := by
    have h : (⟪x, -y⟫ : ℂ).re ≤ ‖x‖ * ‖-y‖ := re_inner_le_norm (𝕜 := ℂ) x (-y)
    have h3 : (⟪x, -y⟫ : ℂ).re = -(⟪x, y⟫ : ℂ).re := by
      rw [inner_neg_right, Complex.neg_re]
    have h4 : ‖x‖ * ‖-y‖ = ‖x‖ * ‖y‖ := by rw [norm_neg]
    rw [h3, h4] at h
    linarith
  exact abs_le.mpr ⟨h2, h1⟩

/-- Exact even-energy identity in any complex inner product space: the mean of
the two squared norms at `x + u` and `x + v` deviates from `‖x‖ ^ 2` by the
mean squares of `u` and `v` plus the real pairing of `x` with `u + v`. This
generic intermediate identity is an exact equality, not a supplied bound. -/
theorem hilbert_even_energy_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x u v : E) :
    (‖x + u‖ ^ 2 + ‖x + v‖ ^ 2) / 2 - ‖x‖ ^ 2
      = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 + (⟪x, u⟫ + ⟪x, v⟫).re := by
  have hkey (a b : E) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (⟪a, b⟫ : ℂ).re + ‖b‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ) a b]
    rfl
  rw [hkey x u, hkey x v, Complex.add_re]
  ring

/-- Absolute-value form of the generic even-energy identity: the deviation is
at most the mean squares plus `‖x‖ * ‖u + v‖`, with no sign information on the
pairing required. -/
theorem hilbert_even_energy_abs_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x u v : E) :
    |(‖x + u‖ ^ 2 + ‖x + v‖ ^ 2) / 2 - ‖x‖ ^ 2|
      ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 + ‖x‖ * ‖u + v‖ := by
  rw [hilbert_even_energy_identity x u v]
  have hre : |(⟪x, u⟫ + ⟪x, v⟫ : ℂ).re| ≤ ‖x‖ * ‖u + v‖ := by
    rw [← inner_add_right]
    exact abs_re_inner_le x (u + v)
  have hsq : (0 : ℝ) ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by positivity
  calc
    |(‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 + (⟪x, u⟫ + ⟪x, v⟫).re|
        ≤ |(‖u‖ ^ 2 + ‖v‖ ^ 2) / 2| + |(⟪x, u⟫ + ⟪x, v⟫).re| := abs_add_le _ _
    _ = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 + |(⟪x, u⟫ + ⟪x, v⟫).re| := by rw [abs_of_nonneg hsq]
    _ ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 + ‖x‖ * ‖u + v‖ := by linarith [hre]

/-- Transfer of a collective bound `‖u‖ ≤ m * e * G` through centered
coercivity `G * (1 - η) ≤ ‖x‖` into the filtered normalization
`‖u‖ ≤ (m / (1 - η)) * e * ‖x‖`, valid for `0 < 1 - η` and `0 ≤ m * e`. -/
theorem norm_le_of_centered_transfer {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (u : E) (x : F) (m e G η : ℝ)
    (hd : 0 < 1 - η) (hm : 0 ≤ m * e)
    (h : ‖u‖ ≤ m * e * G) (hco : G * (1 - η) ≤ ‖x‖) :
    ‖u‖ ≤ (m / (1 - η)) * e * ‖x‖ := by
  have hstep : ‖u‖ * (1 - η) ≤ m * e * ‖x‖ := by
    calc
      ‖u‖ * (1 - η) ≤ (m * e * G) * (1 - η) := mul_le_mul_of_nonneg_right h (le_of_lt hd)
      _ = m * e * (G * (1 - η)) := by ring
      _ ≤ m * e * ‖x‖ := mul_le_mul_of_nonneg_left hco hm
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hd]
  exact hstep

/-! ## The conservative signed Gaussian bound and the coercive factor -/

/-- The conservative signed Gaussian bound `m = 2 * exp (β ^ 2 * κ ^ 2 / 8)`.
It dominates the absolute exponential moment `∫ exp (κ * |t|)` of the actual
proposal measure `dllProposalMeasure β` (variance `β ^ 2 / 4`) through the
signed pair `exp (κ * t) + exp (-κ * t)`, for all real `β` and `κ`. -/
noncomputable def conservativeSignedGaussianBound (β κ : ℝ) : ℝ :=
  2 * Real.exp (β ^ 2 * κ ^ 2 / 8)

/-- The coercive even-time factor `B = m / (1 - η_c)` with
`m = conservativeSignedGaussianBound β κ` and `η_c = etaCentered β κ`; it is
used only where `η_c < 1` is proved or assumed. -/
noncomputable def evenTimeCoerciveBound (β κ : ℝ) : ℝ :=
  conservativeSignedGaussianBound β κ / (1 - etaCentered β κ)

theorem conservativeSignedGaussianBound_nonneg (β κ : ℝ) :
    0 ≤ conservativeSignedGaussianBound β κ := by
  unfold conservativeSignedGaussianBound
  positivity

theorem conservativeSignedGaussianBound_pos (β κ : ℝ) :
    0 < conservativeSignedGaussianBound β κ := by
  unfold conservativeSignedGaussianBound
  positivity

/-- The conservative signed Gaussian bound dominates the actual absolute
exponential moment of the proposal measure; this is the `m` used in every
Gaussian-averaging step below. -/
theorem integral_dllProposal_exp_abs_le_conservative (β κ : ℝ) :
    ∫ t, Real.exp (κ * |t|) ∂dllProposalMeasure β
      ≤ conservativeSignedGaussianBound β κ :=
  integral_dllProposal_exp_abs_le β κ

theorem evenTimeCoerciveBound_nonneg {β κ : ℝ} (h : etaCentered β κ < 1) :
    0 ≤ evenTimeCoerciveBound β κ := by
  unfold evenTimeCoerciveBound
  exact div_nonneg (conservativeSignedGaussianBound_nonneg β κ) (le_of_lt (sub_pos.mpr h))

theorem evenTimeCoerciveBound_pos {β κ : ℝ} (h : etaCentered β κ < 1) :
    0 < evenTimeCoerciveBound β κ := by
  unfold evenTimeCoerciveBound
  exact div_pos (conservativeSignedGaussianBound_pos β κ) (sub_pos.mpr h)

theorem evenTimeCoerciveBound_eq {β κ : ℝ} :
    evenTimeCoerciveBound β κ
      = conservativeSignedGaussianBound β κ / (1 - etaCentered β κ) := rfl

/-! ## Linearity of the actual physical evolution and filter -/

variable {D : ℕ}

/-- The actual real-time evolution is additive in the source; this is the
additive companion of `physicalRealTimeEvolution_sub_source`, proved on the
same original energy coordinates. -/
private theorem physicalRealTimeEvolution_add_source
    (H : Operator D) (hH : H.IsHermitian) (t : ℝ) (A B : Operator D) :
    physicalRealTimeEvolution H hH t (A + B) =
      physicalRealTimeEvolution H hH t A + physicalRealTimeEvolution H hH t B := by
  apply hermEnergyCoordinates_injective H hH
  simp only [hermEnergyCoordinates_add, hermEnergyCoordinates_physicalRealTimeEvolution]
  ext i j
  simp [bohrEvolution, mul_add]

/-- The actual Gaussian proposal filter is additive in the source, through its
real-time matrix integral representation. -/
private theorem physicalFilteredProposal_add
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A B : Operator D) :
    physicalFilteredProposal H hH β (A + B) =
      physicalFilteredProposal H hH β A + physicalFilteredProposal H hH β B := by
  rw [physicalFilteredProposal_eq_gaussianIntegral H hH β (A + B),
    physicalFilteredProposal_eq_gaussianIntegral H hH β A,
    physicalFilteredProposal_eq_gaussianIntegral H hH β B]
  simp only [physicalRealTimeEvolution_add_source]
  exact integral_add (physicalRealTimeEvolution_dllProposal_integrable H hH β A)
    (physicalRealTimeEvolution_dllProposal_integrable H hH β B)

/-- The actual Gaussian proposal filter is subtractive in the source. -/
private theorem physicalFilteredProposal_sub
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A B : Operator D) :
    physicalFilteredProposal H hH β (A - B) =
      physicalFilteredProposal H hH β A - physicalFilteredProposal H hH β B := by
  rw [physicalFilteredProposal_eq_gaussianIntegral H hH β (A - B),
    physicalFilteredProposal_eq_gaussianIntegral H hH β A,
    physicalFilteredProposal_eq_gaussianIntegral H hH β B]
  simp only [physicalRealTimeEvolution_sub_source]
  exact integral_sub (physicalRealTimeEvolution_dllProposal_integrable H hH β A)
    (physicalRealTimeEvolution_dllProposal_integrable H hH β B)

@[reducible] private noncomputable def evenFamilyContinuousENorm
    {P : Type*} [Fintype P] : ContinuousENorm (P → Operator D) :=
  inferInstanceAs (ContinuousENorm (P → Fin D → Fin D → ℂ))
attribute [local instance] evenFamilyContinuousENorm

variable {n : ℕ}

/-! ## Exact even-energy identity for the filtered complete family -/

set_option maxHeartbeats 400000 in
/-- Exact Hilbert identity for the complete filtered physical proposal family:
the even mean of the two time-evolved squared norms deviates from the
zero-time squared norm by the mean squares of the two first increments plus
the real pairing of the centered double increment with the zero-time vector.
Every original label and complex input is retained; the identity is exact and
uses no bound. -/
theorem kmsCommutatorVector_filteredLocalPauli_evenEnergy_identity
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β t : ℝ)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (‖kmsCommutatorVector (hermGibbs H hH β)
          (fun p => physicalRealTimeEvolution H hH t
            (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) Y‖ ^ 2
        + ‖kmsCommutatorVector (hermGibbs H hH β)
          (fun p => physicalRealTimeEvolution H hH (-t)
            (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) Y‖ ^ 2) / 2
      - ‖kmsCommutatorVector (hermGibbs H hH β)
          (fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ^ 2
      = (‖kmsCommutatorVector (hermGibbs H hH β)
            (fun p => physicalRealTimeEvolution H hH t
                (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
              - physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ^ 2
          + ‖kmsCommutatorVector (hermGibbs H hH β)
            (fun p => physicalRealTimeEvolution H hH (-t)
                (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
              - physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ^ 2) / 2
        + (⟪kmsCommutatorVector (hermGibbs H hH β)
              (fun p => physicalRealTimeEvolution H hH t
                  (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
                + physicalRealTimeEvolution H hH (-t)
                  (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
                - (2 : ℂ) • physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y,
            kmsCommutatorVector (hermGibbs H hH β)
              (fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y⟫).re := by
  set ρ := hermGibbs H hH β
  set Q : (Fin n × Fin 3) → Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
    fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
  set x := kmsCommutatorVector ρ Q Y with hx
  set ut := kmsCommutatorVector ρ (fun p => physicalRealTimeEvolution H hH t (Q p)) Y with hut
  set um := kmsCommutatorVector ρ (fun p => physicalRealTimeEvolution H hH (-t) (Q p)) Y with hum
  have hux : ut - x = kmsCommutatorVector ρ
      (fun p => physicalRealTimeEvolution H hH t (Q p) - Q p) Y := by
    rw [hut, hx, ← kmsCommutatorVector_sub]
    rfl
  have hmx : um - x = kmsCommutatorVector ρ
      (fun p => physicalRealTimeEvolution H hH (-t) (Q p) - Q p) Y := by
    rw [hum, hx, ← kmsCommutatorVector_sub]
    rfl
  have hpair : (⟪x, ut - x⟫ + ⟪x, um - x⟫ : ℂ).re
      = (⟪(ut - x) + (um - x), x⟫ : ℂ).re := by
    rw [← inner_add_right, ← _root_.inner_conj_symm (𝕜 := ℂ)]
    exact Complex.conj_re _
  have hid := hilbert_even_energy_identity x (ut - x) (um - x)
  rw [add_sub_cancel, add_sub_cancel, hpair] at hid
  have huv : kmsCommutatorVector ρ (fun p => physicalRealTimeEvolution H hH t (Q p) - Q p) Y
      + kmsCommutatorVector ρ (fun p => physicalRealTimeEvolution H hH (-t) (Q p) - Q p) Y
      = kmsCommutatorVector ρ
        (fun p => physicalRealTimeEvolution H hH t (Q p)
          + physicalRealTimeEvolution H hH (-t) (Q p) - (2 : ℂ) • (Q p)) Y := by
    have haddfam : (fun p => physicalRealTimeEvolution H hH t (Q p) - Q p)
        + (fun p => physicalRealTimeEvolution H hH (-t) (Q p) - Q p)
        = (fun p => physicalRealTimeEvolution H hH t (Q p)
          + physicalRealTimeEvolution H hH (-t) (Q p) - (2 : ℂ) • (Q p)) := by
      funext p
      simp only [Pi.add_apply]
      rw [two_smul ℂ (Q p)]
      abel
    have h := (kmsCommutatorVectorCLM (ρ := ρ) Y).map_add
      (fun p => physicalRealTimeEvolution H hH t (Q p) - Q p)
      (fun p => physicalRealTimeEvolution H hH (-t) (Q p) - Q p)
    simp only [kmsCommutatorVectorCLM_apply] at h
    rw [← h, haddfam]
  rw [hux, hmx, hut, hum, huv, hx] at hid
  exact hid

/-! ## Gaussian-averaged bare growth for the complete local Pauli family -/

variable {ι : Type*} [Fintype ι]

set_option maxHeartbeats 2000000 in
/-- The bare family vector at the adjoint-evolved input is bounded on average
by the conservative signed Gaussian bound `m` times the bare norm: Gaussian
averaging of the proved bare growth `exp (κ |t|)`, with the exact covariance
identity and actual vector integrability. -/
theorem kmsCommutatorVector_localPauli_timeAverage_abs_growth_le
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    ∫ t, ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) (physicalRealTimeEvolution (pauliProductHamiltonian w J) hH (-t) Y)‖
        ∂dllProposalMeasure β ≤
      conservativeSignedGaussianBound β (noncommutingPauliSharpRate β K k) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ := by
  let H := pauliProductHamiltonian w J
  let ρ := hermGibbs H hH β
  let κ := noncommutingPauliSharpRate β K k
  have hpt (t : ℝ) : ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
        (physicalRealTimeEvolution H hH (-t) Y)‖ ≤
      Real.exp (κ * |t|) * ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ := by
    have hg := kmsCommutatorVector_localPauli_growth_sharp w J hH β K hK0 k hk1 hk hK hsmall
      Y (-t)
    rw [abs_neg] at hg
    exact hg
  have hdom : Integrable (fun t : ℝ => Real.exp (κ * |t|) *
      ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖) (dllProposalMeasure β) :=
    (dllProposal_exp_abs_integrable β κ).mul_const _
  have hfi : Integrable (fun t : ℝ => ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
      (physicalRealTimeEvolution H hH (-t) Y)‖) (dllProposalMeasure β) :=
    (kmsCommutatorVector_physicalTime_integrable H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y).norm.congr
      (Filter.Eventually.of_forall fun t =>
        kmsCommutatorVector_norm_evolved_family H hH β t (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y)
  calc
    _ ≤ ∫ t, Real.exp (κ * |t|) * ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖
        ∂dllProposalMeasure β := by exact integral_mono hfi hdom hpt
    _ = ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ *
        ∫ t, Real.exp (κ * |t|) ∂dllProposalMeasure β := by
      rw [integral_mul_const]
      ring
    _ ≤ ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ *
        conservativeSignedGaussianBound β κ :=
      by exact mul_le_mul_of_nonneg_left (integral_dllProposal_exp_abs_le_conservative β κ) (norm_nonneg _)
    _ = conservativeSignedGaussianBound β κ *
        ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ := by ring

/-! ## Filtered first and centered increments from the actual bare bounds -/

set_option maxHeartbeats 400000 in
/-- First time increment of the complete filtered family, bounded by
`m * (exp (κ |t|) - 1) * ‖D_P Y‖` with the conservative signed Gaussian bound
`m`: the actual collective bare first-increment bound, transported by exact
time covariance and averaged with the bare growth bound. -/
theorem kmsCommutatorVector_filteredLocalPauli_firstIncrement_le
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t
            (physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
          - physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ≤
      conservativeSignedGaussianBound β (noncommutingPauliSharpRate β K k) *
        (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ := by
  let H := pauliProductHamiltonian w J
  let ρ := hermGibbs H hH β
  let κ := noncommutingPauliSharpRate β K k
  let P := Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n
  have hκ0 : 0 ≤ κ := noncommutingPauliSharpRate_nonneg β K k
  have hexpm1 : 0 ≤ Real.exp (κ * |t|) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hκ0 (abs_nonneg t)))
  have hG : 0 ≤ ‖kmsCommutatorVector ρ P Y‖ := norm_nonneg _
  have hq : (fun p => physicalRealTimeEvolution H hH t
        (physicalFilteredProposal H hH β (P p))
      - physicalFilteredProposal H hH β (P p))
      = (fun p => physicalFilteredProposal H hH β
        (physicalRealTimeEvolution H hH t (P p) - P p)) := by
    funext p
    rw [physicalFilteredProposal_sub, physicalFilteredProposal_physicalRealTimeEvolution]
  have hInt : kmsCommutatorVector ρ
      (fun p => physicalRealTimeEvolution H hH t
        (physicalFilteredProposal H hH β (P p))
      - physicalFilteredProposal H hH β (P p)) Y
      = ∫ s, kmsCommutatorVector ρ
        (fun p => physicalRealTimeEvolution H hH s
          (physicalRealTimeEvolution H hH t (P p) - P p)) Y ∂dllProposalMeasure β := by
    rw [hq, kmsCommutatorVector_physicalFilteredProposal_integral H hH β
      (fun p => physicalRealTimeEvolution H hH t (P p) - P p) Y]
  have hpt (s : ℝ) : ‖kmsCommutatorVector ρ
        (fun p => physicalRealTimeEvolution H hH s
          (physicalRealTimeEvolution H hH t (P p) - P p)) Y‖
      ≤ (Real.exp (κ * |t|) - 1) * Real.exp (κ * |s|) *
        ‖kmsCommutatorVector ρ P Y‖ := by
    rw [kmsCommutatorVector_norm_evolved_family H hH β s
      (fun p => physicalRealTimeEvolution H hH t (P p) - P p) Y]
    have htd := kmsCommutatorVector_localPauli_timeDifference_le w J hH β K hK0 k hk1 hk hK
      hsmall (physicalRealTimeEvolution H hH (-s) Y) t
    have hg := kmsCommutatorVector_localPauli_growth_sharp w J hH β K hK0 k hk1 hk hK hsmall
      Y (-s)
    rw [abs_neg] at hg
    calc
      _ ≤ (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1) *
          ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
            (physicalRealTimeEvolution H hH (-s) Y)‖ := by exact htd
      _ ≤ (Real.exp (κ * |t|) - 1) * (Real.exp (κ * |s|) * ‖kmsCommutatorVector ρ P Y‖) :=
        by exact mul_le_mul_of_nonneg_left hg hexpm1
      _ = (Real.exp (κ * |t|) - 1) * Real.exp (κ * |s|) *
          ‖kmsCommutatorVector ρ P Y‖ := by ring
  have hdom : Integrable (fun s : ℝ =>
      (Real.exp (κ * |t|) - 1) * Real.exp (κ * |s|) * ‖kmsCommutatorVector ρ P Y‖)
      (dllProposalMeasure β) := by
    convert (dllProposal_exp_abs_integrable β κ).const_mul
      ((Real.exp (κ * |t|) - 1) * ‖kmsCommutatorVector ρ P Y‖) using 1
    funext s
    ring
  have hfi : Integrable (fun s : ℝ => ‖kmsCommutatorVector ρ
      (fun p => physicalRealTimeEvolution H hH s
        (physicalRealTimeEvolution H hH t (P p) - P p)) Y‖) (dllProposalMeasure β) := by
    apply Integrable.norm
    apply integrable_kmsCommutatorVector ρ Y
    apply integrable_pi_iff.mpr
    intro p
    exact physicalRealTimeEvolution_dllProposal_integrable H hH β
      (physicalRealTimeEvolution H hH t (P p) - P p)
  calc
    _ = ‖∫ s, kmsCommutatorVector ρ
        (fun p => physicalRealTimeEvolution H hH s
          (physicalRealTimeEvolution H hH t (P p) - P p)) Y ∂dllProposalMeasure β‖ := by
      rw [hInt]
    _ ≤ ∫ s, ‖kmsCommutatorVector ρ
        (fun p => physicalRealTimeEvolution H hH s
          (physicalRealTimeEvolution H hH t (P p) - P p)) Y‖ ∂dllProposalMeasure β :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ s, (Real.exp (κ * |t|) - 1) * Real.exp (κ * |s|) *
        ‖kmsCommutatorVector ρ P Y‖ ∂dllProposalMeasure β :=
      integral_mono hfi hdom hpt
    _ = (Real.exp (κ * |t|) - 1) * ‖kmsCommutatorVector ρ P Y‖ *
        ∫ s, Real.exp (κ * |s|) ∂dllProposalMeasure β := by
      have hconv : (fun s : ℝ => (Real.exp (κ * |t|) - 1) * Real.exp (κ * |s|) *
          ‖kmsCommutatorVector ρ P Y‖)
          = (fun s : ℝ => ((Real.exp (κ * |t|) - 1) * ‖kmsCommutatorVector ρ P Y‖) *
            Real.exp (κ * |s|)) := by
        funext s
        ring
      rw [hconv, integral_const_mul]
    _ ≤ (Real.exp (κ * |t|) - 1) * ‖kmsCommutatorVector ρ P Y‖ *
        conservativeSignedGaussianBound β κ :=
      by exact mul_le_mul_of_nonneg_left (integral_dllProposal_exp_abs_le_conservative β κ) (mul_nonneg hexpm1 hG)
    _ = conservativeSignedGaussianBound β κ * (Real.exp (κ * |t|) - 1) *
        ‖kmsCommutatorVector ρ P Y‖ := by ring

set_option maxHeartbeats 400000 in
/-- Centered double time increment of the complete filtered family, bounded by
`2 * √2 * m * (exp (κ |t|) - 1 - κ |t|) * ‖D_P Y‖` with the conservative
signed Gaussian bound `m`: the actual collective centered bare time bound of
`NoncommutingCenteredTime` (genuine second-source estimate), transported by
exact time covariance and averaged with the bare growth bound. -/
theorem kmsCommutatorVector_filteredLocalPauli_centeredIncrement_le
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t
            (physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
          + physicalRealTimeEvolution (pauliProductHamiltonian w J) hH (-t)
            (physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
          - (2 : ℂ) • physicalFilteredProposal (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ≤
      2 * Real.sqrt 2 *
        conservativeSignedGaussianBound β (noncommutingPauliSharpRate β K k) *
        gaussianCenteredRemainder (noncommutingPauliSharpRate β K k) t *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ := by
  let H := pauliProductHamiltonian w J
  let ρ := hermGibbs H hH β
  let κ := noncommutingPauliSharpRate β K k
  let P := Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n
  have hκ0 : 0 ≤ κ := noncommutingPauliSharpRate_nonneg β K k
  have hG : 0 ≤ ‖kmsCommutatorVector ρ P Y‖ := norm_nonneg _
  have hr0 : 0 ≤ gaussianCenteredRemainder κ t := by
    unfold gaussianCenteredRemainder
    have h := Real.add_one_le_exp (κ * |t|)
    linarith
  have hc : 0 ≤ 2 * Real.sqrt 2 * gaussianCenteredRemainder κ t := by
    positivity
  have hq : (fun p => physicalRealTimeEvolution H hH t
        (physicalFilteredProposal H hH β (P p))
      + physicalRealTimeEvolution H hH (-t)
        (physicalFilteredProposal H hH β (P p))
      - (2 : ℂ) • physicalFilteredProposal H hH β (P p))
      = (fun p => physicalFilteredProposal H hH β
        (physicalRealTimeEvolution H hH t (P p)
          + physicalRealTimeEvolution H hH (-t) (P p) - (2 : ℂ) • (P p))) := by
    funext p
    rw [physicalFilteredProposal_sub, physicalFilteredProposal_add,
      physicalFilteredProposal_smul,
      physicalFilteredProposal_physicalRealTimeEvolution,
      physicalFilteredProposal_physicalRealTimeEvolution]
  have hInt : kmsCommutatorVector ρ
      (fun p => physicalRealTimeEvolution H hH t
          (physicalFilteredProposal H hH β (P p))
        + physicalRealTimeEvolution H hH (-t)
          (physicalFilteredProposal H hH β (P p))
        - (2 : ℂ) • physicalFilteredProposal H hH β (P p)) Y
      = ∫ s, kmsCommutatorVector ρ
        (fun p => physicalRealTimeEvolution H hH s
          (physicalRealTimeEvolution H hH t (P p)
            + physicalRealTimeEvolution H hH (-t) (P p) - (2 : ℂ) • (P p))) Y
        ∂dllProposalMeasure β := by
    rw [hq, kmsCommutatorVector_physicalFilteredProposal_integral H hH β
      (fun p => physicalRealTimeEvolution H hH t (P p)
        + physicalRealTimeEvolution H hH (-t) (P p) - (2 : ℂ) • (P p)) Y]
  have hpt (s : ℝ) : ‖kmsCommutatorVector ρ
        (fun p => physicalRealTimeEvolution H hH s
          (physicalRealTimeEvolution H hH t (P p)
            + physicalRealTimeEvolution H hH (-t) (P p) - (2 : ℂ) • (P p))) Y‖
      ≤ 2 * Real.sqrt 2 * gaussianCenteredRemainder κ t * Real.exp (κ * |s|) *
        ‖kmsCommutatorVector ρ P Y‖ := by
    rw [kmsCommutatorVector_norm_evolved_family H hH β s
      (fun p => physicalRealTimeEvolution H hH t (P p)
        + physicalRealTimeEvolution H hH (-t) (P p) - (2 : ℂ) • (P p)) Y]
    have hct := kmsCommutatorVector_localPauli_centeredTimeDifference_le w J hH β K hK0 k
      hk1 hk hK hsmall (physicalRealTimeEvolution H hH (-s) Y) t
    have hg := kmsCommutatorVector_localPauli_growth_sharp w J hH β K hK0 k hk1 hk hK hsmall
      Y (-s)
    rw [abs_neg] at hg
    calc
      _ ≤ 2 * Real.sqrt 2 *
          (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1
            - noncommutingPauliSharpRate β K k * |t|) *
          ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
            (physicalRealTimeEvolution H hH (-s) Y)‖ := by exact hct
      _ = 2 * Real.sqrt 2 * gaussianCenteredRemainder κ t *
          ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
            (physicalRealTimeEvolution H hH (-s) Y)‖ := by
        unfold gaussianCenteredRemainder; rfl
      _ ≤ 2 * Real.sqrt 2 * gaussianCenteredRemainder κ t *
          (Real.exp (κ * |s|) * ‖kmsCommutatorVector ρ P Y‖) :=
        by exact mul_le_mul_of_nonneg_left hg hc
      _ = 2 * Real.sqrt 2 * gaussianCenteredRemainder κ t * Real.exp (κ * |s|) *
          ‖kmsCommutatorVector ρ P Y‖ := by ring
  have hdom : Integrable (fun s : ℝ =>
      2 * Real.sqrt 2 * gaussianCenteredRemainder κ t * Real.exp (κ * |s|) *
        ‖kmsCommutatorVector ρ P Y‖) (dllProposalMeasure β) := by
    convert (dllProposal_exp_abs_integrable β κ).const_mul
      (2 * Real.sqrt 2 * gaussianCenteredRemainder κ t * ‖kmsCommutatorVector ρ P Y‖) using 1
    funext s
    ring
  have hfi : Integrable (fun s : ℝ => ‖kmsCommutatorVector ρ
      (fun p => physicalRealTimeEvolution H hH s
        (physicalRealTimeEvolution H hH t (P p)
          + physicalRealTimeEvolution H hH (-t) (P p) - (2 : ℂ) • (P p))) Y‖)
      (dllProposalMeasure β) := by
    apply Integrable.norm
    apply integrable_kmsCommutatorVector ρ Y
    apply integrable_pi_iff.mpr
    intro p
    exact physicalRealTimeEvolution_dllProposal_integrable H hH β
      (physicalRealTimeEvolution H hH t (P p)
        + physicalRealTimeEvolution H hH (-t) (P p) - (2 : ℂ) • (P p))
  calc
    _ = ‖∫ s, kmsCommutatorVector ρ
        (fun p => physicalRealTimeEvolution H hH s
          (physicalRealTimeEvolution H hH t (P p)
            + physicalRealTimeEvolution H hH (-t) (P p) - (2 : ℂ) • (P p))) Y
        ∂dllProposalMeasure β‖ := by
      rw [hInt]
    _ ≤ ∫ s, ‖kmsCommutatorVector ρ
        (fun p => physicalRealTimeEvolution H hH s
          (physicalRealTimeEvolution H hH t (P p)
            + physicalRealTimeEvolution H hH (-t) (P p) - (2 : ℂ) • (P p))) Y‖
        ∂dllProposalMeasure β := by exact norm_integral_le_integral_norm _
    _ ≤ ∫ s, 2 * Real.sqrt 2 * gaussianCenteredRemainder κ t * Real.exp (κ * |s|) *
        ‖kmsCommutatorVector ρ P Y‖ ∂dllProposalMeasure β :=
      integral_mono hfi hdom hpt
    _ = 2 * Real.sqrt 2 * gaussianCenteredRemainder κ t * ‖kmsCommutatorVector ρ P Y‖ *
        ∫ s, Real.exp (κ * |s|) ∂dllProposalMeasure β := by
      have hconv : (fun s : ℝ => 2 * Real.sqrt 2 * gaussianCenteredRemainder κ t *
          Real.exp (κ * |s|) * ‖kmsCommutatorVector ρ P Y‖)
          = (fun s : ℝ =>
            (2 * Real.sqrt 2 * gaussianCenteredRemainder κ t * ‖kmsCommutatorVector ρ P Y‖) *
            Real.exp (κ * |s|)) := by
        funext s
        ring
      rw [hconv, integral_const_mul]
    _ ≤ 2 * Real.sqrt 2 * gaussianCenteredRemainder κ t * ‖kmsCommutatorVector ρ P Y‖ *
        conservativeSignedGaussianBound β κ :=
      by exact mul_le_mul_of_nonneg_left (integral_dllProposal_exp_abs_le_conservative β κ) (mul_nonneg hc hG)
    _ = 2 * Real.sqrt 2 * conservativeSignedGaussianBound β κ *
        gaussianCenteredRemainder κ t * ‖kmsCommutatorVector ρ P Y‖ := by ring

/-! ## Main filtered even-time deviation -/

set_option maxHeartbeats 400000 in
/-- Even-time deviation O(t²) for the complete filtered physical DLL proposal
energy at the actual collective Hilbert level: with the derived sharp rate
`κ = noncommutingPauliSharpRate β K k`, the proved centered error
`η_c = etaCentered β κ < 1`, the conservative signed Gaussian bound
`m = 2 * exp (β ^ 2 * κ ^ 2 / 8)` and `B = m / (1 - η_c)`,

`|(F t + F (-t)) / 2 - F 0| ≤
    (B ^ 2 * (exp (κ |t|) - 1) ^ 2 +
      2 * √2 * B * (exp (κ |t|) - 1 - κ |t|)) * F 0`

where `F t = ‖D_(U_t Q) Y‖ ^ 2` for the complete filtered family
`Q p = physicalFilteredProposal H hH β (localPauliMatrix n p)`. All original
proposals, axes, word coefficients and the arbitrary complex input `Y` are
retained; the rate, `m`, `B` and both increments are derived, not supplied. -/
theorem kmsCommutatorVector_filteredLocalPauli_evenTimeEnergy_deviation_le
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    |(‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
            (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t
              (physicalFilteredProposal (pauliProductHamiltonian w J) hH β
                (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) Y‖ ^ 2
        + ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
            (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH (-t)
              (physicalFilteredProposal (pauliProductHamiltonian w J) hH β
                (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) Y‖ ^ 2) / 2
      - ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ^ 2| ≤
      (evenTimeCoerciveBound β (noncommutingPauliSharpRate β K k) ^ 2 *
            (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1) ^ 2
          + 2 * Real.sqrt 2 *
            evenTimeCoerciveBound β (noncommutingPauliSharpRate β K k) *
            (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1
              - noncommutingPauliSharpRate β K k * |t|)) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ^ 2 := by
  let H := pauliProductHamiltonian w J
  let ρ := hermGibbs H hH β
  let κ := noncommutingPauliSharpRate β K k
  let η := etaCentered β κ
  let m := conservativeSignedGaussianBound β κ
  let B := evenTimeCoerciveBound β κ
  let P := Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n
  let Q := fun p => physicalFilteredProposal H hH β (P p)
  have hκ0 : 0 ≤ κ := noncommutingPauliSharpRate_nonneg β K k
  have hη0 : 0 ≤ η := etaCentered_nonneg β κ
  have hB0 : 0 < B := evenTimeCoerciveBound_pos heta
  have hden : 0 < 1 - η := sub_pos.mpr (by
    dsimp only [η, κ]; exact heta)
  have hexpm1 : 0 ≤ Real.exp (κ * |t|) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hκ0 (abs_nonneg t)))
  have hr0 : 0 ≤ gaussianCenteredRemainder κ t := by
    unfold gaussianCenteredRemainder
    have h := Real.add_one_le_exp (κ * |t|)
    linarith
  set x := kmsCommutatorVector ρ Q Y with hx
  set u := kmsCommutatorVector ρ
    (fun p => physicalRealTimeEvolution H hH t (Q p) - Q p) Y with hu
  set v := kmsCommutatorVector ρ
    (fun p => physicalRealTimeEvolution H hH (-t) (Q p) - Q p) Y with hv
  set wvec := kmsCommutatorVector ρ
    (fun p => physicalRealTimeEvolution H hH t (Q p)
      + physicalRealTimeEvolution H hH (-t) (Q p) - (2 : ℂ) • (Q p)) Y with hw
  set G := ‖kmsCommutatorVector ρ P Y‖ with hG
  -- centered coercivity: bare norm controlled by the filtered norm
  have hcoerce' : G * (1 - η) ≤ ‖x‖ := by
    have h := (kmsCommutatorVector_filteredLocalPauli_two_sided_centered
      w J hH β K hK0 k hk1 hk hK hsmall Y).1
    change ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ *
        (1 - etaCentered β (noncommutingPauliSharpRate β K k)) ≤
      ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖
    nlinarith
  -- the three collective increments of the filtered family
  have h1 : ‖u‖ ≤ m * (Real.exp (κ * |t|) - 1) * G := by
    rw [hu, hG]
    exact kmsCommutatorVector_filteredLocalPauli_firstIncrement_le
      w J hH β K hK0 k hk1 hk hK hsmall Y t
  have h2 : ‖v‖ ≤ m * (Real.exp (κ * |t|) - 1) * G := by
    rw [hv, hG]
    have h := kmsCommutatorVector_filteredLocalPauli_firstIncrement_le
      w J hH β K hK0 k hk1 hk hK hsmall Y (-t)
    rw [abs_neg] at h
    exact h
  have h3 : ‖wvec‖ ≤ 2 * Real.sqrt 2 * m * gaussianCenteredRemainder κ t * G := by
    rw [hw, hG]
    exact kmsCommutatorVector_filteredLocalPauli_centeredIncrement_le
      w J hH β K hK0 k hk1 hk hK hsmall Y t
  have hsum : u + v = wvec := by
    rw [hu, hv, hw]
    have haddfam : (fun p => physicalRealTimeEvolution H hH t (Q p) - Q p)
        + (fun p => physicalRealTimeEvolution H hH (-t) (Q p) - Q p)
        = (fun p => physicalRealTimeEvolution H hH t (Q p)
          + physicalRealTimeEvolution H hH (-t) (Q p) - (2 : ℂ) • (Q p)) := by
      funext p
      simp only [Pi.add_apply]
      rw [two_smul ℂ (Q p)]
      abel
    have h := (kmsCommutatorVectorCLM (ρ := ρ) Y).map_add
      (fun p => physicalRealTimeEvolution H hH t (Q p) - Q p)
      (fun p => physicalRealTimeEvolution H hH (-t) (Q p) - Q p)
    simp only [kmsCommutatorVectorCLM_apply] at h
    rw [← h, haddfam]
  -- transfer the increments to the filtered norm
  have huB : ‖u‖ ≤ B * (Real.exp (κ * |t|) - 1) * ‖x‖ := by
    have h := norm_le_of_centered_transfer u x m (Real.exp (κ * |t|) - 1) G η
      hden (mul_nonneg (conservativeSignedGaussianBound_nonneg β κ) hexpm1) h1 hcoerce'
    have hB : B * (Real.exp (κ * |t|) - 1) * ‖x‖
        = (m / (1 - η)) * (Real.exp (κ * |t|) - 1) * ‖x‖ := rfl
    rw [hB]
    exact h
  have hvB : ‖v‖ ≤ B * (Real.exp (κ * |t|) - 1) * ‖x‖ := by
    have h := norm_le_of_centered_transfer v x m (Real.exp (κ * |t|) - 1) G η
      hden (mul_nonneg (conservativeSignedGaussianBound_nonneg β κ) hexpm1) h2 hcoerce'
    have hB : B * (Real.exp (κ * |t|) - 1) * ‖x‖
        = (m / (1 - η)) * (Real.exp (κ * |t|) - 1) * ‖x‖ := rfl
    rw [hB]
    exact h
  have hwB : ‖wvec‖ ≤ 2 * Real.sqrt 2 * B * gaussianCenteredRemainder κ t * ‖x‖ := by
    have h := norm_le_of_centered_transfer wvec x (2 * Real.sqrt 2 * m)
      (gaussianCenteredRemainder κ t) G η hden
      (mul_nonneg (mul_nonneg (by positivity) (conservativeSignedGaussianBound_nonneg β κ)) hr0)
      h3 hcoerce'
    rw [mul_div_assoc] at h
    have hB : 2 * Real.sqrt 2 * B * gaussianCenteredRemainder κ t * ‖x‖
        = 2 * Real.sqrt 2 * (m / (1 - η)) * gaussianCenteredRemainder κ t * ‖x‖ := rfl
    rw [hB]
    exact h
  -- exact identity and final assembly
  have habs := hilbert_even_energy_abs_le x u v
  have hxu : x + u = kmsCommutatorVector ρ
      (fun p => physicalRealTimeEvolution H hH t (Q p)) Y := by
    rw [hx, hu]
    have haddfam : Q + (fun p => physicalRealTimeEvolution H hH t (Q p) - Q p)
        = (fun p => physicalRealTimeEvolution H hH t (Q p)) := by
      funext p
      simp only [Pi.add_apply]
      abel
    have h := (kmsCommutatorVectorCLM (ρ := ρ) Y).map_add Q
      (fun p => physicalRealTimeEvolution H hH t (Q p) - Q p)
    simp only [kmsCommutatorVectorCLM_apply] at h
    rw [← h, haddfam]
  have hxv : x + v = kmsCommutatorVector ρ
      (fun p => physicalRealTimeEvolution H hH (-t) (Q p)) Y := by
    rw [hx, hv]
    have haddfam : Q + (fun p => physicalRealTimeEvolution H hH (-t) (Q p) - Q p)
        = (fun p => physicalRealTimeEvolution H hH (-t) (Q p)) := by
      funext p
      simp only [Pi.add_apply]
      abel
    have h := (kmsCommutatorVectorCLM (ρ := ρ) Y).map_add Q
      (fun p => physicalRealTimeEvolution H hH (-t) (Q p) - Q p)
    simp only [kmsCommutatorVectorCLM_apply] at h
    rw [← h, haddfam]
  -- mean squares bound
  have hmean : (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2
      ≤ B ^ 2 * (Real.exp (κ * |t|) - 1) ^ 2 * ‖x‖ ^ 2 := by
    have h1' : ‖u‖ ^ 2 ≤ (B * (Real.exp (κ * |t|) - 1) * ‖x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) huB 2
    have h2' : ‖v‖ ^ 2 ≤ (B * (Real.exp (κ * |t|) - 1) * ‖x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hvB 2
    have hsum' := add_le_add h1' h2'
    calc
      (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2
          ≤ ((B * (Real.exp (κ * |t|) - 1) * ‖x‖) ^ 2
            + (B * (Real.exp (κ * |t|) - 1) * ‖x‖) ^ 2) / 2 :=
        by exact div_le_div_of_nonneg_right hsum' (by norm_num)
      _ = (B * (Real.exp (κ * |t|) - 1) * ‖x‖) ^ 2 := by ring
      _ = B ^ 2 * (Real.exp (κ * |t|) - 1) ^ 2 * ‖x‖ ^ 2 := by ring
  have hpair' : ‖x‖ * ‖u + v‖
      ≤ 2 * Real.sqrt 2 * B * gaussianCenteredRemainder κ t * ‖x‖ ^ 2 := by
    rw [hsum]
    calc
      ‖x‖ * ‖wvec‖
          ≤ ‖x‖ * (2 * Real.sqrt 2 * B * gaussianCenteredRemainder κ t * ‖x‖) :=
        by exact mul_le_mul_of_nonneg_left hwB (norm_nonneg _)
      _ = 2 * Real.sqrt 2 * B * gaussianCenteredRemainder κ t * ‖x‖ ^ 2 := by
        rw [mul_assoc]
        ring
  have hfin : |(‖kmsCommutatorVector ρ
        (fun p => physicalRealTimeEvolution H hH t (Q p)) Y‖ ^ 2
        + ‖kmsCommutatorVector ρ
          (fun p => physicalRealTimeEvolution H hH (-t) (Q p)) Y‖ ^ 2) / 2
        - ‖x‖ ^ 2|
      ≤ (B ^ 2 * (Real.exp (κ * |t|) - 1) ^ 2
          + 2 * Real.sqrt 2 * B * gaussianCenteredRemainder κ t) * ‖x‖ ^ 2 := by
    have hxu' : kmsCommutatorVector ρ (fun p => physicalRealTimeEvolution H hH t (Q p)) Y
        = x + u := hxu.symm
    have hxv' : kmsCommutatorVector ρ (fun p => physicalRealTimeEvolution H hH (-t) (Q p)) Y
        = x + v := hxv.symm
    rw [hxu', hxv']
    calc
      |(‖x + u‖ ^ 2 + ‖x + v‖ ^ 2) / 2 - ‖x‖ ^ 2|
          ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 + ‖x‖ * ‖u + v‖ := by exact habs
      _ ≤ B ^ 2 * (Real.exp (κ * |t|) - 1) ^ 2 * ‖x‖ ^ 2
          + 2 * Real.sqrt 2 * B * gaussianCenteredRemainder κ t * ‖x‖ ^ 2 :=
        by exact add_le_add hmean hpair'
      _ = (B ^ 2 * (Real.exp (κ * |t|) - 1) ^ 2
          + 2 * Real.sqrt 2 * B * gaussianCenteredRemainder κ t) * ‖x‖ ^ 2 := by ring
  -- factor ‖x‖ ^ 2 and present the target shape
  have hgoalshape : (evenTimeCoerciveBound β (noncommutingPauliSharpRate β K k) ^ 2 *
          (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1) ^ 2
        + 2 * Real.sqrt 2 * evenTimeCoerciveBound β (noncommutingPauliSharpRate β K k) *
          (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1
            - noncommutingPauliSharpRate β K k * |t|)) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ^ 2
      = (B ^ 2 * (Real.exp (κ * |t|) - 1) ^ 2
          + 2 * Real.sqrt 2 * B * gaussianCenteredRemainder κ t) * ‖x‖ ^ 2 := rfl
  rw [hgoalshape]
  exact hfin

/-! ## Full physical endpoint with the original 1/(6n) proposals -/

set_option maxHeartbeats 400000 in
/-- Full physical even-time deviation endpoint: the original time-phased DLL
plain energy of the original `normalizedLocalPauli` proposals (exact
`1 / (6 * n)` proposal factor), the original word Hamiltonian, the original
Gibbs state and every complex input `X` satisfies the same quadratic even-time
deviation, with `B = m / (1 - η_c)`, `m = 2 * exp (β ^ 2 * κ ^ 2 / 8)` and
`κ = noncommutingPauliSharpRate β K k`. No external multiplier or desired
comparison is supplied. -/
theorem physicalDllTimePlainEnergy_evenTime_deviation_le_noncommuting
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (t : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |(physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β t
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
        + physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β (-t)
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) / 2
      - physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      (evenTimeCoerciveBound β (noncommutingPauliSharpRate β K k) ^ 2 *
            (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1) ^ 2
          + 2 * Real.sqrt 2 *
            evenTimeCoerciveBound β (noncommutingPauliSharpRate β K k) *
            (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1
              - noncommutingPauliSharpRate β K k * |t|)) *
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  let H := pauliProductHamiltonian w J
  let ρ := hermGibbs H hH β
  let κ := noncommutingPauliSharpRate β K k
  let B := evenTimeCoerciveBound β κ
  apply comparison_of_thermalSandwich_comparison
    (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef (pauliProductHamiltonian w J) hH β) _ _ _ _ X
  intro Y
  rw [physicalDllTimePlainEnergy_eq_filteredGradient hn,
    physicalDllTimePlainEnergy_eq_filteredGradient hn,
    physicalDllPlainEnergy_eq_filteredGradient hn,
    physicalPauliFilteredGradient_eq_kmsCommutatorVector_norm_sq,
    physicalPauliFilteredGradient_eq_kmsCommutatorVector_norm_sq,
    physicalPauliFilteredGradient_eq_kmsCommutatorVector_norm_sq]
  -- convert the input-evolved norms to family-evolved norms
  have hnt : ‖kmsCommutatorVector ρ
        (fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
        (physicalRealTimeEvolution H hH (-t) Y)‖
      = ‖kmsCommutatorVector ρ
        (fun p => physicalRealTimeEvolution H hH t
          (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) Y‖ :=
    (kmsCommutatorVector_norm_evolved_family H hH β t
      (fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y).symm
  have hnt' : ‖kmsCommutatorVector ρ
        (fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
        (physicalRealTimeEvolution H hH (- -t) Y)‖
      = ‖kmsCommutatorVector ρ
        (fun p => physicalRealTimeEvolution H hH (-t)
          (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) Y‖ :=
    (kmsCommutatorVector_norm_evolved_family H hH β (-t)
      (fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y).symm
  rw [hnt, hnt']
  -- scalar reorganization: the exact 1/(6n) factor
  have hscale : (0 : ℝ) ≤ 1 / (6 * (n : ℝ)) := by positivity
  have hz : ((1 / (6 * (n : ℝ))) *
          (‖kmsCommutatorVector ρ
              (fun p => physicalRealTimeEvolution H hH t
                (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) Y‖ ^ 2)
        + (1 / (6 * (n : ℝ))) *
          (‖kmsCommutatorVector ρ
              (fun p => physicalRealTimeEvolution H hH (-t)
                (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) Y‖ ^ 2)) / 2
        - (1 / (6 * (n : ℝ))) *
          ‖kmsCommutatorVector ρ
            (fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ^ 2
      = (1 / (6 * (n : ℝ))) *
        ((‖kmsCommutatorVector ρ
              (fun p => physicalRealTimeEvolution H hH t
                (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) Y‖ ^ 2
          + ‖kmsCommutatorVector ρ
              (fun p => physicalRealTimeEvolution H hH (-t)
                (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) Y‖ ^ 2) / 2
          - ‖kmsCommutatorVector ρ
              (fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ^ 2) := by
    ring
  rw [hz, abs_mul, abs_of_nonneg hscale]
  have hmain := kmsCommutatorVector_filteredLocalPauli_evenTimeEnergy_deviation_le
    w J hH β K hK0 k hk1 hk hK hsmall heta Y t
  have hm := mul_le_mul_of_nonneg_left hmain hscale
  have hrearr : (evenTimeCoerciveBound β (noncommutingPauliSharpRate β K k) ^ 2 *
          (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1) ^ 2
        + 2 * Real.sqrt 2 * evenTimeCoerciveBound β (noncommutingPauliSharpRate β K k) *
          (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1
            - noncommutingPauliSharpRate β K k * |t|)) *
        ((1 / (6 * (n : ℝ))) *
          ‖kmsCommutatorVector ρ
            (fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ^ 2)
      = (1 / (6 * (n : ℝ))) *
        ((evenTimeCoerciveBound β (noncommutingPauliSharpRate β K k) ^ 2 *
            (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1) ^ 2
          + 2 * Real.sqrt 2 * evenTimeCoerciveBound β (noncommutingPauliSharpRate β K k) *
            (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1
              - noncommutingPauliSharpRate β K k * |t|)) *
          ‖kmsCommutatorVector ρ
            (fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ^ 2) := by
    ring
  rw [hrearr]
  exact hm

end QuantumAlgorithmResearch.GibbsParentHamiltonian
