import QuantumAlgorithmResearch.GibbsParentHamiltonian.DampedCrossFamilyComparison
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra


/-!
# Strict independent consumers of the damped cross-family comparison

This regression is written as an independent strict semantic consumer of the
three new production modules `SechGaussianConvolution`,
`ShiftedDampedSourceBounds` and `DampedCrossFamilyComparison`, not by their
original proof author. It

* restates the full literal theorem types of the actual Gaussian moment,
  reflection and half-mass convolution endpoints, the alpha positivity and the
  explicit `exp (-pi^2/4)` lower factor;
* restates the paired-shift source bounds for arbitrary finite sources, every
  Bohr frequency assignment (colliding labels included) and every complex
  operator input `X`;
* restates both physical energy bounds and the actual attained full-`3n`
  minimum-positive-gap comparison with the explicit factors
  `ckgC * exp (pi^2/4)` (upper) and `ckgC * exp (-pi^2/4)` (lower);
* proves the two explicit factors are strictly ordered and *not* swapped:
  the reversed pair of inequalities is refutable at any instance with
  positive damped DLL energy;
* verifies the Gaussian bridge variance `beta^2/8` really differs from the
  `beta^2/4` filter variance, by an exact strict inequality between the
  filter `exp (-beta^2 nu^2/8)` and the bridge moment `exp (-beta^2 nu^2/16)`;
* covers useful boundaries honestly: `beta = 0` density zero (with *no*
  alpha/moment claim at `beta = 0`), the empty proposal family (finite source,
  both energies zero, both bounds trivial), the degenerate `H = 0` and the
  actual imaginary local-Pauli-`Y` Hamiltonians, and a repeated-frequency
  colliding source whose frequency group cancels while the individual parent
  factors are nonzero.
-/

open MeasureTheory ProbabilityTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open scoped BigOperators MatrixOrder ComplexOrder

section MomentReflectionConvolution

/-- Literal type of the reflection symmetry of the actual phase measure. -/
example (β : ℝ) :
    (ckgPhaseMeasure β).map (fun s => -s) = ckgPhaseMeasure β :=
  ckgPhaseMeasure_map_neg β

/-- Literal type of reflection invariance of every real integral. -/
example (β : ℝ) (f : ℝ → ℝ) :
    ∫ s, f (-s) ∂ckgPhaseMeasure β = ∫ s, f s ∂ckgPhaseMeasure β :=
  integral_comp_neg_ckgPhaseMeasure β f

/-- Literal type of the exact Gaussian exponential moment at variance `β²/8`:
the `1/16` factor is the `σ²/2` of `σ² = β²/8`. -/
example (β c : ℝ) :
    ∫ s, Real.exp (c*s) ∂ckgPhaseMeasure β = Real.exp (c^2*β^2/16) :=
  integral_exp_mul_ckgPhaseMeasure β c

/-- Literal type of the exact cosh moment producing the sharp upper factor. -/
example {β : ℝ} (hβ : 0 < β) :
    ∫ s, Real.cosh (2*Real.pi*s/β) ∂ckgPhaseMeasure β =
      Real.exp (Real.pi^2/4) :=
  integral_cosh_ckgPhaseMeasure hβ

/-- Literal type of the AM-square lower bound on the Gaussian sech mean. -/
example {β : ℝ} (hβ : 0 < β) :
    Real.exp (-(Real.pi^2/4)) ≤ sechConvAlpha β :=
  sechConvAlpha_ge_exp_neg hβ

/-- Literal type of alpha positivity (only ever claimed for `β > 0`). -/
example {β : ℝ} (hβ : 0 < β) : 0 < sechConvAlpha β :=
  sechConvAlpha_pos hβ

/-- The phase measure is literally the `β²/8` Gaussian, by definition. -/
example (β : ℝ) :
    ckgPhaseMeasure β = gaussianReal 0 (NNReal.mk (β ^ 2 / 8) (by positivity)) := rfl

/-- The filter is literally the `exp (-β²ν²/8)` weight, by definition. -/
example (β ν : ℝ) :
    dllGaussianFilter β ν = Real.exp (-(β ^ 2 * ν ^ 2) / 8) := rfl

/-- Literal type of the half-mass paired convolution identity: averaging the
two opposite shifts against the symmetric Gaussian returns the convolution. -/
example {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    sechGaussianConvolution β t = ∫ s,
      (sechTimeDensity β (t-s)+sechTimeDensity β (t+s))/2 ∂ckgPhaseMeasure β :=
  integral_sechTimeDensity_sub_eq_pair hβ t

/-- Literal type of the upper convolution factor `exp (pi^2/4)`. -/
example {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    sechGaussianConvolution β t ≤ Real.exp (Real.pi^2/4)*sechTimeDensity β t :=
  sechGaussianConvolution_le hβ t

/-- Literal type of the alpha (sharper) lower convolution factor. -/
example {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    sechConvAlpha β * sechTimeDensity β t ≤ sechGaussianConvolution β t :=
  sechConvAlpha_mul_le_sechGaussianConvolution hβ t

/-- Literal type of the fully explicit lower convolution factor. -/
example {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    Real.exp (-(Real.pi^2/4))*sechTimeDensity β t ≤ sechGaussianConvolution β t :=
  exp_neg_mul_sechTimeDensity_le_convolution hβ t

end MomentReflectionConvolution

section PairedShifts

variable {D : ℕ} {ι : Type*} [Fintype ι]

/-- Literal type of the composition law of common real-time phases; all
frequency labels, including colliding ones, are retained. -/
example (ν : ι → ℝ) (s t : ℝ) (A : ι → Operator D) :
    bohrPhasedFamily ν s (bohrPhasedFamily ν t A) = bohrPhasedFamily ν (s + t) A :=
  bohrPhasedFamily_add_time ν s t A

/-- Literal type of sech integrability of the complete phased plain source,
with the original total mass `2 * (1/2) = 1` normalization. -/
example {β : ℝ} (hβ : 0 < β)
    (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    Integrable (fun t : ℝ => (2 * sechTimeDensity β t) *
      (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X).re) :=
  dllPlainTime_sech_integrable hβ ρ ν A X

/-- Literal type of translated integrability, at every real shift. -/
example {β : ℝ} (hβ : 0 < β)
    (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) (s : ℝ) :
    Integrable (fun t : ℝ => (2 * sechTimeDensity β (t - s)) *
      (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X).re) :=
  dllPlainTime_shiftedSech_integrable hβ ρ ν A X s

/-- Literal type of the exact phased-source / shifted-density identity. -/
example {β : ℝ} (hβ : 0 < β)
    (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) (s : ℝ) :
    (dllGaussianDampedForm β ρ ν (bohrPhasedFamily ν s A) X).re =
      ∫ t : ℝ, (2 * sechTimeDensity β (t - s)) *
        (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X).re :=
  dllDamped_phased_eq_shiftedSech hβ ρ ν A X s

/-- Literal type of the opposite-phase pairing with the original mass. -/
example {β : ℝ} (hβ : 0 < β)
    (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) (s : ℝ) :
    ((dllGaussianDampedForm β ρ ν (bohrPhasedFamily ν s A) X).re +
      (dllGaussianDampedForm β ρ ν (bohrPhasedFamily ν (-s) A) X).re) / 2 =
      ∫ t : ℝ, (sechTimeDensity β (t - s) + sechTimeDensity β (t + s)) *
        (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X).re :=
  dllDamped_phased_pair_eq_integral hβ ρ ν A X s

/-- Literal type of paired integrability with no input positivity premise. -/
example {β : ℝ} (hβ : 0 < β)
    (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) (s : ℝ) :
    Integrable (fun t : ℝ => (sechTimeDensity β (t - s) + sechTimeDensity β (t + s)) *
      (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X).re) :=
  dllPlainTime_pairedSech_integrable hβ ρ ν A X s

/-- Literal type of the paired cosh upper bound, all complex `X`, all
frequency assignments, every real shift. -/
example {β : ℝ} (hβ : 0 < β)
    (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) (s : ℝ) :
    ((dllGaussianDampedForm β ρ ν (bohrPhasedFamily ν s A) X).re +
      (dllGaussianDampedForm β ρ ν (bohrPhasedFamily ν (-s) A) X).re) / 2 ≤
      Real.cosh (2 * Real.pi * s / β) * (dllGaussianDampedForm β ρ ν A X).re :=
  dllDamped_phased_pair_le_cosh hβ ρ ν A X s

/-- Literal type of the paired sech lower bound. -/
example {β : ℝ} (hβ : 0 < β)
    (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) (s : ℝ) :
    (1 / Real.cosh (2 * Real.pi * s / β)) * (dllGaussianDampedForm β ρ ν A X).re ≤
      ((dllGaussianDampedForm β ρ ν (bohrPhasedFamily ν s A) X).re +
        (dllGaussianDampedForm β ρ ν (bohrPhasedFamily ν (-s) A) X).re) / 2 :=
  sech_mul_dllDamped_le_phased_pair hβ ρ ν A X s

end PairedShifts

section CrossFamilyLiteral

variable {D : ℕ} {ι : Type*} [Fintype ι]

/-- Literal type of the Gaussian source bridge retaining the physical `ckgC`. -/
example (β : ℝ) (ρ : Operator D)
    (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β ρ ν A X).re = Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * ∫ s,
      (dllGaussianDampedForm β ρ ν (bohrPhasedFamily ν s A) X).re ∂ckgPhaseMeasure β :=
  ckgDamped_re_eq_gaussianAverage β ρ ν A X

/-- Literal type of the upper cross-family bound with the explicit
`ckgC * exp (pi^2/4)` factor. -/
example {β : ℝ} (hβ : 0 < β) (ρ : Operator D)
    (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β ρ ν A X).re ≤
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (Real.pi^2/4)) * (dllGaussianDampedForm β ρ ν A X).re :=
  ckgDamped_re_le_dllDamped_re hβ ρ ν A X

/-- Literal type of the lower cross-family bound with the actual alpha. -/
example {β : ℝ} (hβ : 0 < β) (ρ : Operator D)
    (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * sechConvAlpha β) * (dllGaussianDampedForm β ρ ν A X).re ≤
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β ρ ν A X).re :=
  alpha_mul_dllDamped_re_le_ckgDamped_re hβ ρ ν A X

/-- Literal type of the fully explicit lower factor `ckgC * exp (-pi^2/4)`. -/
example {β : ℝ} (hβ : 0 < β) (ρ : Operator D)
    (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-(Real.pi^2/4))) * (dllGaussianDampedForm β ρ ν A X).re ≤
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β ρ ν A X).re :=
  exp_neg_mul_dllDamped_re_le_ckgDamped_re hβ ρ ν A X

section PhysicalFamilies
variable {P : Type*} [Fintype P]

/-- Literal type of the physical upper energy bound: complete original
proposals, actual Gibbs state, any finite family, any Hermitian `H`. -/
example (H : Operator D) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (A : P → Operator D) (X : Operator D) :
    physicalCkgDampedEnergy H hH β A X ≤
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (Real.pi^2/4)) * physicalDllDampedEnergy H hH β A X :=
  physicalCkgDampedEnergy_le_dllDampedEnergy H hH hβ A X

/-- Literal type of the sharper alpha lower physical energy bound. -/
example (H : Operator D) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (A : P → Operator D) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * sechConvAlpha β) * physicalDllDampedEnergy H hH β A X ≤
      physicalCkgDampedEnergy H hH β A X :=
  alpha_mul_physicalDllDampedEnergy_le_ckgDampedEnergy H hH hβ A X

/-- Literal type of the explicit lower physical energy bound. -/
example (H : Operator D) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (A : P → Operator D) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-(Real.pi^2/4))) * physicalDllDampedEnergy H hH β A X ≤
      physicalCkgDampedEnergy H hH β A X :=
  exp_neg_mul_physicalDllDampedEnergy_le_ckgDampedEnergy H hH hβ A X

end PhysicalFamilies

/-- Literal type of the lower actual-gap comparison for the complete `3n`
normalized local-Pauli source: arbitrary Hermitian `H`, `n > 0`, `β > 0`. -/
example {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * sechConvAlpha β) * physicalLocalPauliDllDampedPositiveGap n H hH β ≤
      physicalLocalPauliCkgDampedPositiveGap n H hH β :=
  physicalLocalPauliDampedCrossFamilyGap_lower hn H hH hβ

/-- Literal type of the upper actual-gap comparison. -/
example {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    physicalLocalPauliCkgDampedPositiveGap n H hH β ≤
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (Real.pi^2/4)) * physicalLocalPauliDllDampedPositiveGap n H hH β :=
  physicalLocalPauliDampedCrossFamilyGap_upper hn H hH hβ

/-- Literal type of the fully explicit two-sided actual-gap comparison. -/
example {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-(Real.pi^2/4))) * physicalLocalPauliDllDampedPositiveGap n H hH β ≤
      physicalLocalPauliCkgDampedPositiveGap n H hH β ∧
    physicalLocalPauliCkgDampedPositiveGap n H hH β ≤
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (Real.pi^2/4)) * physicalLocalPauliDllDampedPositiveGap n H hH β :=
  physicalLocalPauliDampedCrossFamilyGap_bounds hn H hH hβ

end CrossFamilyLiteral

section FactorsNotSwapped

/-- The two explicit exponential factors are strictly ordered. -/
theorem hdcr_expFactors_strict :
    Real.exp (-(Real.pi^2/4)) < Real.exp (Real.pi^2/4) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  apply Real.exp_lt_exp.mpr
  nlinarith [sq_pos_of_pos hpi]

/-- Hence so are the two physical comparison constants. -/
theorem hdcr_constants_strict :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-(Real.pi^2/4)) < Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (Real.pi^2/4) :=
  mul_lt_mul_of_pos_left hdcr_expFactors_strict Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos

/-- The Gaussian sech mean alpha is at most one, since sech ≤ 1 pointwise
against a probability measure. -/
theorem hdcr_sechConvAlpha_le_one (β : ℝ) : sechConvAlpha β ≤ 1 := by
  have h1 : ∫ s, (1:ℝ) ∂ckgPhaseMeasure β = 1 := by simp
  calc sechConvAlpha β
      = ∫ s, 1/Real.cosh (2*Real.pi*s/β) ∂ckgPhaseMeasure β := rfl
    _ ≤ ∫ s, (1:ℝ) ∂ckgPhaseMeasure β :=
        integral_mono (integrable_sech_ckgPhaseMeasure β) (integrable_const 1)
          (fun s => (div_le_one (Real.cosh_pos _)).mpr (Real.one_le_cosh _))
    _ = 1 := h1

/-- The fully explicit constants sandwich alpha's effect: the lower explicit
factor is below `ckgC` itself and the upper factor is strictly above both. -/
theorem hdcr_explicit_constants_order :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-(Real.pi^2/4)) ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgC ∧ Qatlib.Concepts.GibbsSource.CkgBounds.ckgC < Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (Real.pi^2/4) := by
  have h1 : Real.exp (-(Real.pi^2/4)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have h2 : 1 < Real.exp (Real.pi^2/4) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
  refine ⟨(mul_le_mul_of_nonneg_left h1 Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le).trans_eq (mul_one Qatlib.Concepts.GibbsSource.CkgBounds.ckgC), ?_⟩
  exact lt_mul_of_one_lt_right Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos h2

/-- Swapping the two factors is refutable: the reversed pair of cross-family
inequalities is false at any instance with positive damped DLL energy. So the
real endpoints genuinely use `exp (pi^2/4)` above and `exp (-pi^2/4)` below. -/
theorem hdcr_factors_notSwapped {β : ℝ} (ρ : Operator 2)
    (ν : Fin 2 → ℝ) (A : Fin 2 → Operator 2) (X : Operator 2)
    (hdll : 0 < (dllGaussianDampedForm β ρ ν A X).re) :
    ¬ ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β ρ ν A X).re ≤
        (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-(Real.pi^2/4))) * (dllGaussianDampedForm β ρ ν A X).re ∧
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (Real.pi^2/4)) * (dllGaussianDampedForm β ρ ν A X).re ≤
        (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β ρ ν A X).re) := by
  rintro ⟨h1, h2⟩
  have hchain : (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (Real.pi^2/4)) * (dllGaussianDampedForm β ρ ν A X).re ≤
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-(Real.pi^2/4))) * (dllGaussianDampedForm β ρ ν A X).re :=
    le_trans h2 h1
  have hord : Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (Real.pi^2/4) ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-(Real.pi^2/4)) :=
    (mul_le_mul_iff_of_pos_right hdll).mp hchain
  exact lt_irrefl _ (lt_of_le_of_lt hord hdcr_constants_strict)

end FactorsNotSwapped

section BridgeVarianceDiffers

/-- The bridge moment value itself (the integral of one Bohr phase against
the phase Gaussian). -/
noncomputable def hdcrBridgeMoment (β ν : ℝ) : ℂ :=
  ∫ t, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν t ∂ckgPhaseMeasure β

/-- The bridge moment is exactly `exp (-β²ν²/16)`, i.e. the characteristic
function of variance `β²/8` (its `σ²/2` factor is `β²/16`). -/
theorem hdcr_bridgeMoment_re (β ν : ℝ) :
    (hdcrBridgeMoment β ν).re = Real.exp (-(β ^ 2 * ν ^ 2) / 16) := by
  rw [hdcrBridgeMoment, integral_bohrPhase]
  exact Complex.ofReal_re _

/-- The `β²/8`-variance bridge moment is *strictly larger* than the `β²/4`
filter weight whenever `βν ≠ 0`: variance `β²/8` differs from `β²/4`. -/
theorem hdcr_filter_lt_bridge {β ν : ℝ} (h : (0:ℝ) < β ^ 2 * ν ^ 2) :
    dllGaussianFilter β ν < (hdcrBridgeMoment β ν).re := by
  rw [hdcr_bridgeMoment_re]
  show Real.exp (-(β ^ 2 * ν ^ 2) / 8) < Real.exp (-(β ^ 2 * ν ^ 2) / 16)
  apply Real.exp_lt_exp.mpr
  nlinarith

/-- Concrete witness: at `β = 2`, `ν = 1`, the filter is `exp (-1/2)` while
the bridge moment is `exp (-1/4)`, strictly different. -/
theorem hdcr_filter_lt_bridge_concrete :
    dllGaussianFilter 2 1 < (hdcrBridgeMoment 2 1).re :=
  hdcr_filter_lt_bridge (by norm_num)

end BridgeVarianceDiffers

section Boundaries

/-- At `β = 0` the physical sech time density is exactly zero (division by
zero convention); no alpha, moment, or convolution claim is made there. -/
theorem hdcr_sechTimeDensity_beta0_zero (t : ℝ) : sechTimeDensity 0 t = 0 := by
  simp [sechTimeDensity]

/-- The alpha positivity endpoint honestly requires `β > 0`; it is never
restated at `β = 0` by this consumer. -/
example {β : ℝ} (hβ : 0 < β) : 0 < sechConvAlpha β := sechConvAlpha_pos hβ

/-- The empty proposal family over an arbitrary dimension. -/
noncomputable def hdcrNoProposals (D : ℕ) : Empty → Operator D := Empty.elim

/-- With no proposals both physical energies vanish identically: the finite
source is empty, so both bounds hold as `0 ≤ 0`. -/
theorem hdcr_emptyProposal_energies_zero {D : ℕ} (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (X : Operator D) :
    physicalDllDampedEnergy H hH β (hdcrNoProposals D) X = 0 ∧
    physicalCkgDampedEnergy H hH β (hdcrNoProposals D) X = 0 := by
  rw [physicalDllDampedEnergy, physicalCkgDampedEnergy]
  simp

/-- Both physical energy bounds instantiated at the empty family. -/
example {D : ℕ} (H : Operator D) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (X : Operator D) :
    physicalCkgDampedEnergy H hH β (hdcrNoProposals D) X ≤
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (Real.pi^2/4)) * physicalDllDampedEnergy H hH β (hdcrNoProposals D) X ∧
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-(Real.pi^2/4))) * physicalDllDampedEnergy H hH β (hdcrNoProposals D) X ≤
      physicalCkgDampedEnergy H hH β (hdcrNoProposals D) X :=
  ⟨physicalCkgDampedEnergy_le_dllDampedEnergy H hH hβ _ X,
    exp_neg_mul_physicalDllDampedEnergy_le_ckgDampedEnergy H hH hβ _ X⟩

/-- The degenerate Hamiltonian `H = 0` still gets the full two-sided actual
gap comparison of the original complete `3n` source. -/
example {β : ℝ} (hβ : 0 < β) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-(Real.pi^2/4))) * physicalLocalPauliDllDampedPositiveGap 1
        (0 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) Matrix.isHermitian_zero β ≤
      physicalLocalPauliCkgDampedPositiveGap 1
        (0 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) Matrix.isHermitian_zero β ∧
    physicalLocalPauliCkgDampedPositiveGap 1
        (0 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) Matrix.isHermitian_zero β ≤
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (Real.pi^2/4)) * physicalLocalPauliDllDampedPositiveGap 1
        (0 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) Matrix.isHermitian_zero β :=
  physicalLocalPauliDampedCrossFamilyGap_bounds (by norm_num) _ _ hβ

/-- The actual imaginary local-Pauli-`Y` Hamiltonian at site zero of one
qubit: strictly positive attained damped DLL gap, hence a nontrivial instance
of the cross-family comparison. -/
theorem hdcr_localPauliY_dllDamped_gap_pos {β : ℝ} (hβ : 0 < β) :
    0 < physicalLocalPauliDllDampedPositiveGap 1 (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY 1 0)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY_isHermitian 1 0) β :=
  physicalLocalPauliDllDampedPositiveGap_pos (by norm_num) _ _ hβ

/-- The full two-sided actual-gap comparison at the actual local-Pauli `Y`. -/
example {β : ℝ} (hβ : 0 < β) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-(Real.pi^2/4))) * physicalLocalPauliDllDampedPositiveGap 1
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY 1 0) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY_isHermitian 1 0) β ≤
      physicalLocalPauliCkgDampedPositiveGap 1
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY 1 0) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY_isHermitian 1 0) β ∧
    physicalLocalPauliCkgDampedPositiveGap 1
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY 1 0) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY_isHermitian 1 0) β ≤
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (Real.pi^2/4)) * physicalLocalPauliDllDampedPositiveGap 1
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY 1 0) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY_isHermitian 1 0) β :=
  physicalLocalPauliDampedCrossFamilyGap_bounds (by norm_num) _ _ hβ

end Boundaries

section RepeatedFrequencyCancellation

/-- A two-label source at one common repeated Bohr frequency whose components
are negatives of each other. -/
noncomputable def hdcrColliding : Fin 2 → Operator 2 :=
  fun a => if a = 0 then matUnit 0 1 (1 : ℂ) else -(matUnit 0 1 (1 : ℂ))

/-- The complete frequency group cancels, so the CKG plain source form of the
repeated-frequency colliding source vanishes for every `X`; the cross terms
of the repeated frequency are retained and cancel as a group. -/
theorem hdcr_colliding_ckgPlain_zero {β : ℝ} (hβ : 0 < β) (X : Operator 2) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (1 : Operator 2) (fun _ : Fin 2 => (0 : ℝ)) hdcrColliding X).re = 0 := by
  apply (ckgSourcePlainForm_eq_zero_iff_frequencyGroups hβ (1 : Operator 2)
    (fun _ : Fin 2 => (0 : ℝ)) hdcrColliding X).mpr
  intro v
  have hgrp : ckgFrequencyGroup (fun _ : Fin 2 => (0 : ℝ)) hdcrColliding v = 0 := by
    unfold ckgFrequencyGroup
    rw [Fin.sum_univ_two]
    split_ifs <;> simp [hdcrColliding]
  rw [hgrp, Qatlib.Concepts.GibbsSource.FormAlgebra.parentFactor_zero]

/-- Via the unrestricted kernel, the damped DLL form of the same colliding
repeated-frequency source also vanishes for every `X`. -/
theorem hdcr_colliding_dllDamped_zero {β : ℝ} (hβ : 0 < β) (X : Operator 2) :
    (dllGaussianDampedForm β (1 : Operator 2) (fun _ : Fin 2 => (0 : ℝ)) hdcrColliding X).re = 0 :=
  dllGaussianDampedForm_re_eq_zero_of_ckgSourcePlainForm hβ (1 : Operator 2)
    (fun _ : Fin 2 => (0 : ℝ)) hdcrColliding X (hdcr_colliding_ckgPlain_zero hβ X)

/-- The individual parent factors of the colliding labels are *not* zero at a
concrete `X`: the vanishing is genuine within-group cancellation of the
repeated frequency, not componentwise vanishing. -/
theorem hdcr_parentFactor_matUnit_ne_zero :
    parentFactor (1 : Operator 2) (matUnit 0 1 (1 : ℂ)) (matUnit 1 0 (1 : ℂ)) ≠ 0 := by
  intro h
  have e : (parentFactor (1 : Operator 2) (matUnit 0 1 (1 : ℂ))
      (matUnit 1 0 (1 : ℂ))) 0 0 = 0 := by rw [h]; rfl
  rw [parentFactor_apply] at e
  unfold sharp flat fourthRoot at e
  rw [CFC.sqrt_one, CFC.sqrt_one] at e
  simp only [Matrix.mul_one, Matrix.one_mul, inv_one] at e
  simp only [Matrix.mul_apply, matUnit_apply, Matrix.sub_apply] at e
  simp at e

theorem hdcr_colliding_components_nonzero :
    parentFactor (1 : Operator 2) (hdcrColliding 0) (matUnit 1 0 (1 : ℂ)) ≠ 0 ∧
      parentFactor (1 : Operator 2) (hdcrColliding 1) (matUnit 1 0 (1 : ℂ)) ≠ 0 := by
  have h0 : hdcrColliding 0 = matUnit 0 1 (1 : ℂ) := by simp [hdcrColliding]
  have h1 : hdcrColliding 1 = -(matUnit 0 1 (1 : ℂ)) := by simp [hdcrColliding]
  refine ⟨h0 ▸ hdcr_parentFactor_matUnit_ne_zero, ?_⟩
  rw [h1, Qatlib.Concepts.GibbsSource.FormAlgebra.parentFactor_neg]
  intro h
  exact hdcr_parentFactor_matUnit_ne_zero (neg_eq_zero.mp h)

/-- Combined witness: at the colliding repeated-frequency source both family
energies vanish while a component parent factor is nonzero, and the
cross-family comparison holds with both sides reading zero. -/
example {β : ℝ} (hβ : 0 < β) (X : Operator 2) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (1 : Operator 2) (fun _ : Fin 2 => (0 : ℝ)) hdcrColliding X).re ≤
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (Real.pi^2/4)) *
        (dllGaussianDampedForm β (1 : Operator 2) (fun _ : Fin 2 => (0 : ℝ)) hdcrColliding X).re ∧
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (1 : Operator 2) (fun _ : Fin 2 => (0 : ℝ)) hdcrColliding X).re = 0 ∧
    parentFactor (1 : Operator 2) (hdcrColliding 0) (matUnit 1 0 (1 : ℂ)) ≠ 0 :=
  ⟨ckgDamped_re_le_dllDamped_re hβ _ _ _ X,
    by
      have hc := hdcr_colliding_ckgPlain_zero hβ X
      -- the CKG damped source also vanishes at this fully canceling source
      have hu := ckgDamped_re_le_dllDamped_re hβ (1 : Operator 2)
        (fun _ : Fin 2 => (0 : ℝ)) hdcrColliding X
      have hl := exp_neg_mul_dllDamped_re_le_ckgDamped_re hβ (1 : Operator 2)
        (fun _ : Fin 2 => (0 : ℝ)) hdcrColliding X
      rw [hdcr_colliding_dllDamped_zero hβ X] at hu hl
      simp at hl hu
      linarith [hl, hu],
    hdcr_colliding_components_nonzero.1⟩

end RepeatedFrequencyCancellation

#print axioms ckgPhaseMeasure_map_neg
#print axioms integral_comp_neg_ckgPhaseMeasure
#print axioms integral_exp_mul_ckgPhaseMeasure
#print axioms integral_cosh_ckgPhaseMeasure
#print axioms sechConvAlpha_ge_exp_neg
#print axioms sechConvAlpha_pos
#print axioms integral_sechTimeDensity_sub_eq_pair
#print axioms sechGaussianConvolution_le
#print axioms sechConvAlpha_mul_le_sechGaussianConvolution
#print axioms exp_neg_mul_sechTimeDensity_le_convolution
#print axioms bohrPhasedFamily_add_time
#print axioms dllPlainTime_sech_integrable
#print axioms dllPlainTime_shiftedSech_integrable
#print axioms dllDamped_phased_eq_shiftedSech
#print axioms dllDamped_phased_pair_eq_integral
#print axioms dllPlainTime_pairedSech_integrable
#print axioms dllDamped_phased_pair_le_cosh
#print axioms sech_mul_dllDamped_le_phased_pair
#print axioms ckgDamped_re_eq_gaussianAverage
#print axioms ckgDamped_re_le_dllDamped_re
#print axioms alpha_mul_dllDamped_re_le_ckgDamped_re
#print axioms exp_neg_mul_dllDamped_re_le_ckgDamped_re
#print axioms physicalCkgDampedEnergy_le_dllDampedEnergy
#print axioms alpha_mul_physicalDllDampedEnergy_le_ckgDampedEnergy
#print axioms exp_neg_mul_physicalDllDampedEnergy_le_ckgDampedEnergy
#print axioms physicalLocalPauliDampedCrossFamilyGap_lower
#print axioms physicalLocalPauliDampedCrossFamilyGap_upper
#print axioms physicalLocalPauliDampedCrossFamilyGap_bounds
#print axioms hdcr_expFactors_strict
#print axioms hdcr_constants_strict
#print axioms hdcr_sechConvAlpha_le_one
#print axioms hdcr_explicit_constants_order
#print axioms hdcr_factors_notSwapped
#print axioms hdcr_bridgeMoment_re
#print axioms hdcr_filter_lt_bridge
#print axioms hdcr_filter_lt_bridge_concrete
#print axioms hdcr_sechTimeDensity_beta0_zero
#print axioms hdcr_emptyProposal_energies_zero
#print axioms hdcr_localPauliY_dllDamped_gap_pos
#print axioms hdcr_colliding_ckgPlain_zero
#print axioms hdcr_colliding_dllDamped_zero
#print axioms hdcr_parentFactor_matUnit_ne_zero
#print axioms hdcr_colliding_components_nonzero
