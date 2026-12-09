module

public import Qatlib.Concepts.QuantumGibbs.CkgBounds.CKGWeight
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm
public import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra

@[expose] public section

/-!
# Gaussian averaging of the CKG source forms

The fixed physical CKG source coefficient factors into the two Gaussian DLL
filters and a Gaussian characteristic function of variance `β²/8`. The two
main theorems identify the complete finite CKG plain and damped forms with
the same positive Gaussian average of the phased DLL forms. Both source
weights keep their original mass `1/2`; repeated frequencies are permitted.

This module proves the source-form identity. Physical Bohr covariance and
any size-independent DLL comparison are separate obligations; no arbitrary
local-Hamiltonian domination theorem is asserted here.
-/

open MeasureTheory ProbabilityTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- The real even Gaussian DLL filter at the source convention used here. -/
noncomputable def dllGaussianFilter (β ν : ℝ) : ℝ :=
  Real.exp (-(β ^ 2 * ν ^ 2) / 8)

/-- The parent-averaging Gaussian, whose variance is `β²/8`, not `β²/4`. -/
noncomputable def ckgPhaseMeasure (β : ℝ) : Measure ℝ :=
  gaussianReal 0 (NNReal.mk (β ^ 2 / 8) (by positivity))

/-- Averaging preserves constants, including the degenerate case `β = 0`. -/
instance ckgPhaseMeasure_isProbabilityMeasure (β : ℝ) :
    IsProbabilityMeasure (ckgPhaseMeasure β) := by
  unfold ckgPhaseMeasure
  infer_instance

/-- Every Bohr phase is integrable against the Gaussian probability measure. -/
theorem bohrPhase_integrable (β ν : ℝ) :
    Integrable (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν) (ckgPhaseMeasure β) := by
  apply Integrable.of_bound (C := 1)
  · have h : Continuous (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν) := by unfold Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase; fun_prop
    exact h.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t =>
      (Complex.norm_exp_ofReal_mul_I (ν * t)).le

/-- The Gaussian characteristic function, including its exact factor `1/16`. -/
theorem integral_bohrPhase (β ν : ℝ) :
    ∫ t, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν t ∂ckgPhaseMeasure β =
      (Real.exp (-(β ^ 2 * ν ^ 2) / 16) : ℂ) := by
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase, Complex.ofReal_mul]
  rw [← charFun_apply_real, ckgPhaseMeasure, charFun_gaussianReal,
    Complex.ofReal_exp]
  congr 1
  change (ν : ℂ) * 0 * Complex.I - ((β ^ 2 / 8 : ℝ) : ℂ) * (ν : ℂ) ^ 2 / 2 =
    ((-(β ^ 2 * ν ^ 2) / 16 : ℝ) : ℂ)
  push_cast
  ring

/-- Exact factorization of the transported physical CKG source coefficient. -/
theorem ckgSourceWeight_eq_gaussianFilter (β ν μ : ℝ) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β ν μ = Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * dllGaussianFilter β ν * dllGaussianFilter β μ *
      Real.exp (-(β ^ 2 * (μ - ν) ^ 2) / 16) := by
  unfold Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight dllGaussianFilter
  rw [show Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-(β ^ 2 * ν ^ 2) / 8) *
      Real.exp (-(β ^ 2 * μ ^ 2) / 8) *
      Real.exp (-(β ^ 2 * (μ - ν) ^ 2) / 16) =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (Real.exp (-(β ^ 2 * ν ^ 2) / 8) *
      Real.exp (-(β ^ 2 * μ ^ 2) / 8) *
      Real.exp (-(β ^ 2 * (μ - ν) ^ 2) / 16)) by ring,
    ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

section FiniteSourceForms

variable {D : ℕ} {ι : Type*} [Fintype ι]

/-- A common time phase acts on a Gram entry through the frequency difference. -/
theorem hsInner_bohrPhase (ν μ t : ℝ) (B C : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν t • B) (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase μ t • C) =
      Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (μ - ν) t * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner B C := by
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_smul_left, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right]
  rw [← mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase_star_mul]

/-- Complete finite Gram identity; no diagonal or frequency truncation is used. -/
theorem ckgGaussianGram_eq_average (β : ℝ) (ν : ι → ℝ)
    (w : ι → ι → ℝ) (B : ι → Operator D) :
    (∑ a, ∑ b, ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (ν a) (ν b) * w a b : ℝ) : ℂ) *
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (B a) (B b)) =
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) * ∫ t, ∑ a, ∑ b,
      ((dllGaussianFilter β (ν a) * dllGaussianFilter β (ν b) * w a b : ℝ) : ℂ) *
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν a) t • B a) (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν b) t • B b)
      ∂ckgPhaseMeasure β := by
  simp_rw [hsInner_bohrPhase]
  have hi (a b : ι) : Integrable (fun t =>
      ((dllGaussianFilter β (ν a) * dllGaussianFilter β (ν b) * w a b : ℝ) : ℂ) *
      (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν b - ν a) t * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (B a) (B b))) (ckgPhaseMeasure β) :=
    ((bohrPhase_integrable β (ν b - ν a)).mul_const _).const_mul _
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
  simp_rw [integral_finsetSum _ fun b _ => hi _ b,
    integral_const_mul, integral_mul_const, integral_bohrPhase]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [ckgSourceWeight_eq_gaussianFilter]
  push_cast
  ring

/-- The Gaussian DLL source before time averaging, with the same mass `1/2`. -/
noncomputable def dllGaussianPlainForm (β : ℝ) (ρ : Operator D)
    (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) : ℂ :=
  Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => dllGaussianFilter β (ν a) * dllGaussianFilter β (ν b)) ρ A X

/-- The Gaussian DLL source with the original physical sech time kernel. -/
noncomputable def dllGaussianDampedForm (β : ℝ) (ρ : Operator D)
    (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) : ℂ :=
  Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => dllGaussianFilter β (ν a) * dllGaussianFilter β (ν b))
    β ρ ν A X

/-- The finite frequency family after one common real-time phase. -/
noncomputable def bohrPhasedFamily (ν : ι → ℝ) (t : ℝ) (A : ι → Operator D) :
    ι → Operator D := fun a => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν a) t • A a

/-- CKG's plain form is the Gaussian average of the phased Gaussian DLL form. -/
theorem ckgSourcePlainForm_eq_gaussianAverage (β : ℝ) (ρ : Operator D)
    (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ν A X = (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) * ∫ t,
      dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X ∂ckgPhaseMeasure β := by
  have h := ckgGaussianGram_eq_average β ν (fun _ _ => 1 / 2)
    (fun a => parentFactor ρ (A a) X)
  simpa only [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm, dllGaussianPlainForm, Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm,
    bohrPhasedFamily, Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul, div_eq_mul_inv, one_mul] using h

/-- The same Gaussian average also gives the original sech-damped source form. -/
theorem ckgSourceDampedForm_eq_gaussianAverage (β : ℝ) (ρ : Operator D)
    (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β ρ ν A X = (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) * ∫ t,
      dllGaussianDampedForm β ρ ν (bohrPhasedFamily ν t A) X ∂ckgPhaseMeasure β := by
  have h := ckgGaussianGram_eq_average β ν
    (fun a b => Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (ν a - ν b)) (fun a => parentFactor ρ (A a) X)
  simpa only [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm, dllGaussianDampedForm, Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm,
    bohrPhasedFamily, Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul] using h

end FiniteSourceForms

end QuantumAlgorithmResearch.GibbsParentHamiltonian
