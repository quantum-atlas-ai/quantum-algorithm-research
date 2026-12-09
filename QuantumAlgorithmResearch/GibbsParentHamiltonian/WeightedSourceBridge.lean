module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianTransfer
public import Qatlib.Concepts.QuantumGibbs.FormAlgebra.ParentBridge
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# The physical source energy in the existing Gibbs weighted inner product

The quarter-root sandwich is a bijection for a positive definite state. The
actual Frozen parent factors become weighted commutators under this same
sandwich, and the complete rank-one Gaussian DLL source has its exact mass
`1/2`. The frequency-domain damped identity keeps every cross-frequency term.
No comparison estimate, locality bound, or time-Fourier identity is assumed.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

/-- The original quarter-Gibbs change of variables, with the Frozen root. -/
noncomputable def thermalSandwich (ρ Y : Operator D) : Operator D :=
  fourthRoot ρ * Y * fourthRoot ρ

noncomputable def thermalUnSandwich (ρ X : Operator D) : Operator D :=
  (fourthRoot ρ)⁻¹ * X * (fourthRoot ρ)⁻¹

theorem thermalUnSandwich_thermalSandwich {ρ : Operator D}
    (hρ : ρ.PosDef) (Y : Operator D) :
    thermalUnSandwich ρ (thermalSandwich ρ Y) = Y := by
  unfold thermalUnSandwich thermalSandwich
  calc
    _ = ((fourthRoot ρ)⁻¹ * fourthRoot ρ) * Y *
        (fourthRoot ρ * (fourthRoot ρ)⁻¹) := by
      simp only [Matrix.mul_assoc]
    _ = Y := by rw [fourthRoot_inv_mul hρ, fourthRoot_mul_inv hρ, one_mul, mul_one]

theorem thermalSandwich_thermalUnSandwich {ρ : Operator D}
    (hρ : ρ.PosDef) (X : Operator D) :
    thermalSandwich ρ (thermalUnSandwich ρ X) = X := by
  unfold thermalUnSandwich thermalSandwich
  calc
    _ = (fourthRoot ρ * (fourthRoot ρ)⁻¹) * X *
        ((fourthRoot ρ)⁻¹ * fourthRoot ρ) := by
      simp only [Matrix.mul_assoc]
    _ = X := by rw [fourthRoot_inv_mul hρ, fourthRoot_mul_inv hρ, one_mul, mul_one]

theorem thermalSandwich_surjective {ρ : Operator D} (hρ : ρ.PosDef) :
    Function.Surjective (thermalSandwich ρ) := by
  intro X
  exact ⟨thermalUnSandwich ρ X, thermalSandwich_thermalUnSandwich hρ X⟩

/-- The actual parent factor becomes the same Gibbs weighted commutator. -/
theorem parentFactor_thermalSandwich {ρ : Operator D} (hρ : ρ.PosDef)
    (B Y : Operator D) :
    parentFactor ρ B (thermalSandwich ρ Y) =
      thermalSandwich ρ (B * Y - Y * B) := by
  rw [parentFactor_conj hρ]
  change thermalSandwich ρ
    (B * thermalUnSandwich ρ (thermalSandwich ρ Y) -
      thermalUnSandwich ρ (thermalSandwich ρ Y) * B) = _
  rw [thermalUnSandwich_thermalSandwich hρ]

/-- The HS product of sandwiches equals the existing KMS inner product. -/
theorem hsInner_thermalSandwich (ρ Y Z : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (thermalSandwich ρ Y) (thermalSandwich ρ Z) = kmsInner ρ Y Z := by
  let R := fourthRoot ρ
  have hR : Rᴴ = R :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (CFC.sqrt ρ))).1
  change Matrix.trace ((R * Y * R)ᴴ * (R * Z * R)) =
    Matrix.trace (Yᴴ * CFC.sqrt ρ * Z * CFC.sqrt ρ)
  calc
    _ = Matrix.trace (R * (Yᴴ * (R * R) * Z * R)) := by
      congr 1
      simp only [Matrix.conjTranspose_mul, hR, Matrix.mul_assoc]
    _ = Matrix.trace ((Yᴴ * (R * R) * Z * R) * R) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (Yᴴ * (R * R) * Z * (R * R)) := by
      congr 1
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [show R * R = CFC.sqrt ρ from fourthRoot_mul_self ρ]

/-- A real filter applied to all Bohr components, before taking a Gram. -/
noncomputable def filteredBohrSum {ι : Type*} [Fintype ι]
    (q : ℝ → ℝ) (ν : ι → ℝ) (A : ι → Operator D) : Operator D :=
  ∑ a, (q (ν a) : ℂ) • A a

/-- Rank-one weights give one filtered factor; all Gram cross terms remain. -/
theorem wplainForm_rankOne_eq_filtered {ι : Type*} [Fintype ι]
    (q : ℝ → ℝ) (ν : ι → ℝ) (ρ : Operator D)
    (A : ι → Operator D) (X : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => q (ν a) * q (ν b)) ρ A X =
      (1 / 2 : ℂ) * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
        (parentFactor ρ (filteredBohrSum q ν A) X)
        (parentFactor ρ (filteredBohrSum q ν A) X) := by
  rw [filteredBohrSum, Qatlib.Concepts.GibbsSource.FormAlgebra.parentFactor_sum, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_sum_self]
  simp only [Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_smul_left, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right,
    Complex.star_def, Complex.conj_ofReal]
  unfold Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  push_cast
  ring

/-- Exact DLL plain energy after the physical change of variables. -/
theorem dllGaussianPlainForm_thermalSandwich {ι : Type*} [Fintype ι]
    {ρ : Operator D} (hρ : ρ.PosDef) (β : ℝ)
    (ν : ι → ℝ) (A : ι → Operator D) (Y : Operator D) :
    dllGaussianPlainForm β ρ ν A (thermalSandwich ρ Y) =
      (1 / 2 : ℂ) * kmsInner ρ
        (filteredBohrSum (dllGaussianFilter β) ν A * Y -
          Y * filteredBohrSum (dllGaussianFilter β) ν A)
        (filteredBohrSum (dllGaussianFilter β) ν A * Y -
          Y * filteredBohrSum (dllGaussianFilter β) ν A) := by
  rw [dllGaussianPlainForm, wplainForm_rankOne_eq_filtered,
    parentFactor_thermalSandwich hρ, hsInner_thermalSandwich]

/-- The damped source has the same KMS commutators and its original phase kernel. -/
theorem dllGaussianDampedForm_thermalSandwich {ι : Type*} [Fintype ι]
    {ρ : Operator D} (hρ : ρ.PosDef) (β : ℝ)
    (ν : ι → ℝ) (A : ι → Operator D) (Y : Operator D) :
    dllGaussianDampedForm β ρ ν A (thermalSandwich ρ Y) =
      ∑ a, ∑ b, ((dllGaussianFilter β (ν a) * dllGaussianFilter β (ν b) *
        Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (ν a - ν b) : ℝ) : ℂ) *
        kmsInner ρ (A a * Y - Y * A a) (A b * Y - Y * A b) := by
  unfold dllGaussianDampedForm Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm
  simp only [parentFactor_thermalSandwich hρ, hsInner_thermalSandwich]

/-- Complete proposal sums use the same state and the same all-input sandwich. -/
theorem dllGaussianPlainForm_complete_thermalSandwich
    {P : Type*} [Fintype P] {J : P → Type*} [∀ p, Fintype (J p)]
    {ρ : Operator D} (hρ : ρ.PosDef) (β : ℝ)
    (ν : ∀ p, J p → ℝ) (A : ∀ p, J p → Operator D) (Y : Operator D) :
    (∑ p, (dllGaussianPlainForm β ρ (ν p) (A p) (thermalSandwich ρ Y)).re) =
      (1 / 2 : ℝ) * ∑ p, (kmsInner ρ
        (filteredBohrSum (dllGaussianFilter β) (ν p) (A p) * Y -
          Y * filteredBohrSum (dllGaussianFilter β) (ν p) (A p))
        (filteredBohrSum (dllGaussianFilter β) (ν p) (A p) * Y -
          Y * filteredBohrSum (dllGaussianFilter β) (ν p) (A p))).re := by
  simp_rw [dllGaussianPlainForm_thermalSandwich hρ]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp [Complex.mul_re]

/-- A comparison proved on weighted coordinates covers every physical matrix. -/
theorem comparison_of_thermalSandwich_comparison
    {ρ : Operator D} (hρ : ρ.PosDef) (E₀ Eg : Operator D → ℝ) (c : ℝ)
    (h : ∀ Y, Eg (thermalSandwich ρ Y) ≤ c * E₀ (thermalSandwich ρ Y)) :
    ∀ X, Eg X ≤ c * E₀ X := by
  intro X
  obtain ⟨Y, rfl⟩ := thermalSandwich_surjective hρ X
  exact h Y

end QuantumAlgorithmResearch.GibbsParentHamiltonian
