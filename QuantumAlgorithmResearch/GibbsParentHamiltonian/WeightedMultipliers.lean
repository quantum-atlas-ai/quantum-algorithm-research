module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.WeightedSourceBridge
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm

@[expose] public section

/-!
# Gibbs weighted multiplication by actual quarter-state conjugates

The constants below are the induced Euclidean operator norms of the actual
`sharp` and `flat` matrices. Frobenius norms are used only to express the
Hilbert--Schmidt norm of a vector in matrix space. No dimension factor, entry
maximum norm, spectral-spacing assumption, or replacement Gibbs state occurs.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

/-- The Hilbert--Schmidt norm associated with the existing source inner product. -/
noncomputable def sourceHSNorm (X : Operator D) : ℝ :=
  Real.sqrt (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re

theorem sourceHSNorm_nonneg (X : Operator D) : 0 ≤ sourceHSNorm X :=
  Real.sqrt_nonneg _

section Frobenius

open scoped Matrix.Norms.Frobenius

theorem sourceHSNorm_eq_frobenius (X : Operator D) : sourceHSNorm X = ‖X‖ := by
  simp only [sourceHSNorm, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re_sum, Matrix.frobenius_norm_def,
    Complex.normSq_eq_norm_sq, Real.rpow_two, Real.sqrt_eq_rpow]

theorem sourceHSNorm_add_le (X Y : Operator D) :
    sourceHSNorm (X + Y) ≤ sourceHSNorm X + sourceHSNorm Y := by
  simpa only [sourceHSNorm_eq_frobenius] using norm_add_le X Y

theorem sourceHSNorm_sub_le (X Y : Operator D) :
    sourceHSNorm (X - Y) ≤ sourceHSNorm X + sourceHSNorm Y := by
  simpa only [sourceHSNorm_eq_frobenius] using norm_sub_le X Y

theorem sourceHSNorm_sum_le {ι : Type*} (s : Finset ι) (X : ι → Operator D) :
    sourceHSNorm (∑ i ∈ s, X i) ≤ ∑ i ∈ s, sourceHSNorm (X i) := by
  simpa only [sourceHSNorm_eq_frobenius] using norm_sum_le s X

theorem sourceHSNorm_conjTranspose (X : Operator D) :
    sourceHSNorm Xᴴ = sourceHSNorm X := by
  simp only [sourceHSNorm_eq_frobenius, Matrix.frobenius_norm_conjTranspose]

end Frobenius

theorem kmsNorm_eq_sourceHSNorm (ρ X : Operator D) :
    kmsNorm ρ X = sourceHSNorm (thermalSandwich ρ X) := by
  rw [sourceHSNorm, hsInner_thermalSandwich]
  rfl

theorem kmsNorm_add_le_source (ρ X Y : Operator D) :
    kmsNorm ρ (X + Y) ≤ kmsNorm ρ X + kmsNorm ρ Y := by
  simp only [kmsNorm_eq_sourceHSNorm, thermalSandwich, Matrix.mul_add, Matrix.add_mul]
  exact sourceHSNorm_add_le _ _

theorem kmsNorm_sub_le_source (ρ X Y : Operator D) :
    kmsNorm ρ (X - Y) ≤ kmsNorm ρ X + kmsNorm ρ Y := by
  simp only [kmsNorm_eq_sourceHSNorm, thermalSandwich, Matrix.mul_sub, Matrix.sub_mul]
  exact sourceHSNorm_sub_le _ _

theorem kmsNorm_sum_le_source {ι : Type*} (ρ : Operator D)
    (s : Finset ι) (X : ι → Operator D) :
    kmsNorm ρ (∑ i ∈ s, X i) ≤ ∑ i ∈ s, kmsNorm ρ (X i) := by
  simp only [kmsNorm_eq_sourceHSNorm, thermalSandwich, Matrix.mul_sum, Finset.sum_mul]
  exact sourceHSNorm_sum_le s _

section OperatorNorm

open scoped Matrix.Norms.L2Operator

/-- The right Hilbert--Schmidt multiplier bound uses the induced L2 operator norm. -/
theorem hsInner_mul_right_re_le (X A : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X * A) (X * A)).re ≤ ‖A‖ ^ 2 * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := by
  have hpos : (0 : Operator D) ≤ Xᴴ * X :=
    (Matrix.posSemidef_conjTranspose_mul_self X).nonneg
  have ht := (Complex.le_def.mp
    (kms_trace_bound hpos (X := A) (Or.inr rfl))).1
  have heq : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X * A) (X * A) =
      Matrix.trace ((Xᴴ * X) * (A * Aᴴ)) := by
    unfold Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
    rw [Matrix.conjTranspose_mul]
    calc
      _ = Matrix.trace (Aᴴ * (Xᴴ * X) * A) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm Aᴴ]
        simp only [Matrix.mul_assoc]
  rw [heq]
  simpa only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, ← Complex.ofReal_pow, Qatlib.Concepts.GibbsSource.FormAlgebra.ofReal_mul_re] using ht

/-- No factor depending on the matrix dimension appears. -/
theorem sourceHSNorm_mul_right_le (X A : Operator D) :
    sourceHSNorm (X * A) ≤ ‖A‖ * sourceHSNorm X := by
  have h := Real.sqrt_le_sqrt (hsInner_mul_right_re_le X A)
  simpa only [sourceHSNorm, Real.sqrt_mul (sq_nonneg ‖A‖), Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg A)] using h

theorem sourceHSNorm_mul_left_le (A X : Operator D) :
    sourceHSNorm (A * X) ≤ ‖A‖ * sourceHSNorm X := by
  have h := sourceHSNorm_mul_right_le Xᴴ Aᴴ
  rw [← Matrix.conjTranspose_mul, sourceHSNorm_conjTranspose,
    sourceHSNorm_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h
  exact h

/-- Exact transport of left multiplication through the existing Gibbs sandwich. -/
theorem thermalSandwich_mul_left {ρ : Operator D} (hρ : ρ.PosDef)
    (A Y : Operator D) :
    thermalSandwich ρ (A * Y) = sharp ρ A * thermalSandwich ρ Y := by
  unfold thermalSandwich sharp
  symm
  calc
    _ = fourthRoot ρ * A * ((fourthRoot ρ)⁻¹ * fourthRoot ρ) * Y *
        fourthRoot ρ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [fourthRoot_inv_mul hρ, Matrix.mul_one]
      simp only [Matrix.mul_assoc]

/-- Exact transport of right multiplication through the same sandwich. -/
theorem thermalSandwich_mul_right {ρ : Operator D} (hρ : ρ.PosDef)
    (A Y : Operator D) :
    thermalSandwich ρ (Y * A) = thermalSandwich ρ Y * flat ρ A := by
  unfold thermalSandwich flat
  symm
  calc
    _ = fourthRoot ρ * Y * (fourthRoot ρ * (fourthRoot ρ)⁻¹) * A *
        fourthRoot ρ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [fourthRoot_mul_inv hρ, Matrix.mul_one]
      simp only [Matrix.mul_assoc]

/-- Weighted left multiplication, with its actual modular operator-norm constant. -/
theorem kmsNorm_mul_left_le_sharp {ρ : Operator D} (hρ : ρ.PosDef)
    (A Y : Operator D) :
    kmsNorm ρ (A * Y) ≤ ‖sharp ρ A‖ * kmsNorm ρ Y := by
  rw [kmsNorm_eq_sourceHSNorm, kmsNorm_eq_sourceHSNorm, thermalSandwich_mul_left hρ]
  exact sourceHSNorm_mul_left_le _ _

/-- Weighted right multiplication, with the opposite modular conjugate. -/
theorem kmsNorm_mul_right_le_flat {ρ : Operator D} (hρ : ρ.PosDef)
    (A Y : Operator D) :
    kmsNorm ρ (Y * A) ≤ ‖flat ρ A‖ * kmsNorm ρ Y := by
  rw [kmsNorm_eq_sourceHSNorm, kmsNorm_eq_sourceHSNorm, thermalSandwich_mul_right hρ]
  exact sourceHSNorm_mul_right_le _ _

/-- Two different modular constants control a general, possibly non-Hermitian, factor. -/
theorem kmsNorm_commutator_le_sharp_flat {ρ : Operator D} (hρ : ρ.PosDef)
    (A Y : Operator D) :
    kmsNorm ρ (A * Y - Y * A) ≤ (‖sharp ρ A‖ + ‖flat ρ A‖) * kmsNorm ρ Y := by
  calc
    _ ≤ kmsNorm ρ (A * Y) + kmsNorm ρ (Y * A) := kmsNorm_sub_le_source _ _ _
    _ ≤ ‖sharp ρ A‖ * kmsNorm ρ Y + ‖flat ρ A‖ * kmsNorm ρ Y :=
      add_le_add (kmsNorm_mul_left_le_sharp hρ A Y) (kmsNorm_mul_right_le_flat hρ A Y)
    _ = _ := by ring

theorem norm_flat_eq_norm_sharp_of_isHermitian (ρ A : Operator D)
    (hA : A.IsHermitian) : ‖flat ρ A‖ = ‖sharp ρ A‖ := by
  have hc := Qatlib.Concepts.GibbsSource.CkgBounds.sharp_conj (ρ := ρ) A (Qatlib.Concepts.GibbsSource.CkgBounds.fourthRoot_isHermitian ρ)
  rw [hA.eq] at hc
  rw [← hc, Matrix.l2_opNorm_conjTranspose]

/-- Hermitian factors have a single modular multiplier constant and factor exactly two. -/
theorem kmsNorm_commutator_le_sharp_of_isHermitian {ρ : Operator D}
    (hρ : ρ.PosDef) (A Y : Operator D) (hA : A.IsHermitian) :
    kmsNorm ρ (A * Y - Y * A) ≤ 2 * ‖sharp ρ A‖ * kmsNorm ρ Y := by
  have h := kmsNorm_commutator_le_sharp_flat hρ A Y
  rw [norm_flat_eq_norm_sharp_of_isHermitian ρ A hA] at h
  nlinarith

/-- The exact noncommutative Leibniz rule retains both weighted multiplier costs. -/
theorem kmsNorm_product_commutator_le {ρ : Operator D} (hρ : ρ.PosDef)
    (A B Y : Operator D) :
    kmsNorm ρ (A * B * Y - Y * (A * B)) ≤
      ‖sharp ρ A‖ * kmsNorm ρ (B * Y - Y * B) +
        ‖flat ρ B‖ * kmsNorm ρ (A * Y - Y * A) := by
  have heq : A * B * Y - Y * (A * B) =
      A * (B * Y - Y * B) + (A * Y - Y * A) * B := by
    noncomm_ring
  rw [heq]
  exact (kmsNorm_add_le_source _ _ _).trans
    (add_le_add (kmsNorm_mul_left_le_sharp hρ A _) (kmsNorm_mul_right_le_flat hρ B _))

/-- A matrix word carries a prefix and a suffix cost, even inside one block. -/
theorem kmsNorm_sandwiched_commutator_le {ρ : Operator D} (hρ : ρ.PosDef)
    (L A R Y : Operator D) :
    kmsNorm ρ (L * (A * Y - Y * A) * R) ≤
      (‖sharp ρ L‖ * ‖flat ρ R‖) * kmsNorm ρ (A * Y - Y * A) := by
  calc
    _ ≤ ‖flat ρ R‖ * kmsNorm ρ (L * (A * Y - Y * A)) :=
      kmsNorm_mul_right_le_flat hρ R _
    _ ≤ ‖flat ρ R‖ * (‖sharp ρ L‖ * kmsNorm ρ (A * Y - Y * A)) :=
      mul_le_mul_of_nonneg_left (kmsNorm_mul_left_le_sharp hρ L _) (norm_nonneg _)
    _ = _ := by ring

end OperatorNorm

end QuantumAlgorithmResearch.GibbsParentHamiltonian
