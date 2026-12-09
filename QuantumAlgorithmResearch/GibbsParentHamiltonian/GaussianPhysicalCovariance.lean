module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianTransfer
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.SiteFlipDomination
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm
public import Qatlib.Concepts.GibbsSource.SourceForms.MatrixUnitFactors
public import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra

@[expose] public section

/-!
# Physical covariance and complete-proposal comparison transfer

The energy-basis Bohr evolution preserves the Hilbert--Schmidt inner product.
Its covariance with the actual Gibbs matrix-unit parent factors transports
both CKG source forms to the same Gaussian average of the corresponding DLL
form evaluated on the evolved input. The final theorem transfers a comparison
for the total proposal family, without assuming individual-proposal bounds.

The finite index in the family lemmas labels Bohr components of ONE proposal.
An additional proposal index must be summed outside these forms: no cross terms
between distinct physical proposals are introduced, and no per-proposal form
comparison is assumed. Repeated matrix units and repeated frequencies are allowed.
-/

open MeasureTheory ProbabilityTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

section PhysicalCovariance

variable {D : ℕ}

/-- Real-time conjugation in a fixed energy eigenbasis. -/
noncomputable def bohrEvolution (lam : Fin D → ℝ) (t : ℝ)
    (X : Operator D) : Operator D :=
  fun i j => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (lam i - lam j) t * X i j

@[simp] theorem bohrPhase_zero_frequency (t : ℝ) : Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase 0 t = 1 := by
  simp [Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase]

theorem bohrPhase_mul_neg_time (ν μ t : ℝ) :
    Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν t * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase μ (-t) = Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν - μ) t := by
  unfold Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem bohrPhase_energy_left (a b c t : ℝ) :
    Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (a - c) t * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (b - c) (-t) =
      Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (a - b) t := by
  rw [bohrPhase_mul_neg_time]
  congr 1
  ring

theorem bohrPhase_energy_right (a b c t : ℝ) :
    Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (a - b) t * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (a - c) (-t) =
      Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (c - b) t := by
  rw [bohrPhase_mul_neg_time]
  congr 1
  ring

theorem bohrEvolution_smul (lam : Fin D → ℝ) (t : ℝ)
    (z : ℂ) (X : Operator D) :
    bohrEvolution lam t (z • X) = z • bohrEvolution lam t X := by
  ext i j
  change Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (lam i - lam j) t * (z * X i j) =
    z * (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (lam i - lam j) t * X i j)
  ring

/-- Inner-product preservation, hence the Hilbert--Schmidt isometry. -/
theorem hsInner_bohrEvolution (lam : Fin D → ℝ) (t : ℝ)
    (X Y : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (bohrEvolution lam t X) (bohrEvolution lam t Y) = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X Y := by
  classical
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_eq_sum, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change star (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (lam i - lam j) t * X i j) *
      (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (lam i - lam j) t * Y i j) = star (X i j) * Y i j
  calc
    _ = (star (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (lam i - lam j) t) * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (lam i - lam j) t) *
        (star (X i j) * Y i j) := by
          simp only [star_mul]
          ring
    _ = star (X i j) * Y i j := by
          rw [Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase_star_mul]
          simp only [sub_self, bohrPhase_zero_frequency, one_mul]

theorem hsNormSq_bohrEvolution (lam : Fin D → ℝ) (t : ℝ)
    (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (bohrEvolution lam t X) (bohrEvolution lam t X)).re =
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := by
  exact congrArg Complex.re (hsInner_bohrEvolution lam t X X)

/-- The exact physical factor covariance for an individual matrix unit. -/
theorem parentFactor_bohrPhase_matUnit (lam : Fin D → ℝ) (β t : ℝ)
    (i j : Fin D) (X : Operator D) :
    parentFactor (gibbsDiag lam β)
        (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (lam i - lam j) t • matUnit i j (1 : ℂ)) X =
      bohrEvolution lam t
        (parentFactor (gibbsDiag lam β) (matUnit i j (1 : ℂ))
          (bohrEvolution lam (-t) X)) := by
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul]
  ext m n
  change Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (lam i - lam j) t *
      (parentFactor (gibbsDiag lam β) (matUnit i j (1 : ℂ)) X) m n =
    Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (lam m - lam n) t *
      (parentFactor (gibbsDiag lam β) (matUnit i j (1 : ℂ))
        (bohrEvolution lam (-t) X)) m n
  rw [Qatlib.Concepts.GibbsSource.SourceForms.parentFactor_matUnit_entry, Qatlib.Concepts.GibbsSource.SourceForms.parentFactor_matUnit_entry]
  by_cases hm : m = i
  · subst m
    by_cases hn : n = j
    · subst n
      simp [bohrEvolution]
    · simp only [if_true, if_neg hn, bohrEvolution, sub_zero]
      rw [← bohrPhase_energy_left (lam i) (lam j) (lam n) t]
      ring
  · by_cases hn : n = j
    · subst n
      simp only [if_neg hm, if_true, bohrEvolution, zero_sub]
      rw [← bohrPhase_energy_right (lam m) (lam j) (lam i) t]
      ring
    · simp only [if_neg hm, if_neg hn, sub_self, mul_zero]

/-- Arbitrary complex coefficients are retained, including proposal normalization. -/
theorem parentFactor_bohrPhase_smul_matUnit (lam : Fin D → ℝ) (β t : ℝ)
    (i j : Fin D) (z : ℂ) (X : Operator D) :
    parentFactor (gibbsDiag lam β)
        (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (lam i - lam j) t • (z • matUnit i j (1 : ℂ))) X =
      bohrEvolution lam t
        (parentFactor (gibbsDiag lam β) (z • matUnit i j (1 : ℂ))
          (bohrEvolution lam (-t) X)) := by
  calc
    _ = z • parentFactor (gibbsDiag lam β)
        (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (lam i - lam j) t • matUnit i j (1 : ℂ)) X := by
          simp only [Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul]
          ext m n
          change Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (lam i - lam j) t *
              (z * (parentFactor (gibbsDiag lam β) (matUnit i j (1 : ℂ)) X) m n) =
            z * (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (lam i - lam j) t *
              (parentFactor (gibbsDiag lam β) (matUnit i j (1 : ℂ)) X) m n)
          ring
    _ = z • bohrEvolution lam t
        (parentFactor (gibbsDiag lam β) (matUnit i j (1 : ℂ))
          (bohrEvolution lam (-t) X)) := by
          rw [parentFactor_bohrPhase_matUnit]
    _ = _ := by rw [Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul, bohrEvolution_smul]

end PhysicalCovariance

section FiniteMatrixUnitFamilies

variable {D : ℕ} {ι : Type*} [Fintype ι]

/-- Components of one proposal, without any distinctness or frequency grouping. -/
noncomputable def matrixUnitBohrFamily (row col : ι → Fin D) (coeff : ι → ℂ) :
    ι → Operator D := fun a => coeff a • matUnit (row a) (col a) (1 : ℂ)

def matrixUnitBohrFrequencies (lam : Fin D → ℝ) (row col : ι → Fin D) :
    ι → ℝ := fun a => lam (row a) - lam (col a)

theorem wplainForm_bohrPhased_matrixUnits (lam : Fin D → ℝ) (β t : ℝ)
    (W : ι → ι → ℝ) (row col : ι → Fin D) (coeff : ι → ℂ) (X : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm W (gibbsDiag lam β)
        (bohrPhasedFamily (matrixUnitBohrFrequencies lam row col) t
          (matrixUnitBohrFamily row col coeff)) X =
      Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm W (gibbsDiag lam β) (matrixUnitBohrFamily row col coeff)
        (bohrEvolution lam (-t) X) := by
  simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm, bohrPhasedFamily, matrixUnitBohrFamily,
    matrixUnitBohrFrequencies]
  simp_rw [parentFactor_bohrPhase_smul_matUnit, hsInner_bohrEvolution]

theorem wdampedForm_bohrPhased_matrixUnits (lam : Fin D → ℝ) (β t : ℝ)
    (W : ι → ι → ℝ) (row col : ι → Fin D) (coeff : ι → ℂ) (X : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm W β (gibbsDiag lam β) (matrixUnitBohrFrequencies lam row col)
        (bohrPhasedFamily (matrixUnitBohrFrequencies lam row col) t
          (matrixUnitBohrFamily row col coeff)) X =
      Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm W β (gibbsDiag lam β) (matrixUnitBohrFrequencies lam row col)
        (matrixUnitBohrFamily row col coeff) (bohrEvolution lam (-t) X) := by
  simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm, bohrPhasedFamily, matrixUnitBohrFamily,
    matrixUnitBohrFrequencies]
  simp_rw [parentFactor_bohrPhase_smul_matUnit, hsInner_bohrEvolution]

/-- The Gaussian average acts on the input to the same DLL source family. -/
theorem ckgSourcePlainForm_matrixUnits_eq_evolvedGaussianAverage
    (lam : Fin D → ℝ) (β : ℝ) (row col : ι → Fin D)
    (coeff : ι → ℂ) (X : Operator D) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag lam β) (matrixUnitBohrFrequencies lam row col)
        (matrixUnitBohrFamily row col coeff) X =
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) * ∫ t,
        dllGaussianPlainForm β (gibbsDiag lam β) (matrixUnitBohrFrequencies lam row col)
          (matrixUnitBohrFamily row col coeff) (bohrEvolution lam (-t) X)
        ∂ckgPhaseMeasure β := by
  rw [ckgSourcePlainForm_eq_gaussianAverage]
  apply congrArg (fun z : ℂ => (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) * z)
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    simpa only [dllGaussianPlainForm] using
      wplainForm_bohrPhased_matrixUnits lam β t
        (fun a b => dllGaussianFilter β (matrixUnitBohrFrequencies lam row col a) *
          dllGaussianFilter β (matrixUnitBohrFrequencies lam row col b))
        row col coeff X

theorem ckgSourceDampedForm_matrixUnits_eq_evolvedGaussianAverage
    (lam : Fin D → ℝ) (β : ℝ) (row col : ι → Fin D)
    (coeff : ι → ℂ) (X : Operator D) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (gibbsDiag lam β) (matrixUnitBohrFrequencies lam row col)
        (matrixUnitBohrFamily row col coeff) X =
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) * ∫ t,
        dllGaussianDampedForm β (gibbsDiag lam β) (matrixUnitBohrFrequencies lam row col)
          (matrixUnitBohrFamily row col coeff) (bohrEvolution lam (-t) X)
        ∂ckgPhaseMeasure β := by
  rw [ckgSourceDampedForm_eq_gaussianAverage]
  apply congrArg (fun z : ℂ => (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) * z)
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    simpa only [dllGaussianDampedForm] using
      wdampedForm_bohrPhased_matrixUnits lam β t
        (fun a b => dllGaussianFilter β (matrixUnitBohrFrequencies lam row col a) *
          dllGaussianFilter β (matrixUnitBohrFrequencies lam row col b))
        row col coeff X

end FiniteMatrixUnitFamilies

section GaussianSourceIntegrability

variable {D : ℕ} {ι : Type*} [Fintype ι]

theorem dllGaussianPlainForm_bohrPhased_integrable (β : ℝ) (ρ : Operator D)
    (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    Integrable (fun t => dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X)
      (ckgPhaseMeasure β) := by
  classical
  simp only [dllGaussianPlainForm, Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm, bohrPhasedFamily]
  simp_rw [Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul, hsInner_bohrPhase]
  refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_
  exact ((bohrPhase_integrable β (ν b - ν a)).mul_const _).const_mul _

theorem dllGaussianDampedForm_bohrPhased_integrable (β : ℝ) (ρ : Operator D)
    (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    Integrable (fun t => dllGaussianDampedForm β ρ ν (bohrPhasedFamily ν t A) X)
      (ckgPhaseMeasure β) := by
  classical
  simp only [dllGaussianDampedForm, Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm, bohrPhasedFamily]
  simp_rw [Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul, hsInner_bohrPhase]
  refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_
  exact ((bohrPhase_integrable β (ν b - ν a)).mul_const _).const_mul _

theorem dllGaussianPlainForm_matrixUnits_evolved_integrable
    (lam : Fin D → ℝ) (β : ℝ) (row col : ι → Fin D)
    (coeff : ι → ℂ) (X : Operator D) :
    Integrable (fun t =>
      dllGaussianPlainForm β (gibbsDiag lam β) (matrixUnitBohrFrequencies lam row col)
        (matrixUnitBohrFamily row col coeff) (bohrEvolution lam (-t) X))
      (ckgPhaseMeasure β) := by
  have h := dllGaussianPlainForm_bohrPhased_integrable β (gibbsDiag lam β)
    (matrixUnitBohrFrequencies lam row col) (matrixUnitBohrFamily row col coeff) X
  apply h.congr
  exact Filter.Eventually.of_forall fun t => by
    simpa only [dllGaussianPlainForm] using
      wplainForm_bohrPhased_matrixUnits lam β t
        (fun a b => dllGaussianFilter β (matrixUnitBohrFrequencies lam row col a) *
          dllGaussianFilter β (matrixUnitBohrFrequencies lam row col b))
        row col coeff X

theorem dllGaussianDampedForm_matrixUnits_evolved_integrable
    (lam : Fin D → ℝ) (β : ℝ) (row col : ι → Fin D)
    (coeff : ι → ℂ) (X : Operator D) :
    Integrable (fun t =>
      dllGaussianDampedForm β (gibbsDiag lam β) (matrixUnitBohrFrequencies lam row col)
        (matrixUnitBohrFamily row col coeff) (bohrEvolution lam (-t) X))
      (ckgPhaseMeasure β) := by
  have h := dllGaussianDampedForm_bohrPhased_integrable β (gibbsDiag lam β)
    (matrixUnitBohrFrequencies lam row col) (matrixUnitBohrFamily row col coeff) X
  apply h.congr
  exact Filter.Eventually.of_forall fun t => by
    simpa only [dllGaussianDampedForm] using
      wdampedForm_bohrPhased_matrixUnits lam β t
        (fun a b => dllGaussianFilter β (matrixUnitBohrFrequencies lam row col a) *
          dllGaussianFilter β (matrixUnitBohrFrequencies lam row col b))
        row col coeff X

end GaussianSourceIntegrability

section CompleteProposalSums

/- The outer finite type P labels physical proposals. Each proposal may have its
own finite type J p of components. There are no inner products between two
different p values, and the only comparison assumption is for their total sum. -/

variable {D : ℕ} {P : Type*} [Fintype P]
variable {J : P → Type*} [∀ p, Fintype (J p)]

theorem sum_ckgSourcePlainForm_matrixUnits_eq_evolvedGaussianAverage
    (lam : Fin D → ℝ) (β : ℝ) (row col : (p : P) → J p → Fin D)
    (coeff : (p : P) → J p → ℂ) (X : Operator D) :
    (∑ p, Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag lam β)
      (matrixUnitBohrFrequencies lam (row p) (col p))
      (matrixUnitBohrFamily (row p) (col p) (coeff p)) X) =
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) * ∫ t, ∑ p,
        dllGaussianPlainForm β (gibbsDiag lam β)
          (matrixUnitBohrFrequencies lam (row p) (col p))
          (matrixUnitBohrFamily (row p) (col p) (coeff p))
          (bohrEvolution lam (-t) X) ∂ckgPhaseMeasure β := by
  classical
  simp_rw [ckgSourcePlainForm_matrixUnits_eq_evolvedGaussianAverage]
  rw [integral_finsetSum _ fun p _ =>
    dllGaussianPlainForm_matrixUnits_evolved_integrable lam β (row p) (col p) (coeff p) X]
  rw [Finset.mul_sum]

theorem sum_ckgSourceDampedForm_matrixUnits_eq_evolvedGaussianAverage
    (lam : Fin D → ℝ) (β : ℝ) (row col : (p : P) → J p → Fin D)
    (coeff : (p : P) → J p → ℂ) (X : Operator D) :
    (∑ p, Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (gibbsDiag lam β)
      (matrixUnitBohrFrequencies lam (row p) (col p))
      (matrixUnitBohrFamily (row p) (col p) (coeff p)) X) =
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) * ∫ t, ∑ p,
        dllGaussianDampedForm β (gibbsDiag lam β)
          (matrixUnitBohrFrequencies lam (row p) (col p))
          (matrixUnitBohrFamily (row p) (col p) (coeff p))
          (bohrEvolution lam (-t) X) ∂ckgPhaseMeasure β := by
  classical
  simp_rw [ckgSourceDampedForm_matrixUnits_eq_evolvedGaussianAverage]
  rw [integral_finsetSum _ fun p _ =>
    dllGaussianDampedForm_matrixUnits_evolved_integrable lam β (row p) (col p) (coeff p) X]
  rw [Finset.mul_sum]

theorem sum_ckgSourcePlainForm_matrixUnits_re_eq_evolvedGaussianAverage
    (lam : Fin D → ℝ) (β : ℝ) (row col : (p : P) → J p → Fin D)
    (coeff : (p : P) → J p → ℂ) (X : Operator D) :
    (∑ p, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag lam β)
      (matrixUnitBohrFrequencies lam (row p) (col p))
      (matrixUnitBohrFamily (row p) (col p) (coeff p)) X).re) =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * ∫ t, ∑ p,
        (dllGaussianPlainForm β (gibbsDiag lam β)
          (matrixUnitBohrFrequencies lam (row p) (col p))
          (matrixUnitBohrFamily (row p) (col p) (coeff p))
          (bohrEvolution lam (-t) X)).re ∂ckgPhaseMeasure β := by
  classical
  have hint : Integrable (fun t => ∑ p,
      dllGaussianPlainForm β (gibbsDiag lam β)
        (matrixUnitBohrFrequencies lam (row p) (col p))
        (matrixUnitBohrFamily (row p) (col p) (coeff p))
        (bohrEvolution lam (-t) X)) (ckgPhaseMeasure β) :=
    integrable_finsetSum _ fun p _ =>
      dllGaussianPlainForm_matrixUnits_evolved_integrable lam β (row p) (col p) (coeff p) X
  have h := congrArg Complex.re
    (sum_ckgSourcePlainForm_matrixUnits_eq_evolvedGaussianAverage lam β row col coeff X)
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at h
  have hre := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at hre
  rw [← hre] at h
  simpa only [Complex.re_sum] using h

theorem sum_ckgSourceDampedForm_matrixUnits_re_eq_evolvedGaussianAverage
    (lam : Fin D → ℝ) (β : ℝ) (row col : (p : P) → J p → Fin D)
    (coeff : (p : P) → J p → ℂ) (X : Operator D) :
    (∑ p, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (gibbsDiag lam β)
      (matrixUnitBohrFrequencies lam (row p) (col p))
      (matrixUnitBohrFamily (row p) (col p) (coeff p)) X).re) =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * ∫ t, ∑ p,
        (dllGaussianDampedForm β (gibbsDiag lam β)
          (matrixUnitBohrFrequencies lam (row p) (col p))
          (matrixUnitBohrFamily (row p) (col p) (coeff p))
          (bohrEvolution lam (-t) X)).re ∂ckgPhaseMeasure β := by
  classical
  have hint : Integrable (fun t => ∑ p,
      dllGaussianDampedForm β (gibbsDiag lam β)
        (matrixUnitBohrFrequencies lam (row p) (col p))
        (matrixUnitBohrFamily (row p) (col p) (coeff p))
        (bohrEvolution lam (-t) X)) (ckgPhaseMeasure β) :=
    integrable_finsetSum _ fun p _ =>
      dllGaussianDampedForm_matrixUnits_evolved_integrable lam β (row p) (col p) (coeff p) X
  have h := congrArg Complex.re
    (sum_ckgSourceDampedForm_matrixUnits_eq_evolvedGaussianAverage lam β row col coeff X)
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at h
  have hre := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at hre
  rw [← hre] at h
  simpa only [Complex.re_sum] using h

/-- Transfer one comparison for the COMPLETE proposal sum to the CKG source.
The hypothesis is intentionally not a separate comparison for every proposal. -/
theorem ckgSource_comparison_of_dllGaussian_complete_proposal_comparison
    (lam : Fin D → ℝ) (β c : ℝ) (row col : (p : P) → J p → Fin D)
    (coeff : (p : P) → J p → ℂ)
    (hcmp : ∀ Y : Operator D,
      (∑ p, (dllGaussianDampedForm β (gibbsDiag lam β)
        (matrixUnitBohrFrequencies lam (row p) (col p))
        (matrixUnitBohrFamily (row p) (col p) (coeff p)) Y).re) ≤
      c * ∑ p, (dllGaussianPlainForm β (gibbsDiag lam β)
        (matrixUnitBohrFrequencies lam (row p) (col p))
        (matrixUnitBohrFamily (row p) (col p) (coeff p)) Y).re)
    (X : Operator D) :
    (∑ p, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (gibbsDiag lam β)
      (matrixUnitBohrFrequencies lam (row p) (col p))
      (matrixUnitBohrFamily (row p) (col p) (coeff p)) X).re) ≤
    c * ∑ p, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag lam β)
      (matrixUnitBohrFrequencies lam (row p) (col p))
      (matrixUnitBohrFamily (row p) (col p) (coeff p)) X).re := by
  classical
  let f0 : ℝ → ℝ := fun t => ∑ p,
    (dllGaussianPlainForm β (gibbsDiag lam β)
      (matrixUnitBohrFrequencies lam (row p) (col p))
      (matrixUnitBohrFamily (row p) (col p) (coeff p))
      (bohrEvolution lam (-t) X)).re
  let fg : ℝ → ℝ := fun t => ∑ p,
    (dllGaussianDampedForm β (gibbsDiag lam β)
      (matrixUnitBohrFrequencies lam (row p) (col p))
      (matrixUnitBohrFamily (row p) (col p) (coeff p))
      (bohrEvolution lam (-t) X)).re
  have h0 : Integrable f0 (ckgPhaseMeasure β) := by
    dsimp [f0]
    exact integrable_finsetSum _ fun p _ =>
      (dllGaussianPlainForm_matrixUnits_evolved_integrable
        lam β (row p) (col p) (coeff p) X).re
  have hg : Integrable fg (ckgPhaseMeasure β) := by
    dsimp [fg]
    exact integrable_finsetSum _ fun p _ =>
      (dllGaussianDampedForm_matrixUnits_evolved_integrable
        lam β (row p) (col p) (coeff p) X).re
  have havg : (∫ t, fg t ∂ckgPhaseMeasure β) ≤
      c * ∫ t, f0 t ∂ckgPhaseMeasure β := by
    rw [← integral_const_mul]
    apply integral_mono hg (h0.const_mul c)
    exact fun t => hcmp (bohrEvolution lam (-t) X)
  rw [sum_ckgSourceDampedForm_matrixUnits_re_eq_evolvedGaussianAverage,
    sum_ckgSourcePlainForm_matrixUnits_re_eq_evolvedGaussianAverage]
  change Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (∫ t, fg t ∂ckgPhaseMeasure β) ≤
    c * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * ∫ t, f0 t ∂ckgPhaseMeasure β)
  calc
    _ ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (c * ∫ t, f0 t ∂ckgPhaseMeasure β) :=
      mul_le_mul_of_nonneg_left havg Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le
    _ = _ := by ring

end CompleteProposalSums

end QuantumAlgorithmResearch.GibbsParentHamiltonian
