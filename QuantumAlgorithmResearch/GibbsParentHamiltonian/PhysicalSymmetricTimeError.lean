module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalFilterEstimates
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalFlowDerivative
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.WeightedMultipliers
public import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# Second-order symmetric physical real-time proposal error

For an arbitrary Hermitian `H`, every temperature `beta`, every time `t` and every
(complex) operator `A`, the symmetric real-time difference

`physicalRealTimeEvolution H hH t A + physicalRealTimeEvolution H hH (-t) A - (2 : complex) • A`

is bounded in the same Gibbs norm `kmsNorm (hermGibbs H hH beta)` by

`t ^ 2 * kmsNorm (hermGibbs H hH beta) (H * (H * A - A * H) - (H * A - A * H) * H)`.

The constant is derived, not assumed: in the actual energy basis the symmetric
difference is the exact scalar multiplier `2 * cos (nu * t) - 2 = -4 * sin (nu * t / 2) ^ 2`,
whose modulus satisfies `|2 * cos x - 2| <= x ^ 2` (proved below from the half-angle
identity and `Real.sin_sq_le_sq`). The right-hand side is the double commutator
with the same Hamiltonian, again through actual spectral entries. No KMS
contraction against commutators with an unrelated `Y` is used anywhere.

Additional conclusions in the same interface:

* exact evenness `S (-t) = S t` and cancellation of the first time derivative at
  `t = 0` (`HasDerivAt ... 0 0`);
* the degenerate endpoints `t = 0` (the difference vanishes exactly) and any
  `beta` (nothing is special about `beta = 0`);
* a finite-family norm-of-sum estimate by summation;
* the centered Gaussian integral representation of the filter error
  `Q - A = (1/2) integral (U_t A + U_-t A - 2 A)` under `dllProposalMeasure beta`,
  whose variance is `beta ^ 2 / 4` (not the CKG `beta ^ 2 / 8`). Bochner
  integrability of both branches is proved here from the Bohr decomposition; no
  moment fact about the measure is assumed.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open MeasureTheory
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

theorem hermEnergyCoordinates_add (H : Operator D) (hH : H.IsHermitian)
    (A B : Operator D) :
    Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (A + B) =
      Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A + Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH B := by
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates, Matrix.mul_add, Matrix.add_mul]

/-! ### Exact scalar phase identities -/

/-- Reversing the time is reversing the frequency. -/
theorem bohrPhase_neg_time (ν t : ℝ) : Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν (-t) = Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (-ν) t := by
  apply congrArg Complex.exp
  push_cast
  ring

/-- The exact real cosine identity behind the symmetric difference. -/
theorem bohrPhase_symmetric_add_neg (ν t : ℝ) :
    Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν t + Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν (-t) = ((2 * Real.cos (ν * t) : ℝ) : ℂ) := by
  rw [bohrPhase_neg_time]
  have h1 := Complex.exp_mul_I (ν * t : ℝ)
  have h2 := Complex.exp_mul_I (-(ν * t) : ℝ)
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase, Complex.ofReal_mul, neg_mul, Complex.ofReal_neg,
    Complex.ofReal_cos, Complex.cos_neg, Complex.sin_neg] at h1 h2 ⊢
  rw [h1, h2]
  push_cast
  ring

/-- Exact half-angle form `2 * cos x - 2 = -4 * sin (x / 2) ^ 2`. -/
theorem two_mul_cos_sub_two_eq (x : ℝ) :
    2 * Real.cos x - 2 = -(4 * Real.sin (x / 2) ^ 2) := by
  have h := Real.cos_two_mul_eq_one_sub (x / 2)
  rw [show (2 : ℝ) * (x / 2) = x by ring] at h
  linarith

/-- Derived scalar bound, not an assumption: `|2 * cos x - 2| <= x ^ 2`. -/
theorem abs_two_mul_cos_sub_two_le (x : ℝ) :
    |2 * Real.cos x - 2| ≤ x ^ 2 := by
  have hs := Real.sin_sq_le_sq (x := x / 2)
  have h4 : (4 : ℝ) * (x / 2) ^ 2 = x ^ 2 := by ring
  rw [two_mul_cos_sub_two_eq, abs_neg, abs_of_nonneg (by positivity)]
  nlinarith [hs, h4]

/-! ### Exact spectral entries of the symmetric difference and the double commutator -/

/-- The symmetric real-time difference is an exact scalar spectral multiplier. -/
theorem hermEnergyCoordinates_symmetricTimeError_entry
    (H : Operator D) (hH : H.IsHermitian) (t : ℝ) (A : Operator D) (i j : Fin D) :
    Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH
        (physicalRealTimeEvolution H hH t A + physicalRealTimeEvolution H hH (-t) A -
          (2 : ℂ) • A) i j =
      ((2 * Real.cos ((hH.eigenvalues i - hH.eigenvalues j) * t) - 2 : ℝ) : ℂ) *
        Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j := by
  rw [hermEnergyCoordinates_sub, hermEnergyCoordinates_add,
    hermEnergyCoordinates_physicalRealTimeEvolution,
    hermEnergyCoordinates_physicalRealTimeEvolution,
    hermEnergyCoordinates_smul]
  simp only [bohrEvolution, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [← add_mul, bohrPhase_symmetric_add_neg]
  push_cast
  ring

/-- The double commutator is the squared-frequency spectral multiplier. -/
theorem hermEnergyCoordinates_doubleCommutator_entry
    (H : Operator D) (hH : H.IsHermitian) (A : Operator D) (i j : Fin D) :
    Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (H * (H * A - A * H) - (H * A - A * H) * H) i j =
      (((hH.eigenvalues i - hH.eigenvalues j) ^ 2 : ℝ) : ℂ) *
        Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j := by
  rw [hermEnergyCoordinates_commutator_entry, hermEnergyCoordinates_commutator_entry]
  push_cast
  ring

/-! ### The second-order symmetric bound in the same Gibbs norm -/

/-- Formal second-order symmetric real-time error: for arbitrary Hermitian `H`,
all `beta`, `t` and complex `A`, in the same Gibbs norm, with a derived scalar
constant. -/
theorem physicalSymmetricTimeError_kmsNorm_le_double_commutator
    (H : Operator D) (hH : H.IsHermitian) (β t : ℝ) (A : Operator D) :
    kmsNorm (hermGibbs H hH β)
        (physicalRealTimeEvolution H hH t A + physicalRealTimeEvolution H hH (-t) A -
          (2 : ℂ) • A) ≤
      t ^ 2 * kmsNorm (hermGibbs H hH β)
        (H * (H * A - A * H) - (H * A - A * H) * H) := by
  apply physical_kmsNorm_le_of_energy_entry_norm_le H hH β _ _ (t ^ 2) (sq_nonneg t)
  intro i j
  rw [hermEnergyCoordinates_symmetricTimeError_entry,
    hermEnergyCoordinates_doubleCommutator_entry,
    norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs]
  have hc := abs_two_mul_cos_sub_two_le
    ((hH.eigenvalues i - hH.eigenvalues j) * t)
  have hν : |(hH.eigenvalues i - hH.eigenvalues j) ^ 2| =
      (hH.eigenvalues i - hH.eigenvalues j) ^ 2 := abs_of_nonneg (sq_nonneg _)
  rw [hν]
  calc |2 * Real.cos ((hH.eigenvalues i - hH.eigenvalues j) * t) - 2| *
          ‖Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j‖ ≤
        ((hH.eigenvalues i - hH.eigenvalues j) * t) ^ 2 *
          ‖Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j‖ :=
      mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ = t ^ 2 * ((hH.eigenvalues i - hH.eigenvalues j) ^ 2 *
          ‖Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j‖) := by ring

/-! ### Evenness, degenerate endpoints and first-derivative cancellation -/

theorem bohrEvolution_zero (lam : Fin D → ℝ) (X : Operator D) :
    bohrEvolution lam 0 X = X := by
  ext i j
  simp [bohrEvolution, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase, Complex.exp_zero]

theorem physicalRealTimeEvolution_zero (H : Operator D) (hH : H.IsHermitian)
    (A : Operator D) :
    physicalRealTimeEvolution H hH 0 A = A := by
  rw [physicalRealTimeEvolution, bohrEvolution_zero, Qatlib.Concepts.GibbsSource.SourceForms.hermPhysical_energy_inverse]

/-- The symmetric difference is exactly even in the time. -/
theorem physicalSymmetricTimeError_even (H : Operator D) (hH : H.IsHermitian)
    (t : ℝ) (A : Operator D) :
    physicalRealTimeEvolution H hH (-t) A + physicalRealTimeEvolution H hH t A -
        (2 : ℂ) • A =
      physicalRealTimeEvolution H hH t A + physicalRealTimeEvolution H hH (-t) A -
        (2 : ℂ) • A := by
  rw [add_comm]

/-- Function-level symmetry of the integrand used in the integral representation. -/
theorem symmetricTimeError_integrand_even (H : Operator D) (hH : H.IsHermitian)
    (A : Operator D) :
    (fun s : ℝ => physicalRealTimeEvolution H hH s A +
      physicalRealTimeEvolution H hH (-s) A - (2 : ℂ) • A) =
      (fun s : ℝ => physicalRealTimeEvolution H hH (-s) A +
      physicalRealTimeEvolution H hH s A - (2 : ℂ) • A) := by
  funext s
  rw [physicalSymmetricTimeError_even]

/-- At zero time the symmetric difference vanishes exactly, for every `beta`. -/
theorem physicalSymmetricTimeError_zero (H : Operator D) (hH : H.IsHermitian)
    (A : Operator D) :
    physicalRealTimeEvolution H hH 0 A + physicalRealTimeEvolution H hH 0 A -
        (2 : ℂ) • A = 0 := by
  rw [physicalRealTimeEvolution_zero, two_smul ℂ A, sub_self]

section Derivative

open scoped Matrix.Norms.Frobenius

/-- The first time derivative of the symmetric difference cancels exactly at
`t = 0`: the two one-sided commutator derivatives are opposites. -/
theorem hasDerivAt_physicalSymmetricTimeError_zero (H : Operator D)
    (hH : H.IsHermitian) (A : Operator D) :
    HasDerivAt (fun s : ℝ =>
      physicalRealTimeEvolution H hH s A + physicalRealTimeEvolution H hH (-s) A -
        (2 : ℂ) • A) 0 0 := by
  have h1 := hasDerivAt_physicalRealTimeEvolution H hH 0 A
  rw [physicalRealTimeEvolution_zero] at h1
  have h2 : HasDerivAt (fun s : ℝ => physicalRealTimeEvolution H hH (-s) A)
      (-(Complex.I • (H * A - A * H))) 0 := by
    have hb := HasDerivAt.scomp
      (hg := hasDerivAt_physicalRealTimeEvolution H hH (-0) A)
      (hh := hasDerivAt_neg (0 : ℝ))
    rw [neg_zero, physicalRealTimeEvolution_zero] at hb
    simpa only [Function.comp_def, neg_smul, one_smul] using! hb
  have h3 : HasDerivAt (fun s : ℝ => physicalRealTimeEvolution H hH s A +
      physicalRealTimeEvolution H hH (-s) A) 0 0 := by
    simpa only [add_neg_cancel] using! h1.fun_add h2
  simpa only [sub_zero] using!
    h3.fun_sub (hasDerivAt_const _ ((2 : ℂ) • A))

end Derivative

/-! ### Finite-family squared estimate -/

/-- Summed second-order symmetric estimate for a finite family, same Gibbs state. -/
theorem physicalSymmetricTimeError_sum_kmsNorm_le_double_commutator
    {ι : Type*} [Fintype ι] (H : Operator D) (hH : H.IsHermitian) (β t : ℝ)
    (A : ι → Operator D) :
    kmsNorm (hermGibbs H hH β)
        (∑ a : ι, (physicalRealTimeEvolution H hH t (A a) +
          physicalRealTimeEvolution H hH (-t) (A a) - (2 : ℂ) • A a)) ≤
      t ^ 2 * ∑ a : ι, kmsNorm (hermGibbs H hH β)
        (H * (H * A a - A a * H) - (H * A a - A a * H) * H) := by
  calc kmsNorm (hermGibbs H hH β)
        (∑ a : ι, (physicalRealTimeEvolution H hH t (A a) +
          physicalRealTimeEvolution H hH (-t) (A a) - (2 : ℂ) • A a)) ≤
      ∑ a : ι, kmsNorm (hermGibbs H hH β)
        (physicalRealTimeEvolution H hH t (A a) +
          physicalRealTimeEvolution H hH (-t) (A a) - (2 : ℂ) • A a) :=
        kmsNorm_sum_le_source (hermGibbs H hH β) Finset.univ _
    _ ≤ ∑ a : ι, t ^ 2 * kmsNorm (hermGibbs H hH β)
        (H * (H * A a - A a * H) - (H * A a - A a * H) * H) :=
        Finset.sum_le_sum fun a _ =>
          physicalSymmetricTimeError_kmsNorm_le_double_commutator H hH β t (A a)
    _ = t ^ 2 * ∑ a : ι, kmsNorm (hermGibbs H hH β)
        (H * (H * A a - A a * H) - (H * A a - A a * H) * H) :=
        (Finset.mul_sum _ _ _).symm

/-! ### Centered Gaussian integral representation of the filter error -/

section Integral

open scoped Matrix.Norms.Elementwise

@[reducible] private noncomputable def symmetricTimeErrorENorm :
    ContinuousENorm (Operator D) :=
  inferInstanceAs (ContinuousENorm (Fin D → Fin D → ℂ))

attribute [local instance] symmetricTimeErrorENorm

/-- The proposal filter only depends on the frequency through its square. -/
theorem dllGaussianFilter_even (β ν : ℝ) :
    dllGaussianFilter β (-ν) = dllGaussianFilter β ν := by
  unfold dllGaussianFilter
  congr 1
  ring

/-- Bochner integrability of the reversed-time orbit, from the Bohr sum. -/
theorem physicalRealTimeEvolution_neg_dllProposal_integrable
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    Integrable (ε := Fin D → Fin D → ℂ) (fun s => physicalRealTimeEvolution H hH (-s) A)
      (dllProposalMeasure β) := by
  classical
  let f : (Fin D × Fin D) → ℝ → (Fin D → Fin D → ℂ) := fun a s =>
    Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hermPhysicalBohrFrequencies H hH a) (-s) •
      hermPhysicalBohrFamily H hH A a
  have hi (a : Fin D × Fin D) : Integrable (f a) (dllProposalMeasure β) := by
    change Integrable (fun s : ℝ => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hermPhysicalBohrFrequencies H hH a) (-s) •
      hermPhysicalBohrFamily H hH A a) (dllProposalMeasure β)
    simp only [bohrPhase_neg_time]
    exact (dllProposal_bohrPhase_integrable β
        (-hermPhysicalBohrFrequencies H hH a)).smul_const
      (hermPhysicalBohrFamily H hH A a : Fin D → Fin D → ℂ)
  have hs (s : Finset (Fin D × Fin D)) :
      Integrable (fun t : ℝ => s.sum (fun a => f a t)) (dllProposalMeasure β) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty, Pi.zero_def] using!
        (integrable_zero _ _ _ : Integrable (fun _ : ℝ => (0 : Fin D → Fin D → ℂ))
          (dllProposalMeasure β))
    | @insert a s ha ih =>
      simpa only [Finset.sum_insert ha, Pi.add_def] using! (hi a).add ih
  exact (hs Finset.univ).congr (Filter.Eventually.of_forall fun s => by
    exact (physicalRealTimeEvolution_eq_bohrSum H hH (-s) A).symm)

/-- The reversed-time orbit averages to the same filtered proposal. -/
theorem physicalRealTimeEvolution_neg_dllProposal_integral
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    ∫ s, physicalRealTimeEvolution H hH (-s) A ∂dllProposalMeasure β =
      physicalFilteredProposal H hH β A := by
  simp_rw [physicalRealTimeEvolution_eq_bohrSum]
  simp only [bohrPhase_neg_time]
  rw [integral_finsetSum _ fun a _ =>
    (dllProposal_bohrPhase_integrable β
      (-hermPhysicalBohrFrequencies H hH a)).smul_const
      (hermPhysicalBohrFamily H hH A a)]
  simp_rw [integral_smul_const, integral_dllProposal_bohrPhase]
  simp only [dllGaussianFilter_even]
  rfl

/-- Exact integral of the centered symmetric difference under the proposal
measure of variance `beta ^ 2 / 4`. -/
theorem symmetricTimeError_dllProposal_integral
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    ∫ s, (physicalRealTimeEvolution H hH s A +
        physicalRealTimeEvolution H hH (-s) A - (2 : ℂ) • A) ∂dllProposalMeasure β =
      physicalFilteredProposal H hH β A + physicalFilteredProposal H hH β A -
        (2 : ℂ) • A := by
  classical
  -- scalar integrabilities and values, all in the scalar world
  have hp0 : Integrable (fun s : ℝ => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase 0 s) (dllProposalMeasure β) :=
    (dllProposal_bohrPhase_integrable β 0).congr
      (Filter.Eventually.of_forall fun _s => rfl)
  have hone : Integrable (fun _s : ℝ => (1 : ℂ)) (dllProposalMeasure β) :=
    hp0.congr (Filter.Eventually.of_forall fun s => by
      show Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase 0 s = 1
      rw [bohrPhase_zero_frequency])
  have h2c : Integrable (fun _s : ℝ => (2 : ℂ)) (dllProposalMeasure β) :=
    (hone.add hone).congr (Filter.Eventually.of_forall fun _s => by
      show (1 : ℂ) + 1 = 2
      norm_num)
  have hval2 : ∫ s, (2 : ℂ) ∂dllProposalMeasure β = 2 := by
    have hsplit : (fun _s : ℝ => (2 : ℂ)) =
        (fun s : ℝ => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase 0 s + Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase 0 s) := by
      funext s
      show (2 : ℂ) = Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase 0 s + Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase 0 s
      rw [bohrPhase_zero_frequency]
      norm_num
    rw [hsplit, integral_add hp0 hp0, integral_dllProposal_bohrPhase β 0]
    norm_num [dllGaussianFilter]
  -- reversed-frequency integrability and value of the reversed phase
  have hnegs : ∀ a : Fin D × Fin D, Integrable
      (fun s : ℝ => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hermPhysicalBohrFrequencies H hH a) (-s))
      (dllProposalMeasure β) := fun a =>
    (dllProposal_bohrPhase_integrable β
      (-hermPhysicalBohrFrequencies H hH a)).congr
      (Filter.Eventually.of_forall fun s => by
        show Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (-hermPhysicalBohrFrequencies H hH a) s =
          Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hermPhysicalBohrFrequencies H hH a) (-s)
        rw [bohrPhase_neg_time])
  have hvalq : ∀ a : Fin D × Fin D,
      ∫ s, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hermPhysicalBohrFrequencies H hH a) (-s)
        ∂dllProposalMeasure β =
      (dllGaussianFilter β (hermPhysicalBohrFrequencies H hH a) : ℂ) := by
    intro a
    have hfun : (fun s : ℝ =>
        Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hermPhysicalBohrFrequencies H hH a) (-s)) =
        (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (-hermPhysicalBohrFrequencies H hH a)) := by
      funext s
      exact bohrPhase_neg_time (hermPhysicalBohrFrequencies H hH a) s
    rw [hfun, integral_dllProposal_bohrPhase, dllGaussianFilter_even]
  -- per-entry scalar value
  have hscalval : ∀ a : Fin D × Fin D,
      ∫ s, (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hermPhysicalBohrFrequencies H hH a) s +
          Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hermPhysicalBohrFrequencies H hH a) (-s) - (2 : ℂ))
        ∂dllProposalMeasure β =
        (2 : ℂ) * (dllGaussianFilter β
          (hermPhysicalBohrFrequencies H hH a) : ℂ) - 2 := by
    intro a
    have hpp : Integrable
        (fun s : ℝ => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hermPhysicalBohrFrequencies H hH a) s)
        (dllProposalMeasure β) :=
      (dllProposal_bohrPhase_integrable β
        (hermPhysicalBohrFrequencies H hH a)).congr
        (Filter.Eventually.of_forall fun _s => rfl)
    have hppq : Integrable
        (fun s : ℝ => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hermPhysicalBohrFrequencies H hH a) s +
          Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hermPhysicalBohrFrequencies H hH a) (-s))
        (dllProposalMeasure β) := hpp.add (hnegs a)
    rw [integral_sub hppq h2c, integral_add hpp (hnegs a),
      integral_dllProposal_bohrPhase β _, hvalq a, hval2]
    ring
  -- constant term as a Bohr-family sum
  have hA : (2 : ℂ) • A =
      ∑ a : Fin D × Fin D, (2 : ℂ) • hermPhysicalBohrFamily H hH A a := by
    rw [← Finset.smul_sum, sum_hermPhysicalBohrFamily H hH A]
  -- integrand decomposition into the complete Bohr family
  have hI : ∀ s : ℝ,
      (physicalRealTimeEvolution H hH s A +
        physicalRealTimeEvolution H hH (-s) A - (2 : ℂ) • A) =
      ∑ a : Fin D × Fin D, ((Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hermPhysicalBohrFrequencies H hH a) s +
        Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hermPhysicalBohrFrequencies H hH a) (-s) - (2 : ℂ)) •
        hermPhysicalBohrFamily H hH A a) := by
    intro s
    rw [physicalRealTimeEvolution_eq_bohrSum H hH s A,
      physicalRealTimeEvolution_eq_bohrSum H hH (-s) A, hA,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← add_smul, ← sub_smul]
  -- per-entry integrability
  have hinta : ∀ a : Fin D × Fin D, Integrable
      (fun s : ℝ => (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hermPhysicalBohrFrequencies H hH a) s +
        Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hermPhysicalBohrFrequencies H hH a) (-s) - (2 : ℂ)) •
        hermPhysicalBohrFamily H hH A a) (dllProposalMeasure β) := by
    intro a
    have hpp : Integrable
        (fun s : ℝ => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hermPhysicalBohrFrequencies H hH a) s)
        (dllProposalMeasure β) :=
      (dllProposal_bohrPhase_integrable β
        (hermPhysicalBohrFrequencies H hH a)).congr
        (Filter.Eventually.of_forall fun _s => rfl)
    exact ((hpp.add (hnegs a)).sub h2c).smul_const
      (hermPhysicalBohrFamily H hH A a)
  rw [show (fun s : ℝ => physicalRealTimeEvolution H hH s A +
      physicalRealTimeEvolution H hH (-s) A - (2 : ℂ) • A) =
    (fun s : ℝ => ∑ a : Fin D × Fin D,
      ((Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hermPhysicalBohrFrequencies H hH a) s +
        Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hermPhysicalBohrFrequencies H hH a) (-s) - (2 : ℂ)) •
        hermPhysicalBohrFamily H hH A a)) from funext hI]
  rw [integral_finsetSum _ fun a _ => hinta a]
  simp_rw [integral_smul_const]
  simp only [hscalval]
  have hQ : physicalFilteredProposal H hH β A =
      ∑ a : Fin D × Fin D, (dllGaussianFilter β
        (hermPhysicalBohrFrequencies H hH a) : ℂ) •
        hermPhysicalBohrFamily H hH A a := rfl
  rw [hQ, hA, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [sub_smul, mul_smul, two_smul ℂ ((dllGaussianFilter β
    (hermPhysicalBohrFrequencies H hH a) : ℂ) •
    hermPhysicalBohrFamily H hH A a)]

/-- Centered Gaussian integral representation of the filter error: the proposal
measure has variance `beta ^ 2 / 4`, not the CKG `beta ^ 2 / 8`. -/
theorem physicalFilteredProposal_sub_eq_half_symmetricTimeError_integral
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    physicalFilteredProposal H hH β A - A =
      (2 : ℂ)⁻¹ • ∫ s, (physicalRealTimeEvolution H hH s A +
          physicalRealTimeEvolution H hH (-s) A - (2 : ℂ) • A)
        ∂dllProposalMeasure β := by
  have hsmul : ∀ X Y : Operator D,
      (2 : ℂ)⁻¹ • (X + X - (2 : ℂ) • Y) = X - Y := by
    intro X Y
    rw [smul_sub, ← two_smul ℂ X, inv_smul_smul₀ two_ne_zero,
      inv_smul_smul₀ two_ne_zero]
  rw [symmetricTimeError_dllProposal_integral H hH β A, hsmul]

end Integral

end QuantumAlgorithmResearch.GibbsParentHamiltonian
