import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalSymmetricTimeError
import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


/-! Strict independent consumers for `PhysicalSymmetricTimeError.lean`.

Audit scope of this regression:

* the spectral half-angle scalar bound `|2 * cos x - 2| ≤ x ^ 2` and the exact
  identity `2 * cos x - 2 = -(4 * sin (x / 2) ^ 2)`;
* the second-order symmetric same-Gibbs error bound
  `physicalSymmetricTimeError_kmsNorm_le_double_commutator` for an arbitrary
  Hermitian `H`, every real `β`, every time `t` (including negative and zero)
  and every *complex, possibly non-Hermitian* observable `A`;
* evenness, the exact zero at `t = 0`, and first-derivative cancellation at
  `t = 0`;
* the degenerate repeated-energy Hamiltonian `H = 0`;
* the finite-family summation. PRESENTATION NOTE (reported, not mislabeled):
  the source docstring advertises a finite-family "squared estimate", but the
  actual theorem `physicalSymmetricTimeError_sum_kmsNorm_le_double_commutator`
  bounds the norm of the *sum* by `t ^ 2 * ∑` of *norms* (triangle inequality),
  not a sum of squares. No sum-of-squares version is claimed or derivable from
  it here; the parent may add a proper squared theorem or fix the docstring.
* the exact centered Gaussian integral representation
  `Q - A = (1/2) ∫ (U_t A + U_-t A - 2 A) ∂dllProposalMeasure β`, where the
  proposal measure is by construction `gaussianReal 0 (β ^ 2 / 4)` (variance
  parameter `β ^ 2 / 4`, not the CKG `β ^ 2 / 8`), with Bochner integrability
  proved from the Bohr decomposition and no moment premise about the measure.

No KMS contraction against commutators with an unrelated `Y`, and no
assumption that any filtering commutes with a commutator, is used anywhere. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open MeasureTheory
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsSymmetricTimeErrorRegression

variable {D : ℕ}

/-! ## 1. Exact scalar identities -/

/-- Check 1a: the exact half-angle identity, verbatim and at `x = 0`. -/
example (x : ℝ) : 2 * Real.cos x - 2 = -(4 * Real.sin (x / 2) ^ 2) :=
  two_mul_cos_sub_two_eq x

example : 2 * Real.cos 0 - 2 = 0 := by norm_num [two_mul_cos_sub_two_eq]

/-- Check 1b: the derived scalar bound `|2 * cos x - 2| ≤ x ^ 2`, at a
concrete point and verbatim. -/
example : |2 * Real.cos (3 : ℝ) - 2| ≤ (3 : ℝ) ^ 2 :=
  abs_two_mul_cos_sub_two_le 3

example (x : ℝ) : |2 * Real.cos x - 2| ≤ x ^ 2 :=
  abs_two_mul_cos_sub_two_le x

/-- Check 1c: the exact symmetric phase identity, including the degenerate
zero frequency. -/
example (ν t : ℝ) :
    Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν t + Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν (-t) = ((2 * Real.cos (ν * t) : ℝ) : ℂ) :=
  bohrPhase_symmetric_add_neg ν t

example (t : ℝ) : Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase 0 t + Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase 0 (-t) = ((2 : ℝ) : ℂ) := by
  rw [bohrPhase_symmetric_add_neg]
  norm_num

/-! ## 2. The main second-order bound, verbatim and at degenerate points -/

/-- Check 2a: the literal main theorem: arbitrary Hermitian `H`, any real
`β`, any `t`, arbitrary complex `A`. -/
example (H : Operator D) (hH : H.IsHermitian) (β t : ℝ) (A : Operator D) :
    kmsNorm (hermGibbs H hH β)
        (physicalRealTimeEvolution H hH t A + physicalRealTimeEvolution H hH (-t) A -
          (2 : ℂ) • A) ≤
      t ^ 2 * kmsNorm (hermGibbs H hH β)
        (H * (H * A - A * H) - (H * A - A * H) * H) :=
  physicalSymmetricTimeError_kmsNorm_le_double_commutator H hH β t A

/-- Check 2b: the `β = 0` endpoint (nothing special about it). -/
example (H : Operator D) (hH : H.IsHermitian) (t : ℝ) (A : Operator D) :
    kmsNorm (hermGibbs H hH 0)
        (physicalRealTimeEvolution H hH t A + physicalRealTimeEvolution H hH (-t) A -
          (2 : ℂ) • A) ≤
      t ^ 2 * kmsNorm (hermGibbs H hH 0)
        (H * (H * A - A * H) - (H * A - A * H) * H) :=
  physicalSymmetricTimeError_kmsNorm_le_double_commutator H hH 0 t A

/-- Check 2c: negative time (already covered by the arbitrary `t`, restated
at `t = -5` for concreteness). -/
example (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    kmsNorm (hermGibbs H hH β)
        (physicalRealTimeEvolution H hH (-5) A + physicalRealTimeEvolution H hH 5 A -
          (2 : ℂ) • A) ≤
      25 * kmsNorm (hermGibbs H hH β)
        (H * (H * A - A * H) - (H * A - A * H) * H) := by
  have h := physicalSymmetricTimeError_kmsNorm_le_double_commutator H hH β (-5) A
  norm_num at h
  exact h

/-- Check 2d: exact zero at `t = 0`, for every `β`, and exact evenness. -/
example (H : Operator D) (hH : H.IsHermitian) (A : Operator D) :
    physicalRealTimeEvolution H hH 0 A + physicalRealTimeEvolution H hH 0 A -
        (2 : ℂ) • A = 0 :=
  physicalSymmetricTimeError_zero H hH A

example (H : Operator D) (hH : H.IsHermitian) (t : ℝ) (A : Operator D) :
    physicalRealTimeEvolution H hH (-t) A + physicalRealTimeEvolution H hH t A -
        (2 : ℂ) • A =
      physicalRealTimeEvolution H hH t A + physicalRealTimeEvolution H hH (-t) A -
        (2 : ℂ) • A :=
  physicalSymmetricTimeError_even H hH t A

/-- Check 2e: the first time derivative cancels exactly at `t = 0`. -/
example (H : Operator D) (hH : H.IsHermitian) (A : Operator D) :
    HasDerivAt (fun s : ℝ =>
      physicalRealTimeEvolution H hH s A + physicalRealTimeEvolution H hH (-s) A -
        (2 : ℂ) • A) 0 0 :=
  hasDerivAt_physicalSymmetricTimeError_zero H hH A

/-! ## 3. Degenerate repeated-energy Hamiltonian `H = 0` -/

private theorem zero_herm : (0 : Operator 2).IsHermitian := by simp

private theorem zero_eigenvalues :
    zero_herm.eigenvalues = 0 := by
  exact (Matrix.IsHermitian.eigenvalues_eq_zero_iff zero_herm).mpr rfl

/-- With all energies repeated (all zero), the evolution is the identity. -/
private theorem zero_evolution (t : ℝ) (A : Operator 2) :
    physicalRealTimeEvolution (0 : Operator 2) zero_herm t A = A := by
  rw [physicalRealTimeEvolution, zero_eigenvalues]
  have hbohr : bohrEvolution (0 : Fin 2 → ℝ) t
      (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates (0 : Operator 2) zero_herm A) =
    Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates (0 : Operator 2) zero_herm A := by
    ext i j
    simp [bohrEvolution, bohrPhase_zero_frequency]
  rw [hbohr, Qatlib.Concepts.GibbsSource.SourceForms.hermPhysical_energy_inverse]

/-- Check 3a: at `H = 0` the symmetric difference vanishes exactly and the
bound degenerates to `0 ≤ 0`. -/
example (t : ℝ) (A : Operator 2) :
    physicalRealTimeEvolution (0 : Operator 2) zero_herm t A +
        physicalRealTimeEvolution (0 : Operator 2) zero_herm (-t) A -
        (2 : ℂ) • A = 0 := by
  rw [zero_evolution, zero_evolution, two_smul, sub_self]

example (β t : ℝ) (A : Operator 2) :
    kmsNorm (hermGibbs (0 : Operator 2) zero_herm β)
        (physicalRealTimeEvolution (0 : Operator 2) zero_herm t A +
          physicalRealTimeEvolution (0 : Operator 2) zero_herm (-t) A -
          (2 : ℂ) • A) ≤
      t ^ 2 * kmsNorm (hermGibbs (0 : Operator 2) zero_herm β)
        ((0 : Operator 2) * ((0 : Operator 2) * A - A * (0 : Operator 2)) -
          ((0 : Operator 2) * A - A * (0 : Operator 2)) * (0 : Operator 2)) :=
  physicalSymmetricTimeError_kmsNorm_le_double_commutator (0 : Operator 2) zero_herm
    β t A

/-! ## 4. Complex, non-Hermitian observable -/

/-- `A = i • 1` is genuinely not Hermitian. -/
private theorem iSmulOne_notHermitian :
    ¬ ((Complex.I • (1 : Operator 2)).IsHermitian) := by
  intro h
  have hconj : ((Complex.I : ℂ) • (1 : Operator 2))ᴴ
      = (Complex.I : ℂ) • (1 : Operator 2) := h.eq
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one] at hconj
  have h00 := congrFun (congrFun hconj 0) 0
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ite_true] at h00
  norm_num at h00
  have h2 : (Complex.I : ℂ) + Complex.I = 0 := by
    nth_rewrite 2 [← h00]
    rw [add_neg_cancel]
  have hzero : (Complex.I : ℂ) = 0 := by
    have hsm : (2 : ℂ) • Complex.I = 0 := by rw [two_smul]; exact h2
    exact (smul_eq_zero.mp hsm).resolve_left two_ne_zero
  exact absurd hzero Complex.I_ne_zero

/-- Check 4a: the main bound applies verbatim to the non-Hermitian complex
observable `A = i • 1` at `β = 0` and an arbitrary time. -/
example (t : ℝ) :
    kmsNorm (hermGibbs (0 : Operator 2) zero_herm 0)
        (physicalRealTimeEvolution (0 : Operator 2) zero_herm t
            ((Complex.I : ℂ) • (1 : Operator 2)) +
          physicalRealTimeEvolution (0 : Operator 2) zero_herm (-t)
            ((Complex.I : ℂ) • (1 : Operator 2)) -
          (2 : ℂ) • (Complex.I : ℂ) • (1 : Operator 2)) ≤
      t ^ 2 * kmsNorm (hermGibbs (0 : Operator 2) zero_herm 0)
        ((0 : Operator 2) * ((0 : Operator 2) * ((Complex.I : ℂ) • (1 : Operator 2)) -
            (Complex.I : ℂ) • (1 : Operator 2) * (0 : Operator 2)) -
          ((0 : Operator 2) * ((Complex.I : ℂ) • (1 : Operator 2)) -
            (Complex.I : ℂ) • (1 : Operator 2) * (0 : Operator 2)) *
            (0 : Operator 2)) :=
  physicalSymmetricTimeError_kmsNorm_le_double_commutator (0 : Operator 2) zero_herm
    0 t ((Complex.I : ℂ) • (1 : Operator 2))

/-! ## 5. Finite-family summation (norm of sum, honestly labelled) -/

/-- Check 5a: the delivered finite-family theorem is a bound on the norm of
the *sum* by `t ^ 2 * ∑` of *norms* (triangle inequality), not a sum of
squares; restated verbatim. -/
example {ι : Type*} [Fintype ι] (H : Operator D) (hH : H.IsHermitian) (β t : ℝ)
    (A : ι → Operator D) :
    kmsNorm (hermGibbs H hH β)
        (∑ a : ι, (physicalRealTimeEvolution H hH t (A a) +
          physicalRealTimeEvolution H hH (-t) (A a) - (2 : ℂ) • A a)) ≤
      t ^ 2 * ∑ a : ι, kmsNorm (hermGibbs H hH β)
        (H * (H * A a - A a * H) - (H * A a - A a * H) * H) :=
  physicalSymmetricTimeError_sum_kmsNorm_le_double_commutator H hH β t A

/-! ## 6. Centered Gaussian integral representation of the filter error -/

section Integral

open ProbabilityTheory
open scoped Matrix.Norms.Elementwise

@[reducible] private noncomputable def symTestENorm :
    ContinuousENorm (Operator D) :=
  inferInstanceAs (ContinuousENorm (Fin D → Fin D → ℂ))

attribute [local instance] symTestENorm

/-- Check 6a: the proposal measure is by construction the centered Gaussian
with variance parameter `β ^ 2 / 4` (the CKG average would use `β ^ 2 / 8`). -/
example (β : ℝ) :
    dllProposalMeasure β = gaussianReal 0 (NNReal.mk (β ^ 2 / 4) (by positivity)) := rfl

/-- Check 6b: the reversed-time orbit is integrable and averages to the same
filtered proposal. -/
example (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    Integrable (fun s => physicalRealTimeEvolution H hH (-s) A)
      (dllProposalMeasure β) :=
  physicalRealTimeEvolution_neg_dllProposal_integrable H hH β A

example (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    ∫ s, physicalRealTimeEvolution H hH (-s) A ∂dllProposalMeasure β =
      physicalFilteredProposal H hH β A :=
  physicalRealTimeEvolution_neg_dllProposal_integral H hH β A

/-- Check 6c: the exact centered integral of the symmetric difference. -/
example (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    ∫ s, (physicalRealTimeEvolution H hH s A +
        physicalRealTimeEvolution H hH (-s) A - (2 : ℂ) • A) ∂dllProposalMeasure β =
      physicalFilteredProposal H hH β A + physicalFilteredProposal H hH β A -
        (2 : ℂ) • A :=
  symmetricTimeError_dllProposal_integral H hH β A

/-- Check 6d: the centered representation `Q - A = (1/2) ∫ ...`, verbatim;
no moment premise about the measure is used. -/
example (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    physicalFilteredProposal H hH β A - A =
      (2 : ℂ)⁻¹ • ∫ s, (physicalRealTimeEvolution H hH s A +
          physicalRealTimeEvolution H hH (-s) A - (2 : ℂ) • A)
        ∂dllProposalMeasure β :=
  physicalFilteredProposal_sub_eq_half_symmetricTimeError_integral H hH β A

end Integral

/-! ## 7. Axiom audit -/

#print axioms physicalSymmetricTimeError_kmsNorm_le_double_commutator
#print axioms physicalSymmetricTimeError_sum_kmsNorm_le_double_commutator
#print axioms symmetricTimeError_dllProposal_integral
#print axioms physicalFilteredProposal_sub_eq_half_symmetricTimeError_integral
#print axioms physicalRealTimeEvolution_neg_dllProposal_integrable
#print axioms physicalRealTimeEvolution_neg_dllProposal_integral
#print axioms hasDerivAt_physicalSymmetricTimeError_zero
#print axioms physicalSymmetricTimeError_even
#print axioms physicalSymmetricTimeError_zero
#print axioms abs_two_mul_cos_sub_two_le
#print axioms bohrPhase_symmetric_add_neg
#print axioms two_mul_cos_sub_two_eq
#print axioms zero_evolution
#print axioms iSmulOne_notHermitian

end QuantumAlgorithmResearchTests.GibbsSymmetricTimeErrorRegression
