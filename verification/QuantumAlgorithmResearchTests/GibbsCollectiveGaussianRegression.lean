import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingHighTemperatureComparison
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingGaussianCoercivity
import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianProposal
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalSymmetricTimeError
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalTimeAverageGapLower
import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra


/-! Strict generic collective Gaussian consumers for the completed first
formal noncommuting high-temperature chain.

The collective Gaussian error of the complete filtered family `G` relative
to the bare family is the actual Bochner integral of the collective
time displacement against the actual proposal probability measure
`dllProposalMeasure beta` of variance `beta^2 / 4`, for arbitrary Hermitian
`H`, arbitrary proposal family `A`, arbitrary complex `Y` and every real
`beta`. The integral is consumed as an identity; it is never evaluated or
replaced by a norm bound, and no componentwise local multiplier `M`
appears. The relative scalar window bound `eta <= 1/30` is consumed
separately on the formal window `|beta| * k * K <= 1/100`, distinct from
the stronger centered analytic windows 1/4 and 9/20 that are not claimed.

The lower plain-gap direction below is the variational positive
time-averaging statement; no Loewner ordering `E_g >= E_0` is used or
asserted anywhere. -/

open MeasureTheory ProbabilityTheory Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.Elementwise

namespace QuantumAlgorithmResearchTests.GibbsCollectiveGaussianRegression

variable {D : ℕ} {P : Type*} [Fintype P]

/-! ## 1. The generic collective Gaussian integral identity -/

/-- Check 1a: the literal generic collective identity. The complete filtered
family's collective displacement is exactly the integral of the collective
time displacement against the actual Gaussian proposal measure, for
arbitrary Hermitian `H`, every real `beta`, arbitrary family `A` and
arbitrary complex `Y`. -/
example (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D)
    (Y : Operator D) :
    kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalFilteredProposal H hH β (A p) - A p) Y =
      ∫ t : ℝ, kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalRealTimeEvolution H hH t (A p) - A p) Y ∂dllProposalMeasure β :=
  kmsCommutatorVector_physicalFilteredProposal_sub_integral H hH β A Y

/-- The new generic relative theorem of this file: the complete filtered
gradient vector `G` is within one triangle step of the bare vector, with
the collective error left as the actual unevaluated integral. No local
multiplier, locality or high-temperature premise occurs. -/
theorem collective_relative_triangle (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (Y : Operator D) :
    ‖kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalFilteredProposal H hH β (A p)) Y‖ ≤
      ‖kmsCommutatorVector (hermGibbs H hH β) A Y‖ +
        ‖∫ t : ℝ, kmsCommutatorVector (hermGibbs H hH β)
          (fun p => physicalRealTimeEvolution H hH t (A p) - A p) Y
            ∂dllProposalMeasure β‖ := by
  have htri : ‖kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalFilteredProposal H hH β (A p)) Y‖ ≤
      ‖kmsCommutatorVector (hermGibbs H hH β)
        ((fun p => physicalFilteredProposal H hH β (A p)) - A) Y‖ +
      ‖kmsCommutatorVector (hermGibbs H hH β) A Y‖ := by
    have h2 := norm_add_le
      (kmsCommutatorVector (hermGibbs H hH β)
        ((fun p => physicalFilteredProposal H hH β (A p)) - A) Y)
      (kmsCommutatorVector (hermGibbs H hH β) A Y)
    have heq : kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalFilteredProposal H hH β (A p)) Y =
      kmsCommutatorVector (hermGibbs H hH β)
        ((fun p => physicalFilteredProposal H hH β (A p)) - A) Y +
      kmsCommutatorVector (hermGibbs H hH β) A Y := by
      rw [kmsCommutatorVector_sub]
      abel
    rw [heq]
    exact h2
  have hid := kmsCommutatorVector_physicalFilteredProposal_sub_integral H hH β A Y
  have hconv : kmsCommutatorVector (hermGibbs H hH β)
      ((fun p => physicalFilteredProposal H hH β (A p)) - A) Y =
      kmsCommutatorVector (hermGibbs H hH β)
      (fun p => physicalFilteredProposal H hH β (A p) - A p) Y := rfl
  rw [hconv, hid] at htri
  linarith

/-! ## 2. The variational lower plain-gap direction (no Loewner) -/

/-- Check 2a: under the complete model comparison on the formal window, the
actual plain DLL minimum positive gap is at most the damped one. This lower
direction comes from positive time averaging of the complete family; it is
not a Loewner ordering of the two energies, which would be false in
general. -/
example {n : ℕ} {ι : Type*} [Fintype ι] (hn : 0 < n)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 100 : ℝ)) :
    physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
      physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β :=
  physicalLocalPauliDllPlainPositiveGap_le_dampedPositiveGap_of_comparison hn _
    hH hβ
    (physicalPauliProductDll_comparison_noncommuting_formal_highTemperature
      hn w J hH hβ K hK0 k hk1 hk hK hsmall)

/-! ## 3. The actual probability measure of variance `beta^2 / 4` -/

/-- Check 3a: the proposal measure is literally the centered Gaussian with
variance `beta^2 / 4`; this is the actual definition, not a rescaled one. -/
example (β : ℝ) :
    dllProposalMeasure β = gaussianReal 0 (NNReal.mk (β ^ 2 / 4) (by positivity)) := rfl

/-- Check 3b: it is a genuine probability measure, so constants integrate
to themselves. -/
example (β : ℝ) : IsProbabilityMeasure (dllProposalMeasure β) :=
  dllProposalMeasure_isProbabilityMeasure β

/-- Check 3c: the literal Fourier identity connecting the actual measure to
the existing DLL filter, valid for every `beta` including `0`. -/
example (β ν : ℝ) :
    ∫ t : ℝ, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν t ∂dllProposalMeasure β = (dllGaussianFilter β ν : ℂ) :=
  integral_dllProposal_bohrPhase β ν

/-! ## 4. Floating-free degenerate endpoints -/

/-- Check 4a (zero `beta`): the characteristic function of the actual
proposal measure at `beta = 0` is identically `1` for every frequency, so
the collective Gaussian average degenerates to the identity filter. -/
example (ν : ℝ) :
    ∫ t : ℝ, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν t ∂dllProposalMeasure 0 = 1 := by
  rw [integral_dllProposal_bohrPhase]
  simp [dllGaussianFilter]

/-- Check 4b (zero time): the actual bare real-time evolution at `t = 0` is
the identity, so the collective displacement integrand vanishes pointwise
at `t = 0` for every family `A`. -/
example (H : Operator D) (hH : H.IsHermitian) (A : P → Operator D) :
    (fun p => physicalRealTimeEvolution H hH 0 (A p) - A p) = 0 := by
  funext p
  rw [physicalRealTimeEvolution_zero]
  simp

/-- Check 4c (time derivative): the first time derivative of the symmetric
collective displacement cancels exactly at `t = 0`; the two one-sided
commutator derivatives are opposites. -/
example (H : Operator D) (hH : H.IsHermitian) (A : Operator D) :
    HasDerivAt (fun s : ℝ =>
      physicalRealTimeEvolution H hH s A + physicalRealTimeEvolution H hH (-s) A -
        (2 : ℂ) • A) 0 0 :=
  hasDerivAt_physicalSymmetricTimeError_zero H hH A

/-! ## 5. The relative scalar window -/

/-- Check 5a: the sharp-rate scaling scalar on the conservative formal
window `|beta| * k * K <= 1/100`. -/
example (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 100 : ℝ)) :
    |β| * noncommutingPauliSharpRate β K k ≤ (1 / 32 : ℝ) :=
  noncommutingPauliSharpRate_scaled_le_one_thirtysecond β K hK0 k hsmall

/-- Check 5b: the actual relative error scalar `eta` is at most `1/30` on
the same formal window, and nonnegative for all parameters. -/
example (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 100 : ℝ)) :
    noncommutingPauliGaussianRelativeError β K k ≤ (1 / 30 : ℝ) ∧
      0 ≤ noncommutingPauliGaussianRelativeError β K k :=
  ⟨noncommutingPauliGaussianRelativeError_le_one_thirtieth β K hK0 k hsmall,
    noncommutingPauliGaussianRelativeError_nonneg β K k⟩

#print axioms physicalPauliProductDll_comparison_noncommuting_formal_highTemperature
#print axioms kmsCommutatorVector_physicalFilteredProposal_sub_integral
#print axioms kmsCommutatorVector_filteredLocalPauli_two_sided
#print axioms kmsCommutatorVector_filteredLocalPauli_sub_le_relative
#print axioms physicalLocalPauliDllPlainPositiveGap_le_dampedPositiveGap_of_comparison
#print axioms integral_dllProposal_bohrPhase
#print axioms hasDerivAt_physicalSymmetricTimeError_zero
#print axioms noncommutingPauliSharpRate_scaled_le_one_thirtysecond
#print axioms noncommutingPauliGaussianRelativeError_le_one_thirtieth
#print axioms collective_relative_triangle

end QuantumAlgorithmResearchTests.GibbsCollectiveGaussianRegression
