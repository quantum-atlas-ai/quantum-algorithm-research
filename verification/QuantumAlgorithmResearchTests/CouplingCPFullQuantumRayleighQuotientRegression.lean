import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralFullQuantumRayleighQuotientAndSpectralGap
set_option backward.isDefEq.respectTransparency false
/-! # Regression tests for centered full-operator projection, full-operator quantum Rayleigh–Poincaré spectral gap equivalence, and damped-decoupled Rayleigh upper bounds -/

namespace QuantumAlgorithmResearchTests.CouplingCPFullQuantumRayleighQuotientRegression

set_option autoImplicit false
set_option warningAsError true


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralFullQuantumRayleighQuotientAndSpectralGap
open Matrix
open scoped BigOperators ComplexOrder

#check (centeredFullOperator :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω],
    (Ω → ℝ) → Matrix Ω Ω ℂ → Matrix Ω Ω ℂ)

#check (offDiagPart_centeredFullOperator :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (π_prob : Ω → ℝ)
    (A : Matrix Ω Ω ℂ),
    offDiagPart (centeredFullOperator π_prob A) = offDiagPart A)

#check (realDiag_centeredFullOperator :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {π_prob : Ω → ℝ},
    (∀ x : Ω, 0 < π_prob x) → ∀ (A : Matrix Ω Ω ℂ),
    realDiag π_prob (centeredFullOperator π_prob A) =
      fun x => realDiag π_prob A x - stationaryExpectation π_prob (realDiag π_prob A))

#check (stationaryExpectation_realDiag_centeredFullOperator :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {π_prob : Ω → ℝ},
    (∀ x : Ω, 0 < π_prob x) → ∑ x : Ω, π_prob x = 1 →
    ∀ (A : Matrix Ω Ω ℂ),
    stationaryExpectation π_prob (realDiag π_prob (centeredFullOperator π_prob A)) = 0)

#check (kmsDiagInner_centeredFullOperator_self :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {π_prob : Ω → ℝ},
    (∀ x : Ω, 0 < π_prob x) → ∀ (A : Matrix Ω Ω ℂ),
    kmsDiagInner π_prob (centeredFullOperator π_prob A) (centeredFullOperator π_prob A) =
      stationaryVariance π_prob (realDiag π_prob A))

#check (fullKMSCoherenceNormSq_centeredFullOperator_eq_totalCenteredQuantumEnergy :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {π_prob : Ω → ℝ},
    (∀ x : Ω, 0 < π_prob x) → ∀ (A : Matrix Ω Ω ℂ),
    fullKMSCoherenceNormSq π_prob (centeredFullOperator π_prob A) =
      totalCenteredQuantumEnergy π_prob A)

#check (totalCenteredQuantumEnergy_centeredFullOperator :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {π_prob : Ω → ℝ},
    (∀ x : Ω, 0 < π_prob x) → ∑ x : Ω, π_prob x = 1 →
    ∀ (A : Matrix Ω Ω ℂ),
    totalCenteredQuantumEnergy π_prob (centeredFullOperator π_prob A) =
      totalCenteredQuantumEnergy π_prob A)

#check (fullQuantumRayleighCovariance :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω),
    StationaryLaw S → ℕ → Matrix Ω Ω ℂ → ℝ)

#check (fullQuantumRayleighCovariance_add_fullQuantumDirichletEnergy :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    fullQuantumRayleighCovariance S π t A +
      fullQuantumDirichletEnergy S π t A =
      totalCenteredQuantumEnergy π.prob A)

#check (fullQuantumDirichletEnergy_eq_totalCenteredQuantumEnergy_sub_rayleighCovariance :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    fullQuantumDirichletEnergy S π t A =
      totalCenteredQuantumEnergy π.prob A -
        fullQuantumRayleighCovariance S π t A)

#check (fullQuantumDirichletEnergy_centeredFullOperator :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    fullQuantumDirichletEnergy S π t (centeredFullOperator π.prob A) =
      fullQuantumDirichletEnergy S π t A)

#check (fullQuantumRayleighCovariance_centeredFullOperator :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    fullQuantumRayleighCovariance S π t (centeredFullOperator π.prob A) =
      fullQuantumRayleighCovariance S π t A)

#check (fullQuantumPoincare_iff_rayleigh_upper_bound_pointwise :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (γ : ℝ) (t : ℕ) (A : Matrix Ω Ω ℂ),
    γ * totalCenteredQuantumEnergy π.prob A ≤ fullQuantumDirichletEnergy S π t A ↔
      fullQuantumRayleighCovariance S π t A ≤
        (1 - γ) * totalCenteredQuantumEnergy π.prob A)

#check (fullQuantumPoincare_iff_rayleigh_upper_bound :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (γ : ℝ) (t : ℕ),
    (∀ A : Matrix Ω Ω ℂ,
      γ * totalCenteredQuantumEnergy π.prob A ≤ fullQuantumDirichletEnergy S π t A) ↔
    (∀ A : Matrix Ω Ω ℂ,
      fullQuantumRayleighCovariance S π t A ≤
        (1 - γ) * totalCenteredQuantumEnergy π.prob A))

#check (fullQuantumRayleighCovariance_two_mul_eq_totalCenteredQuantumEnergy_iter :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → ∀ (t : ℕ) (A : Matrix Ω Ω ℂ),
    fullQuantumRayleighCovariance S π (2 * t) A =
      totalCenteredQuantumEnergy π.prob (((diagWeightedLift S π)^[t]) A))

#check (fullQuantumRayleighCovariance_two_mul_nonneg :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → ∀ (t : ℕ) (A : Matrix Ω Ω ℂ),
    0 ≤ fullQuantumRayleighCovariance S π (2 * t) A)

#check (fullQuantumRayleighCovariance_two_mul_le_totalCenteredQuantumEnergy :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → ∀ (t : ℕ) (A : Matrix Ω Ω ℂ),
    fullQuantumRayleighCovariance S π (2 * t) A ≤
      totalCenteredQuantumEnergy π.prob A)

#check (fullQuantumRayleighCovariance_two_mul_anti :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → ∀ {t₁ t₂ : ℕ},
    t₁ ≤ t₂ → ∀ (A : Matrix Ω Ω ℂ),
    fullQuantumRayleighCovariance S π (2 * t₂) A ≤
      fullQuantumRayleighCovariance S π (2 * t₁) A)

#check (decoupledFullQuantumRayleighCovariance :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω),
    StationaryLaw S → ℝ → ℕ → Matrix Ω Ω ℂ → ℝ)

#check (decoupledFullQuantumRayleighCovariance_add_decoupledDirichlet :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (γ : ℝ) (t : ℕ) (A : Matrix Ω Ω ℂ),
    decoupledFullQuantumRayleighCovariance S π γ t A +
      decoupledFullQuantumDirichlet S π γ t A =
      totalCenteredQuantumEnergy π.prob A)

#check (decoupledFullQuantumRayleighCovariance_zero_gamma :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    decoupledFullQuantumRayleighCovariance S π 0 t A =
      fullQuantumRayleighCovariance S π t A)

#check (fullQuantumRayleighCovariance_one_RefreshSource_le :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (A : Matrix Ω Ω ℂ),
    fullQuantumRayleighCovariance (refreshSource S π α hα0 hα1)
        (refreshLaw S π α hα0 hα1) 1 A ≤
      (1 - α) * totalCenteredQuantumEnergy π.prob A)

#check (fullQuantumRayleighCovariance_two_mul_RefreshSource_le :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1),
    S.DetailedBalanced π.prob → ∀ (t : ℕ) (A : Matrix Ω Ω ℂ),
    fullQuantumRayleighCovariance (refreshSource S π α hα0 hα1)
        (refreshLaw S π α hα0 hα1) (2 * t) A ≤
      (1 - α) ^ (2 * t) * totalCenteredQuantumEnergy π.prob A)

#check (fullQuantumRayleighCovariance_one_LazyRefreshSource_le :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1) (A : Matrix Ω Ω ℂ),
    fullQuantumRayleighCovariance
        (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1)
        (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1) 1 A ≤
      (1 - α_ref) * totalCenteredQuantumEnergy π.prob A)

#check (fullQuantumRayleighCovariance_two_mul_LazyRefreshSource_le :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1),
    S.DetailedBalanced π.prob → ∀ (t : ℕ) (A : Matrix Ω Ω ℂ),
    fullQuantumRayleighCovariance
        (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1)
        (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1) (2 * t) A ≤
      (1 - α_ref) ^ (2 * t) * totalCenteredQuantumEnergy π.prob A)

#check (general_full_quantum_rayleigh_quotient_and_spectral_gap_synthesis :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → ∀ (α γ : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {t₁ t₂ : ℕ}, t₁ ≤ t₂ → ∀ (A : Matrix Ω Ω ℂ),
    (fullKMSCoherenceNormSq π.prob (centeredFullOperator π.prob A) =
       totalCenteredQuantumEnergy π.prob A ∧
     totalCenteredQuantumEnergy π.prob (centeredFullOperator π.prob A) =
       totalCenteredQuantumEnergy π.prob A ∧
     fullQuantumRayleighCovariance S π t₂ A +
       fullQuantumDirichletEnergy S π t₂ A =
       totalCenteredQuantumEnergy π.prob A ∧
     (γ * totalCenteredQuantumEnergy π.prob A ≤ fullQuantumDirichletEnergy S π t₂ A ↔
       fullQuantumRayleighCovariance S π t₂ A ≤
         (1 - γ) * totalCenteredQuantumEnergy π.prob A)) ∧
    (fullQuantumRayleighCovariance S π (2 * t₂) A =
       totalCenteredQuantumEnergy π.prob (((diagWeightedLift S π)^[t₂]) A) ∧
     0 ≤ fullQuantumRayleighCovariance S π (2 * t₂) A ∧
     fullQuantumRayleighCovariance S π (2 * t₂) A ≤
       totalCenteredQuantumEnergy π.prob A ∧
     fullQuantumRayleighCovariance S π (2 * t₂) A ≤
       fullQuantumRayleighCovariance S π (2 * t₁) A) ∧
    (fullQuantumRayleighCovariance (refreshSource S π α hα0 hα1)
         (refreshLaw S π α hα0 hα1) 1 A ≤
       (1 - α) * totalCenteredQuantumEnergy π.prob A ∧
     fullQuantumRayleighCovariance (refreshSource S π α hα0 hα1)
         (refreshLaw S π α hα0 hα1) (2 * t₂) A ≤
       (1 - α) ^ (2 * t₂) * totalCenteredQuantumEnergy π.prob A))

/-- Concrete `Fin 3` regression theorem on `swapSource3` and `swapLaw3` exercising
`centeredFullOperator` norm-to-total-energy identity, complementary Rayleigh/Dirichlet
conservation, Rayleigh–Poincaré spectral gap equivalence, reversible even-power Rayleigh
positivity and antitonicity, and 1-step / $2t$-step Rayleigh upper bounds for `refreshSource`. -/
theorem full_quantum_rayleigh_swap3_example
    (α γ : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    (fullKMSCoherenceNormSq swapLaw3.prob (centeredFullOperator swapLaw3.prob A) =
       totalCenteredQuantumEnergy swapLaw3.prob A ∧
     totalCenteredQuantumEnergy swapLaw3.prob (centeredFullOperator swapLaw3.prob A) =
       totalCenteredQuantumEnergy swapLaw3.prob A ∧
     fullQuantumRayleighCovariance swapSource3 swapLaw3 t₂ A +
       fullQuantumDirichletEnergy swapSource3 swapLaw3 t₂ A =
       totalCenteredQuantumEnergy swapLaw3.prob A ∧
     (γ * totalCenteredQuantumEnergy swapLaw3.prob A ≤
       fullQuantumDirichletEnergy swapSource3 swapLaw3 t₂ A ↔
       fullQuantumRayleighCovariance swapSource3 swapLaw3 t₂ A ≤
         (1 - γ) * totalCenteredQuantumEnergy swapLaw3.prob A)) ∧
    (fullQuantumRayleighCovariance swapSource3 swapLaw3 (2 * t₂) A =
       totalCenteredQuantumEnergy swapLaw3.prob
         (((diagWeightedLift swapSource3 swapLaw3)^[t₂]) A) ∧
     0 ≤ fullQuantumRayleighCovariance swapSource3 swapLaw3 (2 * t₂) A ∧
     fullQuantumRayleighCovariance swapSource3 swapLaw3 (2 * t₂) A ≤
       totalCenteredQuantumEnergy swapLaw3.prob A ∧
     fullQuantumRayleighCovariance swapSource3 swapLaw3 (2 * t₂) A ≤
       fullQuantumRayleighCovariance swapSource3 swapLaw3 (2 * t₁) A) ∧
    (fullQuantumRayleighCovariance (refreshSource swapSource3 swapLaw3 α hα0 hα1)
         (refreshLaw swapSource3 swapLaw3 α hα0 hα1) 1 A ≤
       (1 - α) * totalCenteredQuantumEnergy swapLaw3.prob A ∧
     fullQuantumRayleighCovariance (refreshSource swapSource3 swapLaw3 α hα0 hα1)
         (refreshLaw swapSource3 swapLaw3 α hα0 hα1) (2 * t₂) A ≤
       (1 - α) ^ (2 * t₂) * totalCenteredQuantumEnergy swapLaw3.prob A) :=
  general_full_quantum_rayleigh_quotient_and_spectral_gap_synthesis
    swapSource3 swapLaw3 detailedBalanced_swapSource3 α γ hα0 hα1 ht A

#print axioms centeredFullOperator
#print axioms offDiagPart_centeredFullOperator
#print axioms realDiag_centeredFullOperator
#print axioms stationaryExpectation_realDiag_centeredFullOperator
#print axioms kmsDiagInner_centeredFullOperator_self
#print axioms fullKMSCoherenceNormSq_centeredFullOperator_eq_totalCenteredQuantumEnergy
#print axioms totalCenteredQuantumEnergy_centeredFullOperator
#print axioms fullQuantumRayleighCovariance
#print axioms fullQuantumRayleighCovariance_add_fullQuantumDirichletEnergy
#print axioms fullQuantumDirichletEnergy_eq_totalCenteredQuantumEnergy_sub_rayleighCovariance
#print axioms fullQuantumDirichletEnergy_centeredFullOperator
#print axioms fullQuantumRayleighCovariance_centeredFullOperator
#print axioms fullQuantumPoincare_iff_rayleigh_upper_bound_pointwise
#print axioms fullQuantumPoincare_iff_rayleigh_upper_bound
#print axioms fullQuantumRayleighCovariance_two_mul_eq_totalCenteredQuantumEnergy_iter
#print axioms fullQuantumRayleighCovariance_two_mul_nonneg
#print axioms fullQuantumRayleighCovariance_two_mul_le_totalCenteredQuantumEnergy
#print axioms fullQuantumRayleighCovariance_two_mul_anti
#print axioms decoupledFullQuantumRayleighCovariance
#print axioms decoupledFullQuantumRayleighCovariance_add_decoupledDirichlet
#print axioms decoupledFullQuantumRayleighCovariance_zero_gamma
#print axioms fullQuantumRayleighCovariance_one_RefreshSource_le
#print axioms fullQuantumRayleighCovariance_two_mul_RefreshSource_le
#print axioms fullQuantumRayleighCovariance_one_LazyRefreshSource_le
#print axioms fullQuantumRayleighCovariance_two_mul_LazyRefreshSource_le
#print axioms general_full_quantum_rayleigh_quotient_and_spectral_gap_synthesis
#print axioms full_quantum_rayleigh_swap3_example

end QuantumAlgorithmResearchTests.CouplingCPFullQuantumRayleighQuotientRegression
