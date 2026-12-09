import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralFullQuantumDirichletAndPoincareInequality
set_option backward.isDefEq.respectTransparency false
/-! # Regression tests for full-operator quantum Dirichlet energy, off-diagonal coherence dissipation orthogonal decomposition, and full-operator quantum Poincaré inequalities -/

namespace QuantumAlgorithmResearchTests.CouplingCPFullQuantumDirichletPoincareRegression

set_option autoImplicit false
set_option warningAsError true


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralFullQuantumDirichletAndPoincareInequality
open Matrix
open scoped BigOperators ComplexOrder

#check (dampedDecoupledLift :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω),
    StationaryLaw S → ℝ → Matrix Ω Ω ℂ → Matrix Ω Ω ℂ)

#check (diagWeightedLift :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω),
    StationaryLaw S → Matrix Ω Ω ℂ → Matrix Ω Ω ℂ)

#check (dampedDecoupledLift_iter_apply :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (γ : ℝ) (t : ℕ) (A : Matrix Ω Ω ℂ),
    ((dampedDecoupledLift S π γ)^[t]) A =
      diagPart (((weightedLift S π)^[t]) A) +
        ((γ ^ t : ℝ) : ℂ) • offDiagPart A)

#check (realDiag_dampedDecoupledLift_iter :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (γ : ℝ) (t : ℕ) (A : Matrix Ω Ω ℂ),
    realDiag π.prob (((dampedDecoupledLift S π γ)^[t]) A) =
      realDiag π.prob (((weightedLift S π)^[t]) A))

#check (offDiagPart_dampedDecoupledLift_iter :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (γ : ℝ) (t : ℕ) (A : Matrix Ω Ω ℂ),
    offDiagPart (((dampedDecoupledLift S π γ)^[t]) A) =
      ((γ ^ t : ℝ) : ℂ) • offDiagPart A)

#check (realDiag_diagWeightedLift_iter :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    realDiag π.prob (((diagWeightedLift S π)^[t]) A) =
      realDiag π.prob (((weightedLift S π)^[t]) A))

#check (offDiagFrobInner_dampedDecoupledLift_iter :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (γ : ℝ) (t : ℕ) (A B : Matrix Ω Ω ℂ),
    offDiagFrobInner (((dampedDecoupledLift S π γ)^[t]) A) B =
      γ ^ t * offDiagFrobInner A B)

#check (offDiagCoherenceDirichlet :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω),
    StationaryLaw S → ℕ → Matrix Ω Ω ℂ → ℝ)

#check (fullQuantumDirichletEnergy :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω),
    StationaryLaw S → ℕ → Matrix Ω Ω ℂ → ℝ)

#check (offDiagCoherenceDirichlet_eq :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    offDiagCoherenceDirichlet S π t A =
      (1 - (0 : ℝ) ^ t) * frobNormSq (offDiagPart A))

#check (offDiagCoherenceDirichlet_zero :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (A : Matrix Ω Ω ℂ),
    offDiagCoherenceDirichlet S π 0 A = 0)

#check (offDiagCoherenceDirichlet_of_pos :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) {t : ℕ},
    1 ≤ t → ∀ (A : Matrix Ω Ω ℂ),
    offDiagCoherenceDirichlet S π t A = frobNormSq (offDiagPart A))

#check (offDiagCoherenceDirichlet_nonneg :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    0 ≤ offDiagCoherenceDirichlet S π t A)

#check (offDiagCoherenceDirichlet_mono :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) {t₁ t₂ : ℕ},
    t₁ ≤ t₂ → ∀ (A : Matrix Ω Ω ℂ),
    offDiagCoherenceDirichlet S π t₁ A ≤ offDiagCoherenceDirichlet S π t₂ A)

#check (fullQuantumDirichletEnergy_zero :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (A : Matrix Ω Ω ℂ),
    fullQuantumDirichletEnergy S π 0 A = 0)

#check (fullQuantumDirichletEnergy_orthogonal_decomp :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    fullQuantumDirichletEnergy S π t A =
      quantumDiagDirichletEnergy S π.prob t A +
        offDiagCoherenceDirichlet S π t A)

#check (fullQuantumDirichletEnergy_of_pos :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) {t : ℕ},
    1 ≤ t → ∀ (A : Matrix Ω Ω ℂ),
    fullQuantumDirichletEnergy S π t A =
      quantumDiagDirichletEnergy S π.prob t A + frobNormSq (offDiagPart A))

#check (fullQuantumDirichletEnergy_diagObservable :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (f : Ω → ℝ),
    fullQuantumDirichletEnergy S π t (diagObservable π.prob f) =
      iterDirichletEnergy S π.prob t f)

#check (fullQuantumDirichletEnergy_two_mul_eq_totalCenteredQuantumEnergy_diff :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → ∀ (t : ℕ) (A : Matrix Ω Ω ℂ),
    fullQuantumDirichletEnergy S π (2 * t) A =
      totalCenteredQuantumEnergy π.prob A -
        totalCenteredQuantumEnergy π.prob (((diagWeightedLift S π)^[t]) A))

#check (fullQuantumDirichletEnergy_two_mul_nonneg :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → ∀ (t : ℕ) (A : Matrix Ω Ω ℂ),
    0 ≤ fullQuantumDirichletEnergy S π (2 * t) A)

#check (fullQuantumDirichletEnergy_two_mul_le_totalCenteredQuantumEnergy :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → ∀ (t : ℕ) (A : Matrix Ω Ω ℂ),
    fullQuantumDirichletEnergy S π (2 * t) A ≤
      totalCenteredQuantumEnergy π.prob A)

#check (fullQuantumDirichletEnergy_two_mul_mono :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → ∀ {t₁ t₂ : ℕ},
    t₁ ≤ t₂ → ∀ (A : Matrix Ω Ω ℂ),
    fullQuantumDirichletEnergy S π (2 * t₁) A ≤
      fullQuantumDirichletEnergy S π (2 * t₂) A)

#check (decoupledFullQuantumDirichlet :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω),
    StationaryLaw S → ℝ → ℕ → Matrix Ω Ω ℂ → ℝ)

#check (decoupledFullQuantumDirichlet_eq :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (γ : ℝ) (t : ℕ) (A : Matrix Ω Ω ℂ),
    decoupledFullQuantumDirichlet S π γ t A =
      quantumDiagDirichletEnergy S π.prob t A +
        (1 - γ ^ t) * frobNormSq (offDiagPart A))

#check (decoupledFullQuantumDirichlet_zero_gamma :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    decoupledFullQuantumDirichlet S π 0 t A =
      fullQuantumDirichletEnergy S π t A)

#check (decoupledFullQuantumDirichlet_two_mul_nonneg :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → ∀ {γ : ℝ} {t : ℕ},
    γ ^ (2 * t) ≤ 1 → ∀ (A : Matrix Ω Ω ℂ),
    0 ≤ decoupledFullQuantumDirichlet S π γ (2 * t) A)

#check (fullQuantumDirichletEnergy_one_RefreshSource_ge :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (A : Matrix Ω Ω ℂ),
    α * totalCenteredQuantumEnergy π.prob A ≤
      fullQuantumDirichletEnergy (refreshSource S π α hα0 hα1)
        (refreshLaw S π α hα0 hα1) 1 A)

#check (fullQuantumDirichletEnergy_two_mul_RefreshSource_ge :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1),
    S.DetailedBalanced π.prob → ∀ (t : ℕ) (A : Matrix Ω Ω ℂ),
    (1 - (1 - α) ^ (2 * t)) * totalCenteredQuantumEnergy π.prob A ≤
      fullQuantumDirichletEnergy (refreshSource S π α hα0 hα1)
        (refreshLaw S π α hα0 hα1) (2 * t) A)

#check (fullQuantumDirichletEnergy_one_LazyRefreshSource_ge :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1) (A : Matrix Ω Ω ℂ),
    α_ref * totalCenteredQuantumEnergy π.prob A ≤
      fullQuantumDirichletEnergy
        (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1)
        (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1) 1 A)

#check (fullQuantumDirichletEnergy_two_mul_LazyRefreshSource_ge :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1),
    S.DetailedBalanced π.prob → ∀ (t : ℕ) (A : Matrix Ω Ω ℂ),
    (1 - (1 - α_ref) ^ (2 * t)) * totalCenteredQuantumEnergy π.prob A ≤
      fullQuantumDirichletEnergy
        (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1)
        (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1) (2 * t) A)

#check (diagCesaroLift :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω),
    StationaryLaw S → ℕ → Matrix Ω Ω ℂ → Matrix Ω Ω ℂ)

#check (cesaroFullQuantumDirichletEnergy :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω),
    StationaryLaw S → ℕ → Matrix Ω Ω ℂ → ℝ)

#check (cesaroFullQuantumDirichletEnergy_eq_cesaro_fullQuantumDirichletEnergy :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    cesaroFullQuantumDirichletEnergy S π t A =
      (t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), fullQuantumDirichletEnergy S π s A)

#check (general_full_quantum_dirichlet_and_poincare_inequality_synthesis :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → ∀ (α γ : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {t₁ t₂ : ℕ}, t₁ ≤ t₂ → ∀ (A : Matrix Ω Ω ℂ),
    (fullQuantumDirichletEnergy S π t₂ A =
       quantumDiagDirichletEnergy S π.prob t₂ A +
         offDiagCoherenceDirichlet S π t₂ A ∧
     decoupledFullQuantumDirichlet S π γ t₂ A =
       quantumDiagDirichletEnergy S π.prob t₂ A +
         (1 - γ ^ t₂) * frobNormSq (offDiagPart A) ∧
     cesaroFullQuantumDirichletEnergy S π t₂ A =
       (t₂ + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t₂ + 1),
         fullQuantumDirichletEnergy S π s A) ∧
    (fullQuantumDirichletEnergy S π (2 * t₂) A =
       totalCenteredQuantumEnergy π.prob A -
         totalCenteredQuantumEnergy π.prob (((diagWeightedLift S π)^[t₂]) A) ∧
     0 ≤ fullQuantumDirichletEnergy S π (2 * t₂) A ∧
     fullQuantumDirichletEnergy S π (2 * t₂) A ≤
       totalCenteredQuantumEnergy π.prob A ∧
     fullQuantumDirichletEnergy S π (2 * t₁) A ≤
       fullQuantumDirichletEnergy S π (2 * t₂) A) ∧
    (α * totalCenteredQuantumEnergy π.prob A ≤
       fullQuantumDirichletEnergy (refreshSource S π α hα0 hα1)
         (refreshLaw S π α hα0 hα1) 1 A ∧
     (1 - (1 - α) ^ (2 * t₂)) * totalCenteredQuantumEnergy π.prob A ≤
       fullQuantumDirichletEnergy (refreshSource S π α hα0 hα1)
         (refreshLaw S π α hα0 hα1) (2 * t₂) A))

/-- Concrete `Fin 3` regression theorem on `swapSource3` and `swapLaw3` exercising
orthogonal diagonal/coherence Dirichlet splitting, $\gamma$-damped decoupled Dirichlet
energy, Cesàro averaging, reversible $2t$-step energy drop, and 1-step / $2t$-step
full-operator quantum Poincaré inequalities. -/
theorem full_quantum_dirichlet_swap3_example
    (α γ : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    (fullQuantumDirichletEnergy swapSource3 swapLaw3 t₂ A =
       quantumDiagDirichletEnergy swapSource3 swapLaw3.prob t₂ A +
         offDiagCoherenceDirichlet swapSource3 swapLaw3 t₂ A ∧
     decoupledFullQuantumDirichlet swapSource3 swapLaw3 γ t₂ A =
       quantumDiagDirichletEnergy swapSource3 swapLaw3.prob t₂ A +
         (1 - γ ^ t₂) * frobNormSq (offDiagPart A) ∧
     cesaroFullQuantumDirichletEnergy swapSource3 swapLaw3 t₂ A =
       (t₂ + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t₂ + 1),
         fullQuantumDirichletEnergy swapSource3 swapLaw3 s A) ∧
    (fullQuantumDirichletEnergy swapSource3 swapLaw3 (2 * t₂) A =
       totalCenteredQuantumEnergy swapLaw3.prob A -
         totalCenteredQuantumEnergy swapLaw3.prob
           (((diagWeightedLift swapSource3 swapLaw3)^[t₂]) A) ∧
     0 ≤ fullQuantumDirichletEnergy swapSource3 swapLaw3 (2 * t₂) A ∧
     fullQuantumDirichletEnergy swapSource3 swapLaw3 (2 * t₂) A ≤
       totalCenteredQuantumEnergy swapLaw3.prob A ∧
     fullQuantumDirichletEnergy swapSource3 swapLaw3 (2 * t₁) A ≤
       fullQuantumDirichletEnergy swapSource3 swapLaw3 (2 * t₂) A) ∧
    (α * totalCenteredQuantumEnergy swapLaw3.prob A ≤
       fullQuantumDirichletEnergy (refreshSource swapSource3 swapLaw3 α hα0 hα1)
         (refreshLaw swapSource3 swapLaw3 α hα0 hα1) 1 A ∧
     (1 - (1 - α) ^ (2 * t₂)) * totalCenteredQuantumEnergy swapLaw3.prob A ≤
       fullQuantumDirichletEnergy (refreshSource swapSource3 swapLaw3 α hα0 hα1)
         (refreshLaw swapSource3 swapLaw3 α hα0 hα1) (2 * t₂) A) :=
  general_full_quantum_dirichlet_and_poincare_inequality_synthesis
    swapSource3 swapLaw3 detailedBalanced_swapSource3 α γ hα0 hα1 ht A

#print axioms dampedDecoupledLift
#print axioms diagWeightedLift
#print axioms dampedDecoupledLift_iter_apply
#print axioms realDiag_dampedDecoupledLift_iter
#print axioms offDiagPart_dampedDecoupledLift_iter
#print axioms realDiag_diagWeightedLift_iter
#print axioms offDiagFrobInner_dampedDecoupledLift_iter
#print axioms offDiagCoherenceDirichlet
#print axioms fullQuantumDirichletEnergy
#print axioms offDiagCoherenceDirichlet_eq
#print axioms offDiagCoherenceDirichlet_zero
#print axioms offDiagCoherenceDirichlet_of_pos
#print axioms offDiagCoherenceDirichlet_nonneg
#print axioms offDiagCoherenceDirichlet_mono
#print axioms fullQuantumDirichletEnergy_zero
#print axioms fullQuantumDirichletEnergy_orthogonal_decomp
#print axioms fullQuantumDirichletEnergy_of_pos
#print axioms fullQuantumDirichletEnergy_diagObservable
#print axioms fullQuantumDirichletEnergy_two_mul_eq_totalCenteredQuantumEnergy_diff
#print axioms fullQuantumDirichletEnergy_two_mul_nonneg
#print axioms fullQuantumDirichletEnergy_two_mul_le_totalCenteredQuantumEnergy
#print axioms fullQuantumDirichletEnergy_two_mul_mono
#print axioms decoupledFullQuantumDirichlet
#print axioms decoupledFullQuantumDirichlet_eq
#print axioms decoupledFullQuantumDirichlet_zero_gamma
#print axioms decoupledFullQuantumDirichlet_two_mul_nonneg
#print axioms fullQuantumDirichletEnergy_one_RefreshSource_ge
#print axioms fullQuantumDirichletEnergy_two_mul_RefreshSource_ge
#print axioms fullQuantumDirichletEnergy_one_LazyRefreshSource_ge
#print axioms fullQuantumDirichletEnergy_two_mul_LazyRefreshSource_ge
#print axioms diagCesaroLift
#print axioms cesaroFullQuantumDirichletEnergy
#print axioms cesaroFullQuantumDirichletEnergy_eq_cesaro_fullQuantumDirichletEnergy
#print axioms general_full_quantum_dirichlet_and_poincare_inequality_synthesis
#print axioms full_quantum_dirichlet_swap3_example

end QuantumAlgorithmResearchTests.CouplingCPFullQuantumDirichletPoincareRegression
