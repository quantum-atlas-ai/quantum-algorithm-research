import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumKMSInnerProductAndDetailedBalance
set_option backward.isDefEq.respectTransparency false
/-! # Regression tests for stationary KMS-weighted diagonal inner product, quantum–classical observable intertwining, and quantum diagonal Dirichlet energy -/

namespace QuantumAlgorithmResearchTests.CouplingCPQuantumKMSInnerProductRegression

set_option autoImplicit false
set_option warningAsError true


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumKMSInnerProductAndDetailedBalance
open Matrix
open scoped BigOperators ComplexOrder

#check (diagObservable :
  ∀ {Ω : Type*} [DecidableEq Ω], (Ω → ℝ) → (Ω → ℝ) → Matrix Ω Ω ℂ)

#check (realDiag :
  ∀ {Ω : Type*}, (Ω → ℝ) → Matrix Ω Ω ℂ → Ω → ℝ)

#check (kmsDiagInner :
  ∀ {Ω : Type*} [Fintype Ω], (Ω → ℝ) → Matrix Ω Ω ℂ → Matrix Ω Ω ℂ → ℝ)

#check (diagObservable_apply_eq :
  ∀ {Ω : Type*} [DecidableEq Ω] (π_prob : Ω → ℝ) (f : Ω → ℝ) (x : Ω),
    diagObservable π_prob f x x = (π_prob x : ℂ) * (f x : ℂ))

#check (diagObservable_apply_ne :
  ∀ {Ω : Type*} [DecidableEq Ω] (π_prob : Ω → ℝ) (f : Ω → ℝ) {x y : Ω},
    x ≠ y → diagObservable π_prob f x y = 0)

#check (diagPart_diagObservable :
  ∀ {Ω : Type*} [DecidableEq Ω] (π_prob : Ω → ℝ) (f : Ω → ℝ),
    diagPart (diagObservable π_prob f) = diagObservable π_prob f)

#check (offDiagPart_diagObservable :
  ∀ {Ω : Type*} [DecidableEq Ω] (π_prob : Ω → ℝ) (f : Ω → ℝ),
    offDiagPart (diagObservable π_prob f) = 0)

#check (diagObservable_add :
  ∀ {Ω : Type*} [DecidableEq Ω] (π_prob : Ω → ℝ) (f g : Ω → ℝ),
    diagObservable π_prob (fun x => f x + g x) =
      diagObservable π_prob f + diagObservable π_prob g)

#check (diagObservable_smul :
  ∀ {Ω : Type*} [DecidableEq Ω] (π_prob : Ω → ℝ) (c : ℝ) (f : Ω → ℝ),
    diagObservable π_prob (fun x => c * f x) =
      (c : ℂ) • diagObservable π_prob f)

#check (diagObservable_const :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] {S : CouplingSource Ω}
    (π : StationaryLaw S) (c : ℝ),
    diagObservable π.prob (fun _ => c) = (c : ℂ) • diagonalTarget π)

#check (realDiag_diagObservable :
  ∀ {Ω : Type*} [DecidableEq Ω] {π_prob : Ω → ℝ},
    (∀ x : Ω, 0 < π_prob x) → ∀ (f : Ω → ℝ),
    realDiag π_prob (diagObservable π_prob f) = f)

#check (realDiag_diagPart :
  ∀ {Ω : Type*} [DecidableEq Ω] (π_prob : Ω → ℝ) (A : Matrix Ω Ω ℂ),
    realDiag π_prob (diagPart A) = realDiag π_prob A)

#check (realDiag_offDiagPart :
  ∀ {Ω : Type*} [DecidableEq Ω] (π_prob : Ω → ℝ) (A : Matrix Ω Ω ℂ),
    realDiag π_prob (offDiagPart A) = 0)

#check (stationaryExpectation_realDiag :
  ∀ {Ω : Type*} [Fintype Ω] {π_prob : Ω → ℝ},
    (∀ x : Ω, 0 < π_prob x) → ∀ (A : Matrix Ω Ω ℂ),
    stationaryExpectation π_prob (realDiag π_prob A) = (Matrix.trace A).re)

#check (kmsDiagInner_comm :
  ∀ {Ω : Type*} [Fintype Ω] (π_prob : Ω → ℝ) (A B : Matrix Ω Ω ℂ),
    kmsDiagInner π_prob A B = kmsDiagInner π_prob B A)

#check (kmsDiagInner_self_nonneg :
  ∀ {Ω : Type*} [Fintype Ω] {π_prob : Ω → ℝ},
    (∀ x : Ω, 0 ≤ π_prob x) → ∀ (A : Matrix Ω Ω ℂ),
    0 ≤ kmsDiagInner π_prob A A)

#check (kmsDiagInner_diagObservable :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] {π_prob : Ω → ℝ},
    (∀ x : Ω, 0 < π_prob x) → ∀ (f g : Ω → ℝ),
    kmsDiagInner π_prob (diagObservable π_prob f) (diagObservable π_prob g) =
      stationaryInner π_prob f g)

#check (kmsDiagInner_diagPart_left :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (π_prob : Ω → ℝ) (A B : Matrix Ω Ω ℂ),
    kmsDiagInner π_prob (diagPart A) B = kmsDiagInner π_prob A B)

#check (kmsDiagInner_diagPart_right :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (π_prob : Ω → ℝ) (A B : Matrix Ω Ω ℂ),
    kmsDiagInner π_prob A (diagPart B) = kmsDiagInner π_prob A B)

#check (kmsDiagInner_offDiagPart_left :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (π_prob : Ω → ℝ) (A B : Matrix Ω Ω ℂ),
    kmsDiagInner π_prob (offDiagPart A) B = 0)

#check (kmsDiagInner_offDiagPart_right :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (π_prob : Ω → ℝ) (A B : Matrix Ω Ω ℂ),
    kmsDiagInner π_prob A (offDiagPart B) = 0)

#check (weightedLift_iter_diagObservable :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (f : Ω → ℝ),
    diagPart (((weightedLift S π)^[t]) (diagObservable π.prob f)) =
      diagObservable π.prob (iterKernelAct S t f))

#check (weightedLift_diagObservable :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (f : Ω → ℝ),
    diagPart (weightedLift S π (diagObservable π.prob f)) =
      diagObservable π.prob (kernelAct S f))

#check (realDiag_weightedLift_iter :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    realDiag π.prob (((weightedLift S π)^[t]) A) =
      iterKernelAct S t (realDiag π.prob A))

#check (realDiag_weightedLift :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (A : Matrix Ω Ω ℂ),
    realDiag π.prob (weightedLift S π A) =
      kernelAct S (realDiag π.prob A))

#check (realDiag_cesaroLift :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    realDiag π.prob (cesaroLift S π t A) =
      cesaroKernelAct S t (realDiag π.prob A))

#check (kmsDiagInner_weightedLift_selfAdjoint :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → ∀ (A B : Matrix Ω Ω ℂ),
    kmsDiagInner π.prob A (weightedLift S π B) =
      kmsDiagInner π.prob (weightedLift S π A) B)

#check (kmsDiagInner_weightedLift_iter_selfAdjoint :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → ∀ (t : ℕ) (A B : Matrix Ω Ω ℂ),
    kmsDiagInner π.prob A (((weightedLift S π)^[t]) B) =
      kmsDiagInner π.prob (((weightedLift S π)^[t]) A) B)

#check (kmsDiagInner_cesaroLift_selfAdjoint :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → ∀ (t : ℕ) (A B : Matrix Ω Ω ℂ),
    kmsDiagInner π.prob A (cesaroLift S π t B) =
      kmsDiagInner π.prob (cesaroLift S π t A) B)

#check (kmsDiagInner_weightedLift_iter_two_mul_nonneg :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → ∀ (t : ℕ) (A : Matrix Ω Ω ℂ),
    0 ≤ kmsDiagInner π.prob A (((weightedLift S π)^[2 * t]) A))

#check (quantumDiagDirichletEnergy :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω],
    CouplingSource Ω → (Ω → ℝ) → ℕ → Matrix Ω Ω ℂ → ℝ)

#check (quantumDiagDirichletEnergy_diagObservable :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    {π_prob : Ω → ℝ},
    (∀ x : Ω, 0 < π_prob x) → ∀ (t : ℕ) (f : Ω → ℝ),
    quantumDiagDirichletEnergy S π_prob t (diagObservable π_prob f) =
      iterDirichletEnergy S π_prob t f)

#check (quantumDiagDirichletEnergy_diagPart :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π_prob : Ω → ℝ) (t : ℕ) (A : Matrix Ω Ω ℂ),
    quantumDiagDirichletEnergy S π_prob t (diagPart A) =
      quantumDiagDirichletEnergy S π_prob t A)

#check (quantumDiagDirichletEnergy_offDiagPart :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π_prob : Ω → ℝ) (t : ℕ) (A : Matrix Ω Ω ℂ),
    quantumDiagDirichletEnergy S π_prob t (offDiagPart A) = 0)

#check (quantumDiagDirichletEnergy_eq_kmsDiagInner_sub :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    quantumDiagDirichletEnergy S π.prob t A =
      kmsDiagInner π.prob A A -
        kmsDiagInner π.prob A (((weightedLift S π)^[t]) A))

#check (quantumDiagDirichletEnergy_two_mul_eq_variance_diff :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → ∀ (t : ℕ) (A : Matrix Ω Ω ℂ),
    quantumDiagDirichletEnergy S π.prob (2 * t) A =
      stationaryVariance π.prob (realDiag π.prob A) -
        stationaryVariance π.prob (realDiag π.prob (((weightedLift S π)^[t]) A)))

#check (quantumDiagDirichletEnergy_two_mul_nonneg :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → ∀ (t : ℕ) (A : Matrix Ω Ω ℂ),
    0 ≤ quantumDiagDirichletEnergy S π.prob (2 * t) A)

#check (quantumDiagDirichletEnergy_two_mul_mono :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → ∀ {s t : ℕ}, s ≤ t → ∀ (A : Matrix Ω Ω ℂ),
    quantumDiagDirichletEnergy S π.prob (2 * s) A ≤
      quantumDiagDirichletEnergy S π.prob (2 * t) A)

#check (quantumDiagDirichletEnergy_two_mul_refreshSource_ge :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1),
    S.DetailedBalanced π.prob → ∀ (t : ℕ) (A : Matrix Ω Ω ℂ),
    (1 - (1 - α) ^ (2 * t)) * stationaryVariance π.prob (realDiag π.prob A) ≤
      quantumDiagDirichletEnergy (refreshSource S π α hα0 hα1) π.prob (2 * t) A)

#check (general_quantum_kms_inner_product_and_detailed_balance_synthesis :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → ∀ {s t : ℕ}, s ≤ t → ∀ (A B : Matrix Ω Ω ℂ),
    realDiag π.prob (((weightedLift S π)^[t]) A) =
      iterKernelAct S t (realDiag π.prob A) ∧
    realDiag π.prob (cesaroLift S π t A) =
      cesaroKernelAct S t (realDiag π.prob A) ∧
    kmsDiagInner π.prob A (weightedLift S π B) =
      kmsDiagInner π.prob (weightedLift S π A) B ∧
    kmsDiagInner π.prob A (((weightedLift S π)^[t]) B) =
      kmsDiagInner π.prob (((weightedLift S π)^[t]) A) B ∧
    kmsDiagInner π.prob A (cesaroLift S π t B) =
      kmsDiagInner π.prob (cesaroLift S π t A) B ∧
    0 ≤ kmsDiagInner π.prob A (((weightedLift S π)^[2 * t]) A) ∧
    quantumDiagDirichletEnergy S π.prob (2 * t) A =
      stationaryVariance π.prob (realDiag π.prob A) -
        stationaryVariance π.prob (realDiag π.prob (((weightedLift S π)^[t]) A)) ∧
    0 ≤ quantumDiagDirichletEnergy S π.prob (2 * t) A ∧
    quantumDiagDirichletEnergy S π.prob (2 * s) A ≤
      quantumDiagDirichletEnergy S π.prob (2 * t) A)

/-- Concrete `Fin 3` regression theorem on `swapSource3` and `swapLaw3` exercising
quantum–classical observable intertwining, KMS diagonal self-adjointness, even-power
KMS positivity, and $2t$-step quantum diagonal Dirichlet energy relaxation. -/
theorem quantum_kms_swap3_example
    {s t : ℕ} (hst : s ≤ t) (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    realDiag swapLaw3.prob (((weightedLift swapSource3 swapLaw3)^[t]) A) =
      iterKernelAct swapSource3 t (realDiag swapLaw3.prob A) ∧
    realDiag swapLaw3.prob (cesaroLift swapSource3 swapLaw3 t A) =
      cesaroKernelAct swapSource3 t (realDiag swapLaw3.prob A) ∧
    kmsDiagInner swapLaw3.prob A (weightedLift swapSource3 swapLaw3 B) =
      kmsDiagInner swapLaw3.prob (weightedLift swapSource3 swapLaw3 A) B ∧
    kmsDiagInner swapLaw3.prob A (((weightedLift swapSource3 swapLaw3)^[t]) B) =
      kmsDiagInner swapLaw3.prob (((weightedLift swapSource3 swapLaw3)^[t]) A) B ∧
    kmsDiagInner swapLaw3.prob A (cesaroLift swapSource3 swapLaw3 t B) =
      kmsDiagInner swapLaw3.prob (cesaroLift swapSource3 swapLaw3 t A) B ∧
    0 ≤ kmsDiagInner swapLaw3.prob A (((weightedLift swapSource3 swapLaw3)^[2 * t]) A) ∧
    quantumDiagDirichletEnergy swapSource3 swapLaw3.prob (2 * t) A =
      stationaryVariance swapLaw3.prob (realDiag swapLaw3.prob A) -
        stationaryVariance swapLaw3.prob
          (realDiag swapLaw3.prob (((weightedLift swapSource3 swapLaw3)^[t]) A)) ∧
    0 ≤ quantumDiagDirichletEnergy swapSource3 swapLaw3.prob (2 * t) A ∧
    quantumDiagDirichletEnergy swapSource3 swapLaw3.prob (2 * s) A ≤
      quantumDiagDirichletEnergy swapSource3 swapLaw3.prob (2 * t) A :=
  general_quantum_kms_inner_product_and_detailed_balance_synthesis
    swapSource3 swapLaw3 detailedBalanced_swapSource3 hst A B

/-- Concrete `Fin 3` regression theorem on `refreshSource swapSource3 swapLaw3`:
deduces the quantitative geometric lower bound on $2t$-step quantum diagonal Dirichlet energy. -/
theorem quantum_kms_refresh_swap3_example
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    (1 - (1 - α) ^ (2 * t)) * stationaryVariance swapLaw3.prob (realDiag swapLaw3.prob A) ≤
      quantumDiagDirichletEnergy (refreshSource swapSource3 swapLaw3 α hα0 hα1)
        swapLaw3.prob (2 * t) A :=
  quantumDiagDirichletEnergy_two_mul_refreshSource_ge
    swapSource3 swapLaw3 α hα0 hα1 detailedBalanced_swapSource3 t A

#print axioms diagObservable
#print axioms realDiag
#print axioms kmsDiagInner
#print axioms diagObservable_apply_eq
#print axioms diagObservable_apply_ne
#print axioms diagPart_diagObservable
#print axioms offDiagPart_diagObservable
#print axioms diagObservable_add
#print axioms diagObservable_smul
#print axioms diagObservable_const
#print axioms realDiag_diagObservable
#print axioms realDiag_diagPart
#print axioms realDiag_offDiagPart
#print axioms stationaryExpectation_realDiag
#print axioms kmsDiagInner_comm
#print axioms kmsDiagInner_self_nonneg
#print axioms kmsDiagInner_diagObservable
#print axioms kmsDiagInner_diagPart_left
#print axioms kmsDiagInner_diagPart_right
#print axioms kmsDiagInner_offDiagPart_left
#print axioms kmsDiagInner_offDiagPart_right
#print axioms weightedLift_iter_diagObservable
#print axioms weightedLift_diagObservable
#print axioms realDiag_weightedLift_iter
#print axioms realDiag_weightedLift
#print axioms realDiag_cesaroLift
#print axioms kmsDiagInner_weightedLift_selfAdjoint
#print axioms kmsDiagInner_weightedLift_iter_selfAdjoint
#print axioms kmsDiagInner_cesaroLift_selfAdjoint
#print axioms kmsDiagInner_weightedLift_iter_two_mul_nonneg
#print axioms quantumDiagDirichletEnergy
#print axioms quantumDiagDirichletEnergy_diagObservable
#print axioms quantumDiagDirichletEnergy_diagPart
#print axioms quantumDiagDirichletEnergy_offDiagPart
#print axioms quantumDiagDirichletEnergy_eq_kmsDiagInner_sub
#print axioms quantumDiagDirichletEnergy_two_mul_eq_variance_diff
#print axioms quantumDiagDirichletEnergy_two_mul_nonneg
#print axioms quantumDiagDirichletEnergy_two_mul_mono
#print axioms quantumDiagDirichletEnergy_two_mul_refreshSource_ge
#print axioms general_quantum_kms_inner_product_and_detailed_balance_synthesis
#print axioms quantum_kms_swap3_example
#print axioms quantum_kms_refresh_swap3_example

end QuantumAlgorithmResearchTests.CouplingCPQuantumKMSInnerProductRegression
