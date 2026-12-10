import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralFullQuantumKMSOrthogonalDecompositionAndContraction
set_option backward.isDefEq.respectTransparency false
/-! # Regression tests for full quantum KMS–coherence orthogonal decomposition, block-decoupled self-adjointness, and total centered quantum energy contraction -/

namespace QuantumAlgorithmResearchTests.CouplingCPFullQuantumKMSOrthogonalRegression

set_option autoImplicit false
set_option warningAsError true


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralFullQuantumKMSOrthogonalDecompositionAndContraction
open Matrix
open scoped BigOperators ComplexOrder

#check (frobNormSq :
  ∀ {Ω : Type*} [Fintype Ω], Matrix Ω Ω ℂ → ℝ)

#check (offDiagFrobInner :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω],
    Matrix Ω Ω ℂ → Matrix Ω Ω ℂ → ℝ)

#check (offDiagFrobInner_comm :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (A B : Matrix Ω Ω ℂ),
    offDiagFrobInner A B = offDiagFrobInner B A)

#check (offDiagFrobInner_eq_trace_conjTranspose_mul_re :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (A B : Matrix Ω Ω ℂ),
    offDiagFrobInner A B =
      (Matrix.trace ((offDiagPart A).conjTranspose * offDiagPart B)).re)

#check (offDiagFrobInner_self_eq_frobNormSq_offDiagPart :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (A : Matrix Ω Ω ℂ),
    offDiagFrobInner A A = frobNormSq (offDiagPart A))

#check (offDiagFrobInner_self_nonneg :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (A : Matrix Ω Ω ℂ),
    0 ≤ offDiagFrobInner A A)

#check (offDiagFrobInner_diagPart_left :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (A B : Matrix Ω Ω ℂ),
    offDiagFrobInner (diagPart A) B = 0)

#check (offDiagFrobInner_diagPart_right :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (A B : Matrix Ω Ω ℂ),
    offDiagFrobInner A (diagPart B) = 0)

#check (offDiagFrobInner_offDiagPart_left :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (A B : Matrix Ω Ω ℂ),
    offDiagFrobInner (offDiagPart A) B = offDiagFrobInner A B)

#check (offDiagFrobInner_offDiagPart_right :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (A B : Matrix Ω Ω ℂ),
    offDiagFrobInner A (offDiagPart B) = offDiagFrobInner A B)

#check (offDiagFrobInner_diagObservable_left :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (π_prob : Ω → ℝ)
    (f : Ω → ℝ) (B : Matrix Ω Ω ℂ),
    offDiagFrobInner (diagObservable π_prob f) B = 0)

#check (offDiagFrobInner_diagObservable_right :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (π_prob : Ω → ℝ)
    (A : Matrix Ω Ω ℂ) (f : Ω → ℝ),
    offDiagFrobInner A (diagObservable π_prob f) = 0)

#check (fullKMSCoherenceInner :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω],
    (Ω → ℝ) → Matrix Ω Ω ℂ → Matrix Ω Ω ℂ → ℝ)

#check (fullKMSCoherenceNormSq :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω],
    (Ω → ℝ) → Matrix Ω Ω ℂ → ℝ)

#check (fullKMSCoherenceInner_comm :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (π_prob : Ω → ℝ)
    (A B : Matrix Ω Ω ℂ),
    fullKMSCoherenceInner π_prob A B = fullKMSCoherenceInner π_prob B A)

#check (fullKMSCoherenceNormSq_eq :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (π_prob : Ω → ℝ)
    (A : Matrix Ω Ω ℂ),
    fullKMSCoherenceNormSq π_prob A =
      kmsDiagInner π_prob A A + frobNormSq (offDiagPart A))

#check (fullKMSCoherenceNormSq_nonneg :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {π_prob : Ω → ℝ},
    (∀ x : Ω, 0 ≤ π_prob x) → ∀ (A : Matrix Ω Ω ℂ),
    0 ≤ fullKMSCoherenceNormSq π_prob A)

#check (fullKMSCoherenceInner_diagPart_offDiagPart :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (π_prob : Ω → ℝ)
    (A B : Matrix Ω Ω ℂ),
    fullKMSCoherenceInner π_prob (diagPart A) (offDiagPart B) = 0)

#check (fullKMSCoherenceInner_offDiagPart_diagPart :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (π_prob : Ω → ℝ)
    (A B : Matrix Ω Ω ℂ),
    fullKMSCoherenceInner π_prob (offDiagPart A) (diagPart B) = 0)

#check (fullKMSCoherenceInner_orthogonal_decomp :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (π_prob : Ω → ℝ)
    (A B : Matrix Ω Ω ℂ),
    fullKMSCoherenceInner π_prob A B =
      fullKMSCoherenceInner π_prob (diagPart A) (diagPart B) +
        fullKMSCoherenceInner π_prob (offDiagPart A) (offDiagPart B))

#check (fullKMSCoherenceNormSq_pythagorean :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (π_prob : Ω → ℝ)
    (A : Matrix Ω Ω ℂ),
    fullKMSCoherenceNormSq π_prob A =
      fullKMSCoherenceNormSq π_prob (diagPart A) +
        fullKMSCoherenceNormSq π_prob (offDiagPart A))

#check (offDiagFrobInner_weightedLift_selfAdjoint :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.AmplitudeReversible π.prob → ∀ (A B : Matrix Ω Ω ℂ),
    offDiagFrobInner (weightedLift S π (offDiagPart A)) B =
      offDiagFrobInner A (weightedLift S π (offDiagPart B)))

#check (offDiagFrobInner_weightedLift_iter_selfAdjoint :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.AmplitudeReversible π.prob → ∀ (t : ℕ) (A B : Matrix Ω Ω ℂ),
    offDiagFrobInner (((weightedLift S π)^[t]) (offDiagPart A)) B =
      offDiagFrobInner A (((weightedLift S π)^[t]) (offDiagPart B)))

#check (offDiagFrobInner_cesaroLift_selfAdjoint :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.AmplitudeReversible π.prob → ∀ (t : ℕ) (A B : Matrix Ω Ω ℂ),
    offDiagFrobInner (cesaroLift S π t (offDiagPart A)) B =
      offDiagFrobInner A (cesaroLift S π t (offDiagPart B)))

#check (offDiagFrobInner_weightedLift_iter_two_mul_nonneg :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.AmplitudeReversible π.prob → ∀ (t : ℕ) (A : Matrix Ω Ω ℂ),
    0 ≤ offDiagFrobInner (((weightedLift S π)^[2 * t]) (offDiagPart A)) A)

#check (decoupledLift :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω),
    StationaryLaw S → Matrix Ω Ω ℂ → Matrix Ω Ω ℂ)

#check (decoupledCesaroLift :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω),
    StationaryLaw S → ℕ → Matrix Ω Ω ℂ → Matrix Ω Ω ℂ)

#check (diagPart_decoupledLift :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (A : Matrix Ω Ω ℂ),
    diagPart (decoupledLift S π A) = diagPart (weightedLift S π A))

#check (offDiagPart_decoupledLift :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (A : Matrix Ω Ω ℂ),
    offDiagPart (decoupledLift S π A) = weightedLift S π (offDiagPart A))

#check (realDiag_decoupledLift :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (A : Matrix Ω Ω ℂ),
    realDiag π.prob (decoupledLift S π A) = realDiag π.prob (weightedLift S π A))

#check (decoupledLift_iter_apply :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    ((decoupledLift S π)^[t]) A =
      diagPart (((weightedLift S π)^[t]) A) +
        ((weightedLift S π)^[t]) (offDiagPart A))

#check (realDiag_decoupledLift_iter :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    realDiag π.prob (((decoupledLift S π)^[t]) A) =
      realDiag π.prob (((weightedLift S π)^[t]) A))

#check (offDiagPart_decoupledLift_iter :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    offDiagPart (((decoupledLift S π)^[t]) A) =
      ((weightedLift S π)^[t]) (offDiagPart A))

#check (fullKMSCoherenceInner_weightedLift_selfAdjoint :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → S.AmplitudeReversible π.prob →
    ∀ (A B : Matrix Ω Ω ℂ),
    fullKMSCoherenceInner π.prob (decoupledLift S π A) B =
      fullKMSCoherenceInner π.prob A (decoupledLift S π B))

#check (fullKMSCoherenceInner_weightedLift_iter_selfAdjoint :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → S.AmplitudeReversible π.prob →
    ∀ (t : ℕ) (A B : Matrix Ω Ω ℂ),
    fullKMSCoherenceInner π.prob (((decoupledLift S π)^[t]) A) B =
      fullKMSCoherenceInner π.prob A (((decoupledLift S π)^[t]) B))

#check (fullKMSCoherenceInner_cesaroLift_selfAdjoint :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → S.AmplitudeReversible π.prob →
    ∀ (t : ℕ) (A B : Matrix Ω Ω ℂ),
    fullKMSCoherenceInner π.prob (decoupledCesaroLift S π t A) B =
      fullKMSCoherenceInner π.prob A (decoupledCesaroLift S π t B))

#check (fullKMSCoherenceInner_weightedLift_iter_two_mul_nonneg :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → S.AmplitudeReversible π.prob →
    ∀ (t : ℕ) (A : Matrix Ω Ω ℂ),
    0 ≤ fullKMSCoherenceInner π.prob (((decoupledLift S π)^[2 * t]) A) A)

#check (totalCenteredQuantumEnergy :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω],
    (Ω → ℝ) → Matrix Ω Ω ℂ → ℝ)

#check (totalCenteredQuantumEnergy_nonneg :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {π_prob : Ω → ℝ},
    (∀ x : Ω, 0 ≤ π_prob x) → ∀ (A : Matrix Ω Ω ℂ),
    0 ≤ totalCenteredQuantumEnergy π_prob A)

#check (totalCenteredQuantumEnergy_eq_fullKMSCoherenceNormSq_sub_expectationSq :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {π_prob : Ω → ℝ},
    ∑ x : Ω, π_prob x = 1 → ∀ (A : Matrix Ω Ω ℂ),
    totalCenteredQuantumEnergy π_prob A =
      fullKMSCoherenceNormSq π_prob A -
        (stationaryExpectation π_prob (realDiag π_prob A)) ^ 2)

#check (totalCenteredQuantumEnergy_diagPart :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (π_prob : Ω → ℝ)
    (A : Matrix Ω Ω ℂ),
    totalCenteredQuantumEnergy π_prob (diagPart A) =
      stationaryVariance π_prob (realDiag π_prob A))

#check (totalCenteredQuantumEnergy_offDiagPart :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (π_prob : Ω → ℝ)
    (A : Matrix Ω Ω ℂ),
    totalCenteredQuantumEnergy π_prob (offDiagPart A) =
      frobNormSq (offDiagPart A))

#check (totalCenteredQuantumEnergy_pythagorean :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (π_prob : Ω → ℝ)
    (A : Matrix Ω Ω ℂ),
    totalCenteredQuantumEnergy π_prob A =
      totalCenteredQuantumEnergy π_prob (diagPart A) +
        totalCenteredQuantumEnergy π_prob (offDiagPart A))

#check (totalCenteredQuantumEnergy_weightedLift_iter_RefreshSource_le :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (t : ℕ) (A : Matrix Ω Ω ℂ),
    let S_ref := refreshSource S π α hα0 hα1
    let π_ref := refreshLaw S π α hα0 hα1
    totalCenteredQuantumEnergy π.prob (((decoupledLift S_ref π_ref)^[t]) A) ≤
      (1 - α) ^ (2 * t) * stationaryVariance π.prob (realDiag π.prob A) +
        (1 - α) ^ (2 * t) * frobNormSq (((weightedLift S π)^[t]) (offDiagPart A)))

#check (totalCenteredQuantumEnergy_weightedLift_iter_RefreshSource_geometric_contraction :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (t : ℕ) (A : Matrix Ω Ω ℂ),
    frobNormSq (((weightedLift S π)^[t]) (offDiagPart A)) ≤ frobNormSq (offDiagPart A) →
    let S_ref := refreshSource S π α hα0 hα1
    let π_ref := refreshLaw S π α hα0 hα1
    totalCenteredQuantumEnergy π.prob (((decoupledLift S_ref π_ref)^[t]) A) ≤
      (1 - α) ^ (2 * t) * totalCenteredQuantumEnergy π.prob A)

#check (totalCenteredQuantumEnergy_weightedLift_iter_LazyRefreshSource_geometric_contraction :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    (t : ℕ) (A : Matrix Ω Ω ℂ),
    frobNormSq
      (((weightedLift
        (lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0))
        (lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π))^[t])
        (offDiagPart A)) ≤ frobNormSq (offDiagPart A) →
    let S_lr := lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1
    let π_lr := lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1
    totalCenteredQuantumEnergy π.prob (((decoupledLift S_lr π_lr)^[t]) A) ≤
      (1 - α_ref) ^ (2 * t) * totalCenteredQuantumEnergy π.prob A)

#check (general_full_quantum_kms_orthogonal_decomposition_and_contraction_synthesis :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → S.AmplitudeReversible π.prob →
    ∀ (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ) (A B : Matrix Ω Ω ℂ),
    (fullKMSCoherenceInner π.prob (diagPart A) (offDiagPart B) = 0 ∧
     fullKMSCoherenceInner π.prob A B =
       fullKMSCoherenceInner π.prob (diagPart A) (diagPart B) +
         fullKMSCoherenceInner π.prob (offDiagPart A) (offDiagPart B) ∧
     fullKMSCoherenceNormSq π.prob A =
       fullKMSCoherenceNormSq π.prob (diagPart A) +
         fullKMSCoherenceNormSq π.prob (offDiagPart A)) ∧
    (fullKMSCoherenceInner π.prob (decoupledLift S π A) B =
       fullKMSCoherenceInner π.prob A (decoupledLift S π B) ∧
     fullKMSCoherenceInner π.prob (((decoupledLift S π)^[t]) A) B =
       fullKMSCoherenceInner π.prob A (((decoupledLift S π)^[t]) B) ∧
     fullKMSCoherenceInner π.prob (decoupledCesaroLift S π t A) B =
       fullKMSCoherenceInner π.prob A (decoupledCesaroLift S π t B) ∧
     0 ≤ fullKMSCoherenceInner π.prob (((decoupledLift S π)^[2 * t]) A) A) ∧
    (totalCenteredQuantumEnergy π.prob A =
       totalCenteredQuantumEnergy π.prob (diagPart A) +
         totalCenteredQuantumEnergy π.prob (offDiagPart A) ∧
     totalCenteredQuantumEnergy π.prob
         (((decoupledLift (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1))^[t]) A) ≤
       (1 - α) ^ (2 * t) * stationaryVariance π.prob (realDiag π.prob A) +
         (1 - α) ^ (2 * t) * frobNormSq (((weightedLift S π)^[t]) (offDiagPart A))))

/-- Concrete `Fin 3` regression theorem on `swapSource3` and `swapLaw3` exercising
orthogonal `fullKMSCoherenceInner` / `fullKMSCoherenceNormSq` decomposition,
full-operator self-adjointness and even-power positivity of `decoupledLift`,
and multi-step `totalCenteredQuantumEnergy` contraction under `refreshSource`. -/
theorem full_quantum_kms_swap3_example
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ) (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    (fullKMSCoherenceInner swapLaw3.prob (diagPart A) (offDiagPart B) = 0 ∧
     fullKMSCoherenceInner swapLaw3.prob A B =
       fullKMSCoherenceInner swapLaw3.prob (diagPart A) (diagPart B) +
         fullKMSCoherenceInner swapLaw3.prob (offDiagPart A) (offDiagPart B) ∧
     fullKMSCoherenceNormSq swapLaw3.prob A =
       fullKMSCoherenceNormSq swapLaw3.prob (diagPart A) +
         fullKMSCoherenceNormSq swapLaw3.prob (offDiagPart A)) ∧
    (fullKMSCoherenceInner swapLaw3.prob (decoupledLift swapSource3 swapLaw3 A) B =
       fullKMSCoherenceInner swapLaw3.prob A (decoupledLift swapSource3 swapLaw3 B) ∧
     fullKMSCoherenceInner swapLaw3.prob (((decoupledLift swapSource3 swapLaw3)^[t]) A) B =
       fullKMSCoherenceInner swapLaw3.prob A (((decoupledLift swapSource3 swapLaw3)^[t]) B) ∧
     fullKMSCoherenceInner swapLaw3.prob (decoupledCesaroLift swapSource3 swapLaw3 t A) B =
       fullKMSCoherenceInner swapLaw3.prob A (decoupledCesaroLift swapSource3 swapLaw3 t B) ∧
     0 ≤ fullKMSCoherenceInner swapLaw3.prob
       (((decoupledLift swapSource3 swapLaw3)^[2 * t]) A) A) ∧
    (totalCenteredQuantumEnergy swapLaw3.prob A =
       totalCenteredQuantumEnergy swapLaw3.prob (diagPart A) +
         totalCenteredQuantumEnergy swapLaw3.prob (offDiagPart A) ∧
     totalCenteredQuantumEnergy swapLaw3.prob
         (((decoupledLift
           (refreshSource swapSource3 swapLaw3 α hα0 hα1)
           (refreshLaw swapSource3 swapLaw3 α hα0 hα1))^[t]) A) ≤
       (1 - α) ^ (2 * t) * stationaryVariance swapLaw3.prob (realDiag swapLaw3.prob A) +
         (1 - α) ^ (2 * t) *
           frobNormSq (((weightedLift swapSource3 swapLaw3)^[t]) (offDiagPart A))) :=
  general_full_quantum_kms_orthogonal_decomposition_and_contraction_synthesis
    swapSource3 swapLaw3 detailedBalanced_swapSource3 amplitudeReversible_swapSource3
    α hα0 hα1 t A B

#print axioms frobNormSq
#print axioms offDiagFrobInner
#print axioms offDiagFrobInner_comm
#print axioms offDiagFrobInner_eq_trace_conjTranspose_mul_re
#print axioms offDiagFrobInner_self_eq_frobNormSq_offDiagPart
#print axioms offDiagFrobInner_self_nonneg
#print axioms offDiagFrobInner_diagPart_left
#print axioms offDiagFrobInner_diagPart_right
#print axioms offDiagFrobInner_offDiagPart_left
#print axioms offDiagFrobInner_offDiagPart_right
#print axioms offDiagFrobInner_diagObservable_left
#print axioms offDiagFrobInner_diagObservable_right
#print axioms fullKMSCoherenceInner
#print axioms fullKMSCoherenceNormSq
#print axioms fullKMSCoherenceInner_comm
#print axioms fullKMSCoherenceNormSq_eq
#print axioms fullKMSCoherenceNormSq_nonneg
#print axioms fullKMSCoherenceInner_diagPart_offDiagPart
#print axioms fullKMSCoherenceInner_offDiagPart_diagPart
#print axioms fullKMSCoherenceInner_orthogonal_decomp
#print axioms fullKMSCoherenceNormSq_pythagorean
#print axioms offDiagFrobInner_weightedLift_selfAdjoint
#print axioms offDiagFrobInner_weightedLift_iter_selfAdjoint
#print axioms offDiagFrobInner_cesaroLift_selfAdjoint
#print axioms offDiagFrobInner_weightedLift_iter_two_mul_nonneg
#print axioms decoupledLift
#print axioms decoupledCesaroLift
#print axioms diagPart_decoupledLift
#print axioms offDiagPart_decoupledLift
#print axioms realDiag_decoupledLift
#print axioms decoupledLift_iter_apply
#print axioms realDiag_decoupledLift_iter
#print axioms offDiagPart_decoupledLift_iter
#print axioms fullKMSCoherenceInner_weightedLift_selfAdjoint
#print axioms fullKMSCoherenceInner_weightedLift_iter_selfAdjoint
#print axioms fullKMSCoherenceInner_cesaroLift_selfAdjoint
#print axioms fullKMSCoherenceInner_weightedLift_iter_two_mul_nonneg
#print axioms totalCenteredQuantumEnergy
#print axioms totalCenteredQuantumEnergy_nonneg
#print axioms totalCenteredQuantumEnergy_eq_fullKMSCoherenceNormSq_sub_expectationSq
#print axioms totalCenteredQuantumEnergy_diagPart
#print axioms totalCenteredQuantumEnergy_offDiagPart
#print axioms totalCenteredQuantumEnergy_pythagorean
#print axioms totalCenteredQuantumEnergy_weightedLift_iter_RefreshSource_le
#print axioms totalCenteredQuantumEnergy_weightedLift_iter_RefreshSource_geometric_contraction
#print axioms totalCenteredQuantumEnergy_weightedLift_iter_LazyRefreshSource_geometric_contraction
#print axioms general_full_quantum_kms_orthogonal_decomposition_and_contraction_synthesis
#print axioms full_quantum_kms_swap3_example

end QuantumAlgorithmResearchTests.CouplingCPFullQuantumKMSOrthogonalRegression
