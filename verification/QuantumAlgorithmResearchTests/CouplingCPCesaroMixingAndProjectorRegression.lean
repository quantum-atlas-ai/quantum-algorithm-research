import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralCesaroMixingAndProjectorSynthesis
set_option backward.isDefEq.respectTransparency false
/-! # Regression tests for stationary projector superoperators, Cesàro time-averaged quantum lifts, and von Neumann ergodic telescoping -/

namespace QuantumAlgorithmResearchTests.CouplingCPCesaroMixingAndProjectorRegression

set_option autoImplicit false
set_option warningAsError true


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralCesaroMixingAndProjectorSynthesis
open Matrix
open scoped BigOperators ComplexOrder

#check (stationaryProjector :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : CouplingSource Ω},
    StationaryLaw S → Matrix Ω Ω ℂ → Matrix Ω Ω ℂ)

#check (cesaroLift :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω),
    StationaryLaw S → ℕ → Matrix Ω Ω ℂ → Matrix Ω Ω ℂ)

#check (stationaryProjector_zero :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : CouplingSource Ω}
    (π : StationaryLaw S),
    stationaryProjector π (0 : Matrix Ω Ω ℂ) = 0)

#check (stationaryProjector_add :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : CouplingSource Ω}
    (π : StationaryLaw S) (A B : Matrix Ω Ω ℂ),
    stationaryProjector π (A + B) =
      stationaryProjector π A + stationaryProjector π B)

#check (stationaryProjector_smul :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : CouplingSource Ω}
    (π : StationaryLaw S) (c : ℂ) (A : Matrix Ω Ω ℂ),
    stationaryProjector π (c • A) = c • stationaryProjector π A)

#check (stationaryProjector_sub :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : CouplingSource Ω}
    (π : StationaryLaw S) (A B : Matrix Ω Ω ℂ),
    stationaryProjector π (A - B) =
      stationaryProjector π A - stationaryProjector π B)

#check (stationaryProjector_sourceTarget :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : CouplingSource Ω}
    (π : StationaryLaw S),
    stationaryProjector π (sourceTarget π) = sourceTarget π)

#check (stationaryProjector_diagonalTarget :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : CouplingSource Ω}
    (π : StationaryLaw S),
    stationaryProjector π (diagonalTarget π) = sourceTarget π)

#check (stationaryProjector_phaseProjector :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : CouplingSource Ω}
    (π : StationaryLaw S) {z : Ω → ℂ},
    UnitPhases z →
    stationaryProjector π (phaseProjector π z) = sourceTarget π)

#check (stationaryProjector_trace :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : CouplingSource Ω}
    (π : StationaryLaw S) (A : Matrix Ω Ω ℂ),
    Matrix.trace (stationaryProjector π A) = Matrix.trace A)

#check (stationaryProjector_idempotent :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : CouplingSource Ω}
    (π : StationaryLaw S) (A : Matrix Ω Ω ℂ),
    stationaryProjector π (stationaryProjector π A) = stationaryProjector π A)

#check (trace_sub_stationaryProjector :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : CouplingSource Ω}
    (π : StationaryLaw S) (A : Matrix Ω Ω ℂ),
    Matrix.trace (A - stationaryProjector π A) = 0)

#check (stationaryProjector_sub_stationaryProjector :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : CouplingSource Ω}
    (π : StationaryLaw S) (A : Matrix Ω Ω ℂ),
    stationaryProjector π (A - stationaryProjector π A) = 0)

#check (stationaryProjector_conjTranspose :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : CouplingSource Ω}
    (π : StationaryLaw S) (A : Matrix Ω Ω ℂ),
    (stationaryProjector π A).conjTranspose = stationaryProjector π A.conjTranspose)

#check (stationaryProjector_isHermitian :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : CouplingSource Ω}
    (π : StationaryLaw S) {A : Matrix Ω Ω ℂ},
    A.IsHermitian → (stationaryProjector π A).IsHermitian)

#check (weightedLift_stationaryProjector :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (A : Matrix Ω Ω ℂ),
    weightedLift S π (stationaryProjector π A) = stationaryProjector π A)

#check (stationaryProjector_weightedLift :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (A : Matrix Ω Ω ℂ),
    stationaryProjector π (weightedLift S π A) = stationaryProjector π A)

#check (weightedLift_stationaryProjector_comm :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (A : Matrix Ω Ω ℂ),
    weightedLift S π (stationaryProjector π A) =
      stationaryProjector π (weightedLift S π A))

#check (weightedLift_iter_stationaryProjector :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    ((weightedLift S π)^[t] (stationaryProjector π A)) = stationaryProjector π A)

#check (stationaryProjector_weightedLift_iter :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    stationaryProjector π (((weightedLift S π)^[t]) A) = stationaryProjector π A)

#check (weightedLift_iter_sub_stationaryProjector :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    ((weightedLift S π)^[t]) (A - stationaryProjector π A) =
      ((weightedLift S π)^[t]) A - stationaryProjector π A)

#check (weightedLift_coalescingSource_eq_stationaryProjector :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (π_prob : Ω → ℝ)
    (hpos : ∀ x : Ω, 0 < π_prob x) (hsum : ∑ x : Ω, π_prob x = 1)
    (A : Matrix Ω Ω ℂ),
    weightedLift (coalescingSource π_prob hpos hsum) (coalescingLaw π_prob hpos hsum) A =
      stationaryProjector (coalescingLaw π_prob hpos hsum) A)

#check (weightedLift_refreshSource_eq_stationaryProjector :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (A : Matrix Ω Ω ℂ),
    weightedLift (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1) A =
      ((1 - α : ℝ) : ℂ) • weightedLift S π A + (α : ℂ) • stationaryProjector π A)

#check (cesaroLift_zero :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (A : Matrix Ω Ω ℂ),
    cesaroLift S π 0 A = A)

#check (cesaroLift_add :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A B : Matrix Ω Ω ℂ),
    cesaroLift S π t (A + B) = cesaroLift S π t A + cesaroLift S π t B)

#check (cesaroLift_smul :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (c : ℂ) (A : Matrix Ω Ω ℂ),
    cesaroLift S π t (c • A) = c • cesaroLift S π t A)

#check (cesaroLift_sub :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A B : Matrix Ω Ω ℂ),
    cesaroLift S π t (A - B) = cesaroLift S π t A - cesaroLift S π t B)

#check (cesaroLift_sourceTarget :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ),
    cesaroLift S π t (sourceTarget π) = sourceTarget π)

#check (cesaroLift_stationaryProjector :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    cesaroLift S π t (stationaryProjector π A) = stationaryProjector π A)

#check (cesaroLift_trace :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    Matrix.trace (cesaroLift S π t A) = Matrix.trace A)

#check (stationaryProjector_cesaroLift :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    stationaryProjector π (cesaroLift S π t A) = stationaryProjector π A)

#check (cesaroLift_stationaryProjector_comm :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    cesaroLift S π t (stationaryProjector π A) =
      stationaryProjector π (cesaroLift S π t A))

#check (cesaroLift_sub_stationaryProjector :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    cesaroLift S π t (A - stationaryProjector π A) =
      cesaroLift S π t A - stationaryProjector π A)

#check (weightedLift_iterate_conjTranspose :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (s : ℕ) (A : Matrix Ω Ω ℂ),
    (((weightedLift S π)^[s]) A).conjTranspose =
      ((weightedLift S π)^[s]) A.conjTranspose)

#check (cesaroLift_conjTranspose :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    (cesaroLift S π t A).conjTranspose = cesaroLift S π t A.conjTranspose)

#check (cesaroLift_isHermitian :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) {A : Matrix Ω Ω ℂ},
    A.IsHermitian → (cesaroLift S π t A).IsHermitian)

#check (weightedLift_cesaroLift_eq_cesaroLift_weightedLift :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    weightedLift S π (cesaroLift S π t A) = cesaroLift S π t (weightedLift S π A))

#check (cesaroLift_sub_weightedLift_cesaroLift :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    cesaroLift S π t A - weightedLift S π (cesaroLift S π t A) =
      (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A - ((weightedLift S π)^[t + 1] A)))

#check (cesaroLift_coalescingSource :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (π_prob : Ω → ℝ)
    (hpos : ∀ x : Ω, 0 < π_prob x) (hsum : ∑ x : Ω, π_prob x = 1)
    (t : ℕ) (A : Matrix Ω Ω ℂ),
    let S_coal := coalescingSource π_prob hpos hsum
    let π_coal := coalescingLaw π_prob hpos hsum
    cesaroLift S_coal π_coal t A =
      (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A + (t : ℂ) • stationaryProjector π_coal A))

#check (cesaroLift_refreshSource_phaseDeviation :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {z : Ω → ℂ},
    UnitPhases z →
    weightedLift S π (phaseProjector π z) = phaseProjector π z →
    ∀ t : ℕ,
      cesaroLift (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1) t
          (phaseProjector π z - sourceTarget π) =
        ((((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - α) ^ s : ℝ)) : ℂ) •
          (phaseProjector π z - sourceTarget π))

#check (general_cesaro_mixing_and_projector_master_synthesis :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (t : ℕ) (A : Matrix Ω Ω ℂ),
    (stationaryProjector π (sourceTarget π) = sourceTarget π ∧
     Matrix.trace (stationaryProjector π A) = Matrix.trace A ∧
     stationaryProjector π (stationaryProjector π A) = stationaryProjector π A ∧
     (A.IsHermitian → (stationaryProjector π A).IsHermitian) ∧
     weightedLift S π (stationaryProjector π A) = stationaryProjector π A ∧
     stationaryProjector π (weightedLift S π A) = stationaryProjector π A ∧
     ((weightedLift S π)^[t] (stationaryProjector π A)) = stationaryProjector π A ∧
     stationaryProjector π (((weightedLift S π)^[t]) A) = stationaryProjector π A) ∧
    (cesaroLift S π 0 A = A ∧
     cesaroLift S π t (sourceTarget π) = sourceTarget π ∧
     cesaroLift S π t (stationaryProjector π A) = stationaryProjector π A ∧
     stationaryProjector π (cesaroLift S π t A) = stationaryProjector π A ∧
     Matrix.trace (cesaroLift S π t A) = Matrix.trace A ∧
     (A.IsHermitian → (cesaroLift S π t A).IsHermitian) ∧
     cesaroLift S π t A - weightedLift S π (cesaroLift S π t A) =
       (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A - ((weightedLift S π)^[t + 1] A))) ∧
    (cesaroLift (coalescingSource π.prob π.positive π.normalized)
        (coalescingLaw π.prob π.positive π.normalized) t A =
      (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) •
        (A + (t : ℂ) • stationaryProjector (coalescingLaw π.prob π.positive π.normalized) A)) ∧
    (∀ (z : Ω → ℂ), UnitPhases z →
      weightedLift S π (phaseProjector π z) = phaseProjector π z →
      cesaroLift (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1) t
          (phaseProjector π z - sourceTarget π) =
        ((((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - α) ^ s : ℝ)) : ℂ) •
          (phaseProjector π z - sourceTarget π)))

/-- Concrete `Fin 3` regression example on `swapSource3` and `swapLaw3` exercising
the stationary projector idempotence, von Neumann ergodic telescoping identity,
and `refreshSource` pure-phase Cesàro contraction. -/
theorem cesaro_mixing_and_projector_swap3_example
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ) (A : Matrix (Fin 3) (Fin 3) ℂ)
    {z : Fin 3 → ℂ} (hz : UnitPhases z)
    (hphase : weightedLift swapSource3 swapLaw3 (phaseProjector swapLaw3 z) =
      phaseProjector swapLaw3 z) :
    stationaryProjector swapLaw3 (stationaryProjector swapLaw3 A) =
      stationaryProjector swapLaw3 A ∧
    stationaryProjector swapLaw3 (cesaroLift swapSource3 swapLaw3 t A) =
      stationaryProjector swapLaw3 A ∧
    cesaroLift swapSource3 swapLaw3 t A -
        weightedLift swapSource3 swapLaw3 (cesaroLift swapSource3 swapLaw3 t A) =
      (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A - ((weightedLift swapSource3 swapLaw3)^[t + 1] A)) ∧
    cesaroLift (refreshSource swapSource3 swapLaw3 α hα0 hα1)
        (refreshLaw swapSource3 swapLaw3 α hα0 hα1) t
        (phaseProjector swapLaw3 z - sourceTarget swapLaw3) =
      ((((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - α) ^ s : ℝ)) : ℂ) •
        (phaseProjector swapLaw3 z - sourceTarget swapLaw3) :=
  ⟨stationaryProjector_idempotent swapLaw3 A,
   stationaryProjector_cesaroLift swapSource3 swapLaw3 t A,
   cesaroLift_sub_weightedLift_cesaroLift swapSource3 swapLaw3 t A,
   cesaroLift_refreshSource_phaseDeviation swapSource3 swapLaw3 α hα0 hα1 hz hphase t⟩

#print axioms stationaryProjector
#print axioms cesaroLift
#print axioms stationaryProjector_zero
#print axioms stationaryProjector_add
#print axioms stationaryProjector_smul
#print axioms stationaryProjector_sub
#print axioms stationaryProjector_sourceTarget
#print axioms stationaryProjector_diagonalTarget
#print axioms stationaryProjector_phaseProjector
#print axioms stationaryProjector_trace
#print axioms stationaryProjector_idempotent
#print axioms trace_sub_stationaryProjector
#print axioms stationaryProjector_sub_stationaryProjector
#print axioms stationaryProjector_conjTranspose
#print axioms stationaryProjector_isHermitian
#print axioms weightedLift_stationaryProjector
#print axioms stationaryProjector_weightedLift
#print axioms weightedLift_stationaryProjector_comm
#print axioms weightedLift_iter_stationaryProjector
#print axioms stationaryProjector_weightedLift_iter
#print axioms weightedLift_iter_sub_stationaryProjector
#print axioms weightedLift_coalescingSource_eq_stationaryProjector
#print axioms weightedLift_refreshSource_eq_stationaryProjector
#print axioms cesaroLift_zero
#print axioms cesaroLift_add
#print axioms cesaroLift_smul
#print axioms cesaroLift_sub
#print axioms cesaroLift_sourceTarget
#print axioms cesaroLift_stationaryProjector
#print axioms cesaroLift_trace
#print axioms stationaryProjector_cesaroLift
#print axioms cesaroLift_stationaryProjector_comm
#print axioms cesaroLift_sub_stationaryProjector
#print axioms weightedLift_iterate_conjTranspose
#print axioms cesaroLift_conjTranspose
#print axioms cesaroLift_isHermitian
#print axioms weightedLift_cesaroLift_eq_cesaroLift_weightedLift
#print axioms cesaroLift_sub_weightedLift_cesaroLift
#print axioms cesaroLift_coalescingSource
#print axioms cesaroLift_refreshSource_phaseDeviation
#print axioms general_cesaro_mixing_and_projector_master_synthesis
#print axioms cesaro_mixing_and_projector_swap3_example

end QuantumAlgorithmResearchTests.CouplingCPCesaroMixingAndProjectorRegression
