import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumCoherenceDecayAndSpectralProjector
set_option backward.isDefEq.respectTransparency false
/-! # Regression tests for quantum operator diagonal/coherence orthogonal decomposition, Pythagorean Frobenius identity, and exact channel decoupling -/

namespace QuantumAlgorithmResearchTests.CouplingCPQuantumCoherenceDecayRegression

set_option autoImplicit false
set_option warningAsError true


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumCoherenceDecayAndSpectralProjector
open Matrix
open scoped BigOperators ComplexOrder

#check (diagPart :
  ∀ {Ω : Type*} [DecidableEq Ω], Matrix Ω Ω ℂ → Matrix Ω Ω ℂ)

#check (offDiagPart :
  ∀ {Ω : Type*} [DecidableEq Ω], Matrix Ω Ω ℂ → Matrix Ω Ω ℂ)

#check (diagPart_apply :
  ∀ {Ω : Type*} [DecidableEq Ω] (A : Matrix Ω Ω ℂ) (x y : Ω),
    diagPart A x y = if x = y then A x x else 0)

#check (offDiagPart_apply :
  ∀ {Ω : Type*} [DecidableEq Ω] (A : Matrix Ω Ω ℂ) (x y : Ω),
    offDiagPart A x y = if x = y then 0 else A x y)

#check (diagPart_apply_eq :
  ∀ {Ω : Type*} [DecidableEq Ω] (A : Matrix Ω Ω ℂ) (x : Ω),
    diagPart A x x = A x x)

#check (diagPart_apply_ne :
  ∀ {Ω : Type*} [DecidableEq Ω] (A : Matrix Ω Ω ℂ) {x y : Ω},
    x ≠ y → diagPart A x y = 0)

#check (offDiagPart_apply_eq :
  ∀ {Ω : Type*} [DecidableEq Ω] (A : Matrix Ω Ω ℂ) (x : Ω),
    offDiagPart A x x = 0)

#check (offDiagPart_apply_ne :
  ∀ {Ω : Type*} [DecidableEq Ω] (A : Matrix Ω Ω ℂ) {x y : Ω},
    x ≠ y → offDiagPart A x y = A x y)

#check (diagPart_zero :
  ∀ {Ω : Type*} [DecidableEq Ω], diagPart (0 : Matrix Ω Ω ℂ) = 0)

#check (offDiagPart_zero :
  ∀ {Ω : Type*} [DecidableEq Ω], offDiagPart (0 : Matrix Ω Ω ℂ) = 0)

#check (diagPart_add :
  ∀ {Ω : Type*} [DecidableEq Ω] (A B : Matrix Ω Ω ℂ),
    diagPart (A + B) = diagPart A + diagPart B)

#check (offDiagPart_add :
  ∀ {Ω : Type*} [DecidableEq Ω] (A B : Matrix Ω Ω ℂ),
    offDiagPart (A + B) = offDiagPart A + offDiagPart B)

#check (diagPart_smul :
  ∀ {Ω : Type*} [DecidableEq Ω] (c : ℂ) (A : Matrix Ω Ω ℂ),
    diagPart (c • A) = c • diagPart A)

#check (offDiagPart_smul :
  ∀ {Ω : Type*} [DecidableEq Ω] (c : ℂ) (A : Matrix Ω Ω ℂ),
    offDiagPart (c • A) = c • offDiagPart A)

#check (diagPart_sub :
  ∀ {Ω : Type*} [DecidableEq Ω] (A B : Matrix Ω Ω ℂ),
    diagPart (A - B) = diagPart A - diagPart B)

#check (offDiagPart_sub :
  ∀ {Ω : Type*} [DecidableEq Ω] (A B : Matrix Ω Ω ℂ),
    offDiagPart (A - B) = offDiagPart A - offDiagPart B)

#check (diagPart_add_offDiagPart :
  ∀ {Ω : Type*} [DecidableEq Ω] (A : Matrix Ω Ω ℂ),
    diagPart A + offDiagPart A = A)

#check (offDiagPart_eq_sub_diagPart :
  ∀ {Ω : Type*} [DecidableEq Ω] (A : Matrix Ω Ω ℂ),
    offDiagPart A = A - diagPart A)

#check (diagPart_eq_sub_offDiagPart :
  ∀ {Ω : Type*} [DecidableEq Ω] (A : Matrix Ω Ω ℂ),
    diagPart A = A - offDiagPart A)

#check (diagPart_idem :
  ∀ {Ω : Type*} [DecidableEq Ω] (A : Matrix Ω Ω ℂ),
    diagPart (diagPart A) = diagPart A)

#check (offDiagPart_idem :
  ∀ {Ω : Type*} [DecidableEq Ω] (A : Matrix Ω Ω ℂ),
    offDiagPart (offDiagPart A) = offDiagPart A)

#check (diagPart_offDiagPart :
  ∀ {Ω : Type*} [DecidableEq Ω] (A : Matrix Ω Ω ℂ),
    diagPart (offDiagPart A) = 0)

#check (offDiagPart_diagPart :
  ∀ {Ω : Type*} [DecidableEq Ω] (A : Matrix Ω Ω ℂ),
    offDiagPart (diagPart A) = 0)

#check (diagPart_conjTranspose :
  ∀ {Ω : Type*} [DecidableEq Ω] (A : Matrix Ω Ω ℂ),
    (diagPart A).conjTranspose = diagPart A.conjTranspose)

#check (offDiagPart_conjTranspose :
  ∀ {Ω : Type*} [DecidableEq Ω] (A : Matrix Ω Ω ℂ),
    (offDiagPart A).conjTranspose = offDiagPart A.conjTranspose)

#check (diagPart_isHermitian :
  ∀ {Ω : Type*} [DecidableEq Ω] {A : Matrix Ω Ω ℂ},
    A.IsHermitian → (diagPart A).IsHermitian)

#check (offDiagPart_isHermitian :
  ∀ {Ω : Type*} [DecidableEq Ω] {A : Matrix Ω Ω ℂ},
    A.IsHermitian → (offDiagPart A).IsHermitian)

#check (diagPart_trace :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (A : Matrix Ω Ω ℂ),
    Matrix.trace (diagPart A) = Matrix.trace A)

#check (offDiagPart_trace :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (A : Matrix Ω Ω ℂ),
    Matrix.trace (offDiagPart A) = 0)

#check (trace_conjTranspose_diagPart_mul_offDiagPart :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (A B : Matrix Ω Ω ℂ),
    Matrix.trace ((diagPart A).conjTranspose * offDiagPart B) = 0)

#check (trace_conjTranspose_offDiagPart_mul_diagPart :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (A B : Matrix Ω Ω ℂ),
    Matrix.trace ((offDiagPart A).conjTranspose * diagPart B) = 0)

#check (trace_conjTranspose_mul_eq_diagPart_add_offDiagPart :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (A B : Matrix Ω Ω ℂ),
    Matrix.trace (A.conjTranspose * B) =
      Matrix.trace ((diagPart A).conjTranspose * diagPart B) +
        Matrix.trace ((offDiagPart A).conjTranspose * offDiagPart B))

#check (frobNormSq_eq_diagPart_add_offDiagPart :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (A : Matrix Ω Ω ℂ),
    (Matrix.trace (A.conjTranspose * A)).re =
      (Matrix.trace ((diagPart A).conjTranspose * diagPart A)).re +
        (Matrix.trace ((offDiagPart A).conjTranspose * offDiagPart A)).re)

#check (stationaryProjector_offDiagPart :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] {S : CouplingSource Ω}
    (π : StationaryLaw S) (A : Matrix Ω Ω ℂ),
    stationaryProjector π (offDiagPart A) = 0)

#check (stationaryProjector_diagPart :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] {S : CouplingSource Ω}
    (π : StationaryLaw S) (A : Matrix Ω Ω ℂ),
    stationaryProjector π (diagPart A) = stationaryProjector π A)

#check (weightedLift_offDiagPart_diag_eq_zero :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (A : Matrix Ω Ω ℂ) (x : Ω),
    weightedLift S π (offDiagPart A) x x = 0)

#check (weightedLift_iter_offDiagPart_diag_eq_zero :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) (x : Ω),
    ((weightedLift S π)^[t]) (offDiagPart A) x x = 0)

#check (diagPart_weightedLift_offDiagPart_eq_zero :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (A : Matrix Ω Ω ℂ),
    diagPart (weightedLift S π (offDiagPart A)) = 0)

#check (offDiagPart_weightedLift_offDiagPart :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (A : Matrix Ω Ω ℂ),
    offDiagPart (weightedLift S π (offDiagPart A)) = weightedLift S π (offDiagPart A))

#check (diagPart_weightedLift_eq_diagPart_weightedLift_diagPart :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (A : Matrix Ω Ω ℂ),
    diagPart (weightedLift S π A) = diagPart (weightedLift S π (diagPart A)))

#check (diagPart_weightedLift_iter_offDiagPart_eq_zero :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    diagPart (((weightedLift S π)^[t]) (offDiagPart A)) = 0)

#check (offDiagPart_weightedLift_iter_offDiagPart :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    offDiagPart (((weightedLift S π)^[t]) (offDiagPart A)) =
      ((weightedLift S π)^[t]) (offDiagPart A))

#check (diagPart_weightedLift_iter_eq_diagPart_weightedLift_iter_diagPart :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    diagPart (((weightedLift S π)^[t]) A) =
      diagPart (((weightedLift S π)^[t]) (diagPart A)))

#check (diagPart_cesaroLift_offDiagPart_eq_zero :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    diagPart (cesaroLift S π t (offDiagPart A)) = 0)

#check (offDiagPart_cesaroLift_offDiagPart :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    offDiagPart (cesaroLift S π t (offDiagPart A)) = cesaroLift S π t (offDiagPart A))

#check (diagPart_cesaroLift_eq_diagPart_cesaroLift_diagPart :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    diagPart (cesaroLift S π t A) = diagPart (cesaroLift S π t (diagPart A)))

#check (weightedLift_iter_frobNormSq_pythagorean :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ),
    (Matrix.trace ((((weightedLift S π)^[t]) A).conjTranspose * ((weightedLift S π)^[t]) A)).re =
      (Matrix.trace
        ((diagPart (((weightedLift S π)^[t]) (diagPart A))).conjTranspose *
          diagPart (((weightedLift S π)^[t]) (diagPart A)))).re +
        (Matrix.trace
          ((offDiagPart (((weightedLift S π)^[t]) A)).conjTranspose *
            offDiagPart (((weightedLift S π)^[t]) A))).re)

#check (weightedLift_coalescingSource_offDiagPart_eq_zero :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω]
    (π_prob : Ω → ℝ) (hpos : ∀ x : Ω, 0 < π_prob x) (hsum : ∑ x : Ω, π_prob x = 1)
    (A : Matrix Ω Ω ℂ),
    weightedLift (coalescingSource π_prob hpos hsum) (coalescingLaw π_prob hpos hsum)
        (offDiagPart A) = 0)

#check (weightedLift_refreshSource_offDiagPart :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (A : Matrix Ω Ω ℂ),
    weightedLift (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1) (offDiagPart A) =
      ((1 - α : ℝ) : ℂ) • weightedLift S π (offDiagPart A))

#check (weightedLift_iter_refreshSource_offDiagPart :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ) (A : Matrix Ω Ω ℂ),
    ((weightedLift (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1))^[t]) (offDiagPart A) =
      (((1 - α) ^ t : ℝ) : ℂ) • ((weightedLift S π)^[t]) (offDiagPart A))

#check (refreshSource_offDiagPart_frobNormSq_eq :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ) (A : Matrix Ω Ω ℂ),
    let S_ref := refreshSource S π α hα0 hα1
    let π_ref := refreshLaw S π α hα0 hα1
    (Matrix.trace
      ((((weightedLift S_ref π_ref)^[t]) (offDiagPart A)).conjTranspose *
        ((weightedLift S_ref π_ref)^[t]) (offDiagPart A))).re =
      (1 - α) ^ (2 * t) *
        (Matrix.trace
          ((((weightedLift S π)^[t]) (offDiagPart A)).conjTranspose *
            ((weightedLift S π)^[t]) (offDiagPart A))).re)

#check (weightedLift_lazyRefreshSource_offDiagPart :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1) (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    (A : Matrix Ω Ω ℂ),
    weightedLift (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1)
        (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1) (offDiagPart A) =
      ((1 - α_ref : ℝ) : ℂ) • ((α_lazy : ℂ) • offDiagPart A) +
        ((1 - α_ref : ℝ) : ℂ) • (((1 - α_lazy : ℝ) : ℂ) • weightedLift S π (offDiagPart A)))

#check (weightedLift_iter_lazyRefreshSource_offDiagPart :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1) (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    (t : ℕ) (A : Matrix Ω Ω ℂ),
    ((weightedLift (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1)
        (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1))^[t]) (offDiagPart A) =
      (((1 - α_ref) ^ t : ℝ) : ℂ) •
        ((weightedLift
          (lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0))
          (lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π))^[t])
          (offDiagPart A))

#check (general_quantum_coherence_and_diagonal_decoupling_synthesis :
  ∀ {Ω : Type*} [DecidableEq Ω] [Fintype Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (t : ℕ) (A B : Matrix Ω Ω ℂ),
    (diagPart A + offDiagPart A = A ∧
     diagPart (diagPart A) = diagPart A ∧
     offDiagPart (offDiagPart A) = offDiagPart A ∧
     diagPart (offDiagPart A) = 0 ∧
     offDiagPart (diagPart A) = 0 ∧
     Matrix.trace (diagPart A) = Matrix.trace A ∧
     Matrix.trace (offDiagPart A) = 0) ∧
    (Matrix.trace (A.conjTranspose * B) =
       Matrix.trace ((diagPart A).conjTranspose * diagPart B) +
         Matrix.trace ((offDiagPart A).conjTranspose * offDiagPart B) ∧
     (Matrix.trace (A.conjTranspose * A)).re =
       (Matrix.trace ((diagPart A).conjTranspose * diagPart A)).re +
         (Matrix.trace ((offDiagPart A).conjTranspose * offDiagPart A)).re) ∧
    (stationaryProjector π (offDiagPart A) = 0 ∧
     stationaryProjector π (diagPart A) = stationaryProjector π A ∧
     diagPart (((weightedLift S π)^[t]) (offDiagPart A)) = 0 ∧
     offDiagPart (((weightedLift S π)^[t]) (offDiagPart A)) =
       ((weightedLift S π)^[t]) (offDiagPart A) ∧
     diagPart (((weightedLift S π)^[t]) A) =
       diagPart (((weightedLift S π)^[t]) (diagPart A)) ∧
     diagPart (cesaroLift S π t (offDiagPart A)) = 0 ∧
     diagPart (cesaroLift S π t A) = diagPart (cesaroLift S π t (diagPart A))) ∧
    (weightedLift (coalescingSource π.prob π.positive π.normalized)
        (coalescingLaw π.prob π.positive π.normalized) (offDiagPart A) = 0 ∧
     ((weightedLift (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1))^[t])
        (offDiagPart A) =
       (((1 - α) ^ t : ℝ) : ℂ) • ((weightedLift S π)^[t]) (offDiagPart A)))

/-- Concrete `Fin 3` regression theorem on `swapSource3` and `swapLaw3` exercising
orthogonal population/coherence decomposition, Pythagorean Frobenius norm splitting,
channel decoupling, and exact `(1 - α)^t` coherence damping under `refreshSource`. -/
theorem quantum_coherence_swap3_example
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    diagPart A + offDiagPart A = A ∧
    (Matrix.trace (A.conjTranspose * A)).re =
      (Matrix.trace ((diagPart A).conjTranspose * diagPart A)).re +
        (Matrix.trace ((offDiagPart A).conjTranspose * offDiagPart A)).re ∧
    diagPart (((weightedLift swapSource3 swapLaw3)^[t]) A) =
      diagPart (((weightedLift swapSource3 swapLaw3)^[t]) (diagPart A)) ∧
    ((weightedLift (refreshSource swapSource3 swapLaw3 α hα0 hα1)
        (refreshLaw swapSource3 swapLaw3 α hα0 hα1))^[t]) (offDiagPart A) =
      (((1 - α) ^ t : ℝ) : ℂ) • ((weightedLift swapSource3 swapLaw3)^[t]) (offDiagPart A) :=
  ⟨diagPart_add_offDiagPart A,
   frobNormSq_eq_diagPart_add_offDiagPart A,
   diagPart_weightedLift_iter_eq_diagPart_weightedLift_iter_diagPart swapSource3 swapLaw3 t A,
   weightedLift_iter_refreshSource_offDiagPart swapSource3 swapLaw3 α hα0 hα1 t A⟩

#print axioms diagPart
#print axioms offDiagPart
#print axioms diagPart_add_offDiagPart
#print axioms diagPart_idem
#print axioms offDiagPart_idem
#print axioms diagPart_offDiagPart
#print axioms offDiagPart_diagPart
#print axioms diagPart_conjTranspose
#print axioms offDiagPart_conjTranspose
#print axioms diagPart_isHermitian
#print axioms offDiagPart_isHermitian
#print axioms diagPart_trace
#print axioms offDiagPart_trace
#print axioms trace_conjTranspose_diagPart_mul_offDiagPart
#print axioms trace_conjTranspose_offDiagPart_mul_diagPart
#print axioms trace_conjTranspose_mul_eq_diagPart_add_offDiagPart
#print axioms frobNormSq_eq_diagPart_add_offDiagPart
#print axioms stationaryProjector_offDiagPart
#print axioms stationaryProjector_diagPart
#print axioms weightedLift_offDiagPart_diag_eq_zero
#print axioms weightedLift_iter_offDiagPart_diag_eq_zero
#print axioms diagPart_weightedLift_offDiagPart_eq_zero
#print axioms offDiagPart_weightedLift_offDiagPart
#print axioms diagPart_weightedLift_eq_diagPart_weightedLift_diagPart
#print axioms diagPart_weightedLift_iter_offDiagPart_eq_zero
#print axioms offDiagPart_weightedLift_iter_offDiagPart
#print axioms diagPart_weightedLift_iter_eq_diagPart_weightedLift_iter_diagPart
#print axioms diagPart_cesaroLift_offDiagPart_eq_zero
#print axioms offDiagPart_cesaroLift_offDiagPart
#print axioms diagPart_cesaroLift_eq_diagPart_cesaroLift_diagPart
#print axioms weightedLift_iter_frobNormSq_pythagorean
#print axioms weightedLift_coalescingSource_offDiagPart_eq_zero
#print axioms weightedLift_refreshSource_offDiagPart
#print axioms weightedLift_iter_refreshSource_offDiagPart
#print axioms refreshSource_offDiagPart_frobNormSq_eq
#print axioms weightedLift_lazyRefreshSource_offDiagPart
#print axioms weightedLift_iter_lazyRefreshSource_offDiagPart
#print axioms general_quantum_coherence_and_diagonal_decoupling_synthesis
#print axioms quantum_coherence_swap3_example

end QuantumAlgorithmResearchTests.CouplingCPQuantumCoherenceDecayRegression
