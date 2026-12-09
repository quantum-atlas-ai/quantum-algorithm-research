import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleSpectralAndLazyRefreshBridge
set_option backward.isDefEq.respectTransparency false
/-!
# Quantum operator diagonal/coherence orthogonal decomposition, Pythagorean Frobenius identity, and exact channel decoupling

This module establishes the orthogonal population/coherence decomposition of quantum
operators `A = diagPart A + offDiagPart A` and proves its exact decoupling under
stationary-ratio coupling channels `weightedLift S π`, their multi-step iterates,
`cesaroLift`, `stationaryProjector`, `coalescingSource`, `refreshSource`, and `lazyRefreshSource`:
1. **Diagonal (`diagPart`) and Off-Diagonal Coherence (`offDiagPart`) Superoperators**:
   - Defines `diagPart A` and `offDiagPart A` on `Matrix Ω Ω ℂ`.
   - Proves complementary idempotent projection identities (`diagPart_add_offDiagPart`,
     `diagPart_idem`, `offDiagPart_idem`, `diagPart_offDiagPart`, `offDiagPart_diagPart`),
     linearity, $\dagger$-equivariance (`diagPart_conjTranspose`, `offDiagPart_conjTranspose`),
     and Hermiticity preservation (`diagPart_isHermitian`, `offDiagPart_isHermitian`).
   - Proves trace localization (`diagPart_trace`, `offDiagPart_trace`), Hilbert–Schmidt
     orthogonality (`trace_conjTranspose_diagPart_mul_offDiagPart`,
     `trace_conjTranspose_offDiagPart_mul_diagPart`), inner-product splitting
     (`trace_conjTranspose_mul_eq_diagPart_add_offDiagPart`), and the Pythagorean
     Frobenius norm identity (`frobNormSq_eq_diagPart_add_offDiagPart`).
2. **Exact Diagonal/Coherence Decoupling & Universal Coherence Damping under `refreshSource` and `lazyRefreshSource`**:
   - Proves that the off-diagonal coherence subspace `{B | diagPart B = 0}` is invariant
     under `weightedLift S π`, all iterates `(weightedLift S π)^[t]`, and `cesaroLift S π t`.
   - Deduces that the diagonal evolution `diagPart (((weightedLift S π)^[t]) A)` depends
     purely on `diagPart A` (`diagPart_weightedLift_iter_eq_diagPart_weightedLift_iter_diagPart`),
     yields the $t$-step Pythagorean Frobenius decomposition (`weightedLift_iter_frobNormSq_pythagorean`),
     and shows that `stationaryProjector π` annihilates `offDiagPart A`.
   - Proves 1-step coherence annihilation under `coalescingSource`
     (`weightedLift_coalescingSource_offDiagPart_eq_zero`) and exact universal `(1 - α)^t`
     coherence damping `weightedLift_iter_refreshSource_offDiagPart` and
     `weightedLift_iter_lazyRefreshSource_offDiagPart` for **every** matrix `A`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder


variable {Ω : Type*} [DecidableEq Ω]

/-! ## 1. Diagonal (`diagPart`) and Off-Diagonal Coherence (`offDiagPart`) Superoperators -/

/-- Diagonal (classical population) projection superoperator on `Matrix Ω Ω ℂ`. -/
def diagPart (A : Matrix Ω Ω ℂ) : Matrix Ω Ω ℂ :=
  Matrix.of fun x y => if x = y then A x x else 0

/-- Off-diagonal (quantum coherence) projection superoperator on `Matrix Ω Ω ℂ`. -/
def offDiagPart (A : Matrix Ω Ω ℂ) : Matrix Ω Ω ℂ :=
  Matrix.of fun x y => if x = y then 0 else A x y

@[simp] theorem diagPart_apply (A : Matrix Ω Ω ℂ) (x y : Ω) :
    diagPart A x y = if x = y then A x x else 0 := rfl

@[simp] theorem offDiagPart_apply (A : Matrix Ω Ω ℂ) (x y : Ω) :
    offDiagPart A x y = if x = y then 0 else A x y := rfl

@[simp] theorem diagPart_apply_eq (A : Matrix Ω Ω ℂ) (x : Ω) :
    diagPart A x x = A x x := by
  simp [diagPart]

theorem diagPart_apply_ne (A : Matrix Ω Ω ℂ) {x y : Ω} (hxy : x ≠ y) :
    diagPart A x y = 0 := by
  simp [diagPart, hxy]

@[simp] theorem offDiagPart_apply_eq (A : Matrix Ω Ω ℂ) (x : Ω) :
    offDiagPart A x x = 0 := by
  simp [offDiagPart]

theorem offDiagPart_apply_ne (A : Matrix Ω Ω ℂ) {x y : Ω} (hxy : x ≠ y) :
    offDiagPart A x y = A x y := by
  simp [offDiagPart, hxy]

@[simp] theorem diagPart_zero : diagPart (0 : Matrix Ω Ω ℂ) = 0 := by
  ext x y
  simp [diagPart]

@[simp] theorem offDiagPart_zero : offDiagPart (0 : Matrix Ω Ω ℂ) = 0 := by
  ext x y
  simp [offDiagPart]

theorem diagPart_add (A B : Matrix Ω Ω ℂ) :
    diagPart (A + B) = diagPart A + diagPart B := by
  ext x y
  by_cases hxy : x = y <;> simp [diagPart, hxy]

theorem offDiagPart_add (A B : Matrix Ω Ω ℂ) :
    offDiagPart (A + B) = offDiagPart A + offDiagPart B := by
  ext x y
  by_cases hxy : x = y <;> simp [offDiagPart, hxy]

theorem diagPart_smul (c : ℂ) (A : Matrix Ω Ω ℂ) :
    diagPart (c • A) = c • diagPart A := by
  ext x y
  by_cases hxy : x = y <;> simp [diagPart, hxy]

theorem offDiagPart_smul (c : ℂ) (A : Matrix Ω Ω ℂ) :
    offDiagPart (c • A) = c • offDiagPart A := by
  ext x y
  by_cases hxy : x = y <;> simp [offDiagPart, hxy]

theorem diagPart_sub (A B : Matrix Ω Ω ℂ) :
    diagPart (A - B) = diagPart A - diagPart B := by
  ext x y
  by_cases hxy : x = y <;> simp [diagPart, hxy]

theorem offDiagPart_sub (A B : Matrix Ω Ω ℂ) :
    offDiagPart (A - B) = offDiagPart A - offDiagPart B := by
  ext x y
  by_cases hxy : x = y <;> simp [offDiagPart, hxy]

/-- Complementary decomposition `diagPart A + offDiagPart A = A`. -/
@[simp] theorem diagPart_add_offDiagPart (A : Matrix Ω Ω ℂ) :
    diagPart A + offDiagPart A = A := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [diagPart, offDiagPart]
  · simp [diagPart, offDiagPart, hxy]

/-- `offDiagPart A = A - diagPart A`. -/
theorem offDiagPart_eq_sub_diagPart (A : Matrix Ω Ω ℂ) :
    offDiagPart A = A - diagPart A := by
  rw [eq_sub_iff_add_eq', diagPart_add_offDiagPart]

/-- `diagPart A = A - offDiagPart A`. -/
theorem diagPart_eq_sub_offDiagPart (A : Matrix Ω Ω ℂ) :
    diagPart A = A - offDiagPart A := by
  rw [eq_sub_iff_add_eq, diagPart_add_offDiagPart]

/-- Idempotence of `diagPart`. -/
@[simp] theorem diagPart_idem (A : Matrix Ω Ω ℂ) :
    diagPart (diagPart A) = diagPart A := by
  ext x y
  by_cases hxy : x = y <;> simp [diagPart, hxy]

/-- Idempotence of `offDiagPart`. -/
@[simp] theorem offDiagPart_idem (A : Matrix Ω Ω ℂ) :
    offDiagPart (offDiagPart A) = offDiagPart A := by
  ext x y
  by_cases hxy : x = y <;> simp [offDiagPart, hxy]

/-- Orthogonality of projections: `diagPart (offDiagPart A) = 0`. -/
@[simp] theorem diagPart_offDiagPart (A : Matrix Ω Ω ℂ) :
    diagPart (offDiagPart A) = 0 := by
  ext x y
  by_cases hxy : x = y <;> simp [diagPart, offDiagPart, hxy]

/-- Orthogonality of projections: `offDiagPart (diagPart A) = 0`. -/
@[simp] theorem offDiagPart_diagPart (A : Matrix Ω Ω ℂ) :
    offDiagPart (diagPart A) = 0 := by
  ext x y
  by_cases hxy : x = y <;> simp [diagPart, offDiagPart, hxy]

/-- `diagPart` commutes with conjugate transpose (`†`). -/
theorem diagPart_conjTranspose (A : Matrix Ω Ω ℂ) :
    (diagPart A).conjTranspose = diagPart A.conjTranspose := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [diagPart]
  · have hyx : y ≠ x := Ne.symm hxy
    simp [diagPart, hxy, hyx]

/-- `offDiagPart` commutes with conjugate transpose (`†`). -/
theorem offDiagPart_conjTranspose (A : Matrix Ω Ω ℂ) :
    (offDiagPart A).conjTranspose = offDiagPart A.conjTranspose := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [offDiagPart]
  · have hyx : y ≠ x := Ne.symm hxy
    simp [offDiagPart, hxy, hyx]

/-- `diagPart` preserves Hermitian matrices. -/
theorem diagPart_isHermitian {A : Matrix Ω Ω ℂ} (hA : A.IsHermitian) :
    (diagPart A).IsHermitian := by
  rw [Matrix.IsHermitian, diagPart_conjTranspose, hA.eq]

/-- `offDiagPart` preserves Hermitian matrices. -/
theorem offDiagPart_isHermitian {A : Matrix Ω Ω ℂ} (hA : A.IsHermitian) :
    (offDiagPart A).IsHermitian := by
  rw [Matrix.IsHermitian, offDiagPart_conjTranspose, hA.eq]

variable [Fintype Ω]

/-- `diagPart` preserves matrix trace. -/
@[simp] theorem diagPart_trace (A : Matrix Ω Ω ℂ) :
    Matrix.trace (diagPart A) = Matrix.trace A := by
  simp [Matrix.trace, Matrix.diag_apply, diagPart]

/-- `offDiagPart A` is always trace-free. -/
@[simp] theorem offDiagPart_trace (A : Matrix Ω Ω ℂ) :
    Matrix.trace (offDiagPart A) = 0 := by
  simp [Matrix.trace, Matrix.diag_apply, offDiagPart]

/-- Hilbert–Schmidt orthogonality: `tr((diagPart A)ᴴ * offDiagPart B) = 0`. -/
@[simp] theorem trace_conjTranspose_diagPart_mul_offDiagPart (A B : Matrix Ω Ω ℂ) :
    Matrix.trace ((diagPart A).conjTranspose * offDiagPart B) = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, diagPart_apply, offDiagPart_apply]
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro y _
  by_cases hyx : y = x
  · subst hyx
    simp
  · simp [hyx]

/-- Hilbert–Schmidt orthogonality: `tr((offDiagPart A)ᴴ * diagPart B) = 0`. -/
@[simp] theorem trace_conjTranspose_offDiagPart_mul_diagPart (A B : Matrix Ω Ω ℂ) :
    Matrix.trace ((offDiagPart A).conjTranspose * diagPart B) = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, diagPart_apply, offDiagPart_apply]
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro y _
  by_cases hyx : y = x
  · subst hyx
    simp
  · simp [hyx]

/-- Orthogonal splitting of the Hilbert–Schmidt inner product `tr(Aᴴ * B)` into
diagonal and off-diagonal coherence parts. -/
theorem trace_conjTranspose_mul_eq_diagPart_add_offDiagPart (A B : Matrix Ω Ω ℂ) :
    Matrix.trace (A.conjTranspose * B) =
      Matrix.trace ((diagPart A).conjTranspose * diagPart B) +
        Matrix.trace ((offDiagPart A).conjTranspose * offDiagPart B) := by
  conv_lhs => rw [← diagPart_add_offDiagPart A, ← diagPart_add_offDiagPart B]
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    trace_conjTranspose_diagPart_mul_offDiagPart,
    trace_conjTranspose_offDiagPart_mul_diagPart, add_zero, zero_add]

/-- Pythagorean Frobenius norm identity:
`‖A‖_F^2 = ‖diagPart A‖_F^2 + ‖offDiagPart A‖_F^2`. -/
theorem frobNormSq_eq_diagPart_add_offDiagPart (A : Matrix Ω Ω ℂ) :
    (Matrix.trace (A.conjTranspose * A)).re =
      (Matrix.trace ((diagPart A).conjTranspose * diagPart A)).re +
        (Matrix.trace ((offDiagPart A).conjTranspose * offDiagPart A)).re := by
  rw [trace_conjTranspose_mul_eq_diagPart_add_offDiagPart A A, Complex.add_re]

/-! ## 2. Exact Diagonal/Coherence Decoupling under `weightedLift`, Iterates, `cesaroLift`, and `stationaryProjector` -/

/-- `stationaryProjector π` annihilates the off-diagonal coherence part `offDiagPart A`. -/
@[simp] theorem stationaryProjector_offDiagPart {S : CouplingSource Ω}
    (π : StationaryLaw S) (A : Matrix Ω Ω ℂ) :
    stationaryProjector π (offDiagPart A) = 0 := by
  dsimp [stationaryProjector]
  rw [offDiagPart_trace, zero_smul]

/-- `stationaryProjector π` depends only on the diagonal part `diagPart A`. -/
@[simp] theorem stationaryProjector_diagPart {S : CouplingSource Ω}
    (π : StationaryLaw S) (A : Matrix Ω Ω ℂ) :
    stationaryProjector π (diagPart A) = stationaryProjector π A := by
  dsimp [stationaryProjector]
  rw [diagPart_trace]

/-- By the diagonal absorption axiom `S.absorbing`, the diagonal entries of
`weightedLift S π (offDiagPart A)` vanish identically. -/
@[simp] theorem weightedLift_offDiagPart_diag_eq_zero
    (S : CouplingSource Ω) (π : StationaryLaw S) (A : Matrix Ω Ω ℂ) (x : Ω) :
    weightedLift S π (offDiagPart A) x x = 0 := by
  rw [weightedLift_diagonal]
  simp

/-- Every iterate `(weightedLift S π)^[t]` keeps the diagonal entries of `offDiagPart A`
equal to zero. -/
@[simp] theorem weightedLift_iter_offDiagPart_diag_eq_zero
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) (x : Ω) :
    ((weightedLift S π)^[t]) (offDiagPart A) x x = 0 := by
  rw [weightedLift_iter_diagonal]
  simp

/-- `diagPart` of `weightedLift S π (offDiagPart A)` is `0`. -/
@[simp] theorem diagPart_weightedLift_offDiagPart_eq_zero
    (S : CouplingSource Ω) (π : StationaryLaw S) (A : Matrix Ω Ω ℂ) :
    diagPart (weightedLift S π (offDiagPart A)) = 0 := by
  ext x y
  simp [diagPart]

/-- The off-diagonal coherence subspace is invariant under `weightedLift S π`:
`offDiagPart (weightedLift S π (offDiagPart A)) = weightedLift S π (offDiagPart A)`. -/
@[simp] theorem offDiagPart_weightedLift_offDiagPart
    (S : CouplingSource Ω) (π : StationaryLaw S) (A : Matrix Ω Ω ℂ) :
    offDiagPart (weightedLift S π (offDiagPart A)) =
      weightedLift S π (offDiagPart A) := by
  rw [offDiagPart_eq_sub_diagPart, diagPart_weightedLift_offDiagPart_eq_zero, sub_zero]

/-- The diagonal part of `weightedLift S π A` depends purely on `diagPart A`:
`diagPart (weightedLift S π A) = diagPart (weightedLift S π (diagPart A))`. -/
theorem diagPart_weightedLift_eq_diagPart_weightedLift_diagPart
    (S : CouplingSource Ω) (π : StationaryLaw S) (A : Matrix Ω Ω ℂ) :
    diagPart (weightedLift S π A) = diagPart (weightedLift S π (diagPart A)) := by
  conv_lhs => rw [← diagPart_add_offDiagPart A]
  rw [weightedLift_add, diagPart_add,
    diagPart_weightedLift_offDiagPart_eq_zero, add_zero]

/-- `diagPart` of `(weightedLift S π)^[t] (offDiagPart A)` is `0` at every step `t : ℕ`. -/
@[simp] theorem diagPart_weightedLift_iter_offDiagPart_eq_zero
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    diagPart (((weightedLift S π)^[t]) (offDiagPart A)) = 0 := by
  ext x y
  simp [diagPart]

/-- The off-diagonal coherence subspace is invariant under every iterate `(weightedLift S π)^[t]`. -/
@[simp] theorem offDiagPart_weightedLift_iter_offDiagPart
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    offDiagPart (((weightedLift S π)^[t]) (offDiagPart A)) =
      ((weightedLift S π)^[t]) (offDiagPart A) := by
  rw [offDiagPart_eq_sub_diagPart, diagPart_weightedLift_iter_offDiagPart_eq_zero, sub_zero]

/-- At every step `t : ℕ`, the diagonal evolution `diagPart (((weightedLift S π)^[t]) A)`
depends solely on `diagPart A` (completely decoupled from initial quantum coherences `offDiagPart A`). -/
theorem diagPart_weightedLift_iter_eq_diagPart_weightedLift_iter_diagPart
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    diagPart (((weightedLift S π)^[t]) A) =
      diagPart (((weightedLift S π)^[t]) (diagPart A)) := by
  have hsplit :
      ((weightedLift S π)^[t]) A =
        ((weightedLift S π)^[t]) (diagPart A) +
          ((weightedLift S π)^[t]) (offDiagPart A) := by
    conv_lhs => rw [← diagPart_add_offDiagPart A]
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, weightedLift_add]
  rw [hsplit, diagPart_add, diagPart_weightedLift_iter_offDiagPart_eq_zero, add_zero]

/-- `diagPart` of `cesaroLift S π t (offDiagPart A)` is `0`. -/
@[simp] theorem diagPart_cesaroLift_offDiagPart_eq_zero
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    diagPart (cesaroLift S π t (offDiagPart A)) = 0 := by
  ext x y
  simp [diagPart, cesaroLift, Matrix.sum_apply]

/-- The off-diagonal coherence subspace is invariant under `cesaroLift S π t`. -/
@[simp] theorem offDiagPart_cesaroLift_offDiagPart
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    offDiagPart (cesaroLift S π t (offDiagPart A)) =
      cesaroLift S π t (offDiagPart A) := by
  rw [offDiagPart_eq_sub_diagPart, diagPart_cesaroLift_offDiagPart_eq_zero, sub_zero]

/-- The diagonal part of `cesaroLift S π t A` depends solely on `diagPart A`. -/
theorem diagPart_cesaroLift_eq_diagPart_cesaroLift_diagPart
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    diagPart (cesaroLift S π t A) = diagPart (cesaroLift S π t (diagPart A)) := by
  conv_lhs => rw [← diagPart_add_offDiagPart A]
  rw [cesaroLift_add, diagPart_add, diagPart_cesaroLift_offDiagPart_eq_zero, add_zero]

/-- $t$-step Pythagorean Frobenius norm decomposition for `(weightedLift S π)^[t] A`,
using `diagPart (((weightedLift S π)^[t]) A) = diagPart (((weightedLift S π)^[t]) (diagPart A))`. -/
theorem weightedLift_iter_frobNormSq_pythagorean
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    (Matrix.trace ((((weightedLift S π)^[t]) A).conjTranspose * ((weightedLift S π)^[t]) A)).re =
      (Matrix.trace
        ((diagPart (((weightedLift S π)^[t]) (diagPart A))).conjTranspose *
          diagPart (((weightedLift S π)^[t]) (diagPart A)))).re +
        (Matrix.trace
          ((offDiagPart (((weightedLift S π)^[t]) A)).conjTranspose *
            offDiagPart (((weightedLift S π)^[t]) A))).re := by
  rw [frobNormSq_eq_diagPart_add_offDiagPart (((weightedLift S π)^[t]) A),
    diagPart_weightedLift_iter_eq_diagPart_weightedLift_iter_diagPart]

/-- `coalescingSource` annihilates every off-diagonal coherence operator `offDiagPart A`
in a single step (`weightedLift = stationaryProjector` vanishes on `offDiagPart A`). -/
@[simp] theorem weightedLift_coalescingSource_offDiagPart_eq_zero
    (π_prob : Ω → ℝ) (hpos : ∀ x : Ω, 0 < π_prob x) (hsum : ∑ x : Ω, π_prob x = 1)
    (A : Matrix Ω Ω ℂ) :
    weightedLift (coalescingSource π_prob hpos hsum) (coalescingLaw π_prob hpos hsum)
        (offDiagPart A) = 0 := by
  rw [weightedLift_coalescingSource_eq_stationaryProjector, stationaryProjector_offDiagPart]

/-- Under `refreshSource S π α hα0 hα1`, the rank-1 reset term vanishes on `offDiagPart A`,
so `weightedLift` acts by exact `(1 - α)` damping of `weightedLift S π (offDiagPart A)`. -/
theorem weightedLift_refreshSource_offDiagPart
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (A : Matrix Ω Ω ℂ) :
    weightedLift (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1) (offDiagPart A) =
      ((1 - α : ℝ) : ℂ) • weightedLift S π (offDiagPart A) := by
  rw [weightedLift_refreshSource_eq_stationaryProjector,
    stationaryProjector_offDiagPart, smul_zero, add_zero]

/-- Universal $t$-step coherence damping for `refreshSource S π α hα0 hα1`:
for **every** operator `A : Matrix Ω Ω ℂ` and every `t : ℕ`,
`((weightedLift (refreshSource ...) ...)^[t]) (offDiagPart A) = (1 - α)^t • ((weightedLift S π)^[t]) (offDiagPart A)`. -/
theorem weightedLift_iter_refreshSource_offDiagPart
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    ((weightedLift (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1))^[t]) (offDiagPart A) =
      (((1 - α) ^ t : ℝ) : ℂ) • ((weightedLift S π)^[t]) (offDiagPart A) := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (weightedLift S π) t,
      ih, weightedLift_smul,
      ← offDiagPart_weightedLift_iter_offDiagPart S π t A,
      weightedLift_refreshSource_offDiagPart,
      offDiagPart_weightedLift_iter_offDiagPart S π t A,
      smul_smul, ← Complex.ofReal_mul, ← pow_succ]

/-- Exact $t$-step squared Frobenius norm scaling of `offDiagPart A` under `refreshSource`:
equals `(1 - α) ^ (2 * t)` times the squared Frobenius norm under `S`. -/
theorem refreshSource_offDiagPart_frobNormSq_eq
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    let S_ref := refreshSource S π α hα0 hα1
    let π_ref := refreshLaw S π α hα0 hα1
    (Matrix.trace
      ((((weightedLift S_ref π_ref)^[t]) (offDiagPart A)).conjTranspose *
        ((weightedLift S_ref π_ref)^[t]) (offDiagPart A))).re =
      (1 - α) ^ (2 * t) *
        (Matrix.trace
          ((((weightedLift S π)^[t]) (offDiagPart A)).conjTranspose *
            ((weightedLift S π)^[t]) (offDiagPart A))).re := by
  dsimp only
  rw [weightedLift_iter_refreshSource_offDiagPart]
  set B := ((weightedLift S π)^[t]) (offDiagPart A)
  have hsmul :
      ((((1 - α) ^ t : ℝ) : ℂ) • B).conjTranspose * ((((1 - α) ^ t : ℝ) : ℂ) • B) =
        (((1 - α) ^ (2 * t) : ℝ) : ℂ) • (B.conjTranspose * B) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      ← sq, ← pow_mul, mul_comm t 2]
  rw [hsmul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- One-step action of `lazyRefreshSource` on `offDiagPart A`:
the `stationaryProjector` reset term vanishes identically. -/
theorem weightedLift_lazyRefreshSource_offDiagPart
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1) (A : Matrix Ω Ω ℂ) :
    weightedLift (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1)
        (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1) (offDiagPart A) =
      ((1 - α_ref : ℝ) : ℂ) • ((α_lazy : ℂ) • offDiagPart A) +
        ((1 - α_ref : ℝ) : ℂ) • (((1 - α_lazy : ℝ) : ℂ) • weightedLift S π (offDiagPart A)) := by
  rw [weightedLift_lazyRefreshSource, stationaryProjector_offDiagPart, smul_zero, add_zero]

/-- Universal $t$-step coherence damping for `lazyRefreshSource`:
scales the $t$-step trajectory of `lazySource` on `offDiagPart A` by `(1 - α_ref)^t`. -/
theorem weightedLift_iter_lazyRefreshSource_offDiagPart
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    ((weightedLift (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1)
        (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1))^[t]) (offDiagPart A) =
      (((1 - α_ref) ^ t : ℝ) : ℂ) •
        ((weightedLift
          (lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0))
          (lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π))^[t])
          (offDiagPart A) :=
  weightedLift_iter_refreshSource_offDiagPart
    (lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0))
    (lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π)
    α_ref hr0 hr1 t A

/-- Master synthesis theorem for `diagPart`, `offDiagPart`, Pythagorean Frobenius splitting,
diagonal/coherence channel decoupling, and universal `(1 - α)^t` coherence damping. -/
theorem general_quantum_coherence_and_diagonal_decoupling_synthesis
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ) (A B : Matrix Ω Ω ℂ) :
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
       (((1 - α) ^ t : ℝ) : ℂ) • ((weightedLift S π)^[t]) (offDiagPart A)) :=
  ⟨⟨diagPart_add_offDiagPart A,
    diagPart_idem A,
    offDiagPart_idem A,
    diagPart_offDiagPart A,
    offDiagPart_diagPart A,
    diagPart_trace A,
    offDiagPart_trace A⟩,
   ⟨trace_conjTranspose_mul_eq_diagPart_add_offDiagPart A B,
    frobNormSq_eq_diagPart_add_offDiagPart A⟩,
   ⟨stationaryProjector_offDiagPart π A,
    stationaryProjector_diagPart π A,
    diagPart_weightedLift_iter_offDiagPart_eq_zero S π t A,
    offDiagPart_weightedLift_iter_offDiagPart S π t A,
    diagPart_weightedLift_iter_eq_diagPart_weightedLift_iter_diagPart S π t A,
    diagPart_cesaroLift_offDiagPart_eq_zero S π t A,
    diagPart_cesaroLift_eq_diagPart_cesaroLift_diagPart S π t A⟩,
   ⟨weightedLift_coalescingSource_offDiagPart_eq_zero π.prob π.positive π.normalized A,
    weightedLift_iter_refreshSource_offDiagPart S π α hα0 hα1 t A⟩⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumCoherenceDecayAndSpectralProjector

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (diagPart
   offDiagPart
   diagPart_apply
   offDiagPart_apply
   diagPart_apply_eq
   diagPart_apply_ne
   offDiagPart_apply_eq
   offDiagPart_apply_ne
   diagPart_zero
   offDiagPart_zero
   diagPart_add
   offDiagPart_add
   diagPart_smul
   offDiagPart_smul
   diagPart_sub
   offDiagPart_sub
   diagPart_add_offDiagPart
   offDiagPart_eq_sub_diagPart
   diagPart_eq_sub_offDiagPart
   diagPart_idem
   offDiagPart_idem
   diagPart_offDiagPart
   offDiagPart_diagPart
   diagPart_conjTranspose
   offDiagPart_conjTranspose
   diagPart_isHermitian
   offDiagPart_isHermitian
   diagPart_trace
   offDiagPart_trace
   trace_conjTranspose_diagPart_mul_offDiagPart
   trace_conjTranspose_offDiagPart_mul_diagPart
   trace_conjTranspose_mul_eq_diagPart_add_offDiagPart
   frobNormSq_eq_diagPart_add_offDiagPart
   stationaryProjector_offDiagPart
   stationaryProjector_diagPart
   weightedLift_offDiagPart_diag_eq_zero
   weightedLift_iter_offDiagPart_diag_eq_zero
   diagPart_weightedLift_offDiagPart_eq_zero
   offDiagPart_weightedLift_offDiagPart
   diagPart_weightedLift_eq_diagPart_weightedLift_diagPart
   diagPart_weightedLift_iter_offDiagPart_eq_zero
   offDiagPart_weightedLift_iter_offDiagPart
   diagPart_weightedLift_iter_eq_diagPart_weightedLift_iter_diagPart
   diagPart_cesaroLift_offDiagPart_eq_zero
   offDiagPart_cesaroLift_offDiagPart
   diagPart_cesaroLift_eq_diagPart_cesaroLift_diagPart
   weightedLift_iter_frobNormSq_pythagorean
   weightedLift_coalescingSource_offDiagPart_eq_zero
   weightedLift_refreshSource_offDiagPart
   weightedLift_iter_refreshSource_offDiagPart
   refreshSource_offDiagPart_frobNormSq_eq
   weightedLift_lazyRefreshSource_offDiagPart
   weightedLift_iter_lazyRefreshSource_offDiagPart
   general_quantum_coherence_and_diagonal_decoupling_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumCoherenceDecayAndSpectralProjector

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (diagPart
   offDiagPart
   diagPart_apply
   offDiagPart_apply
   diagPart_apply_eq
   diagPart_apply_ne
   offDiagPart_apply_eq
   offDiagPart_apply_ne
   diagPart_zero
   offDiagPart_zero
   diagPart_add
   offDiagPart_add
   diagPart_smul
   offDiagPart_smul
   diagPart_sub
   offDiagPart_sub
   diagPart_add_offDiagPart
   offDiagPart_eq_sub_diagPart
   diagPart_eq_sub_offDiagPart
   diagPart_idem
   offDiagPart_idem
   diagPart_offDiagPart
   offDiagPart_diagPart
   diagPart_conjTranspose
   offDiagPart_conjTranspose
   diagPart_isHermitian
   offDiagPart_isHermitian
   diagPart_trace
   offDiagPart_trace
   trace_conjTranspose_diagPart_mul_offDiagPart
   trace_conjTranspose_offDiagPart_mul_diagPart
   trace_conjTranspose_mul_eq_diagPart_add_offDiagPart
   frobNormSq_eq_diagPart_add_offDiagPart
   stationaryProjector_offDiagPart
   stationaryProjector_diagPart
   weightedLift_offDiagPart_diag_eq_zero
   weightedLift_iter_offDiagPart_diag_eq_zero
   diagPart_weightedLift_offDiagPart_eq_zero
   offDiagPart_weightedLift_offDiagPart
   diagPart_weightedLift_eq_diagPart_weightedLift_diagPart
   diagPart_weightedLift_iter_offDiagPart_eq_zero
   offDiagPart_weightedLift_iter_offDiagPart
   diagPart_weightedLift_iter_eq_diagPart_weightedLift_iter_diagPart
   diagPart_cesaroLift_offDiagPart_eq_zero
   offDiagPart_cesaroLift_offDiagPart
   diagPart_cesaroLift_eq_diagPart_cesaroLift_diagPart
   weightedLift_iter_frobNormSq_pythagorean
   weightedLift_coalescingSource_offDiagPart_eq_zero
   weightedLift_refreshSource_offDiagPart
   weightedLift_iter_refreshSource_offDiagPart
   refreshSource_offDiagPart_frobNormSq_eq
   weightedLift_lazyRefreshSource_offDiagPart
   weightedLift_iter_lazyRefreshSource_offDiagPart
   general_quantum_coherence_and_diagonal_decoupling_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
