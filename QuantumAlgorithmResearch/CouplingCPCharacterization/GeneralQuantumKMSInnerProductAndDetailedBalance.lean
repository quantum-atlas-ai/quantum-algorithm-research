import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleEvenPowerPositivityAndDirichlet
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumCoherenceDecayAndSpectralProjector
set_option backward.isDefEq.respectTransparency false
/-!
# Stationary KMS-weighted diagonal inner product, quantum–classical observable intertwining, and quantum diagonal Dirichlet energy

This module bridges the Schrödinger-picture quantum channel `weightedLift S π` on
`Matrix Ω Ω ℂ` with the classical $L^2(\pi)$ Hilbert space and multi-step Dirichlet energy
calculus via the stationary-relative diagonal observable extraction `realDiag` and
$\pi$-weighted diagonal observable embedding `diagObservable`:
1. **Diagonal Observable Algebra & Stationary KMS-Weighted Diagonal Inner Product**:
   - Defines `diagObservable π_prob f = Matrix.diagonal (fun x => (π_prob x : ℂ) * (f x : ℂ))`
     and the $\pi$-relative real diagonal extraction `realDiag π_prob A x = (A x x).re / π_prob x`.
   - Defines the stationary KMS-weighted diagonal inner product
     `kmsDiagInner π_prob A B = stationaryInner π_prob (realDiag π_prob A) (realDiag π_prob B)`.
   - Proves exact retraction `realDiag_diagObservable`, projection invariance `realDiag_diagPart`,
     coherence annihilation `realDiag_offDiagPart`, trace preservation
     `stationaryExpectation_realDiag`, and orthogonality of `offDiagPart` under `kmsDiagInner`.
2. **Exact Quantum–Classical Intertwining of `weightedLift`, Iterates, and `cesaroLift`**:
   - Proves `weightedLift_diagObservable`, `weightedLift_iter_diagObservable`,
     `realDiag_weightedLift`, `realDiag_weightedLift_iter`, and `realDiag_cesaroLift`
     for every coupling `S : CouplingSource Ω` and stationary law `π : StationaryLaw S`.
3. **Quantum KMS Diagonal Self-Adjointness, Even-Power Positivity & Quantum Diagonal Dirichlet Energy**:
   - Under `S.DetailedBalanced π.prob`, proves `kmsDiagInner` self-adjointness of
     `weightedLift S π`, `(weightedLift S π)^[t]`, and `cesaroLift S π t`, together with
     even-power positivity `0 ≤ kmsDiagInner π.prob A (((weightedLift S π)^[2 * t]) A)`.
   - Defines `quantumDiagDirichletEnergy S π_prob t A` and establishes its `kmsDiagInner`
     representation, $2t$-step variance-drop identity, non-negativity, monotonicity, and
     quantitative `refreshSource` lower bound.
4. **Master Synthesis**:
   - Packages the main results into `general_quantum_kms_inner_product_and_detailed_balance_synthesis`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder


variable {Ω : Type*}

/-! ## 1. Diagonal Observable Algebra & Stationary KMS-Weighted Diagonal Inner Product -/

/-- Stationary-weighted diagonal observable embedding
`diagObservable π_prob f = Matrix.diagonal (fun x => (π_prob x : ℂ) * (f x : ℂ))`. -/
def diagObservable [DecidableEq Ω] (π_prob : Ω → ℝ) (f : Ω → ℝ) : Matrix Ω Ω ℂ :=
  Matrix.diagonal (fun x => (π_prob x : ℂ) * (f x : ℂ))

/-- Stationary-relative real diagonal extraction
`realDiag π_prob A x = (A x x).re / π_prob x`. -/
noncomputable def realDiag (π_prob : Ω → ℝ) (A : Matrix Ω Ω ℂ) (x : Ω) : ℝ :=
  (A x x).re / π_prob x

/-- Stationary KMS-weighted diagonal inner product on `Matrix Ω Ω ℂ`:
`kmsDiagInner π_prob A B = stationaryInner π_prob (realDiag π_prob A) (realDiag π_prob B)`. -/
noncomputable def kmsDiagInner [Fintype Ω] (π_prob : Ω → ℝ) (A B : Matrix Ω Ω ℂ) : ℝ :=
  stationaryInner π_prob (realDiag π_prob A) (realDiag π_prob B)

variable [DecidableEq Ω]

@[simp] theorem diagObservable_apply_eq (π_prob : Ω → ℝ) (f : Ω → ℝ) (x : Ω) :
    diagObservable π_prob f x x = (π_prob x : ℂ) * (f x : ℂ) := by
  simp [diagObservable]

theorem diagObservable_apply_ne (π_prob : Ω → ℝ) (f : Ω → ℝ) {x y : Ω} (hxy : x ≠ y) :
    diagObservable π_prob f x y = 0 := by
  simp [diagObservable, hxy]

/-- `diagPart` fixes `diagObservable π_prob f`. -/
@[simp] theorem diagPart_diagObservable (π_prob : Ω → ℝ) (f : Ω → ℝ) :
    diagPart (diagObservable π_prob f) = diagObservable π_prob f := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [diagPart, diagObservable]
  · simp [diagPart, diagObservable, hxy]

/-- `offDiagPart` annihilates `diagObservable π_prob f`. -/
@[simp] theorem offDiagPart_diagObservable (π_prob : Ω → ℝ) (f : Ω → ℝ) :
    offDiagPart (diagObservable π_prob f) = 0 := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [offDiagPart]
  · simp [offDiagPart, diagObservable, hxy]

/-- Linearity of `diagObservable` under observable addition. -/
theorem diagObservable_add (π_prob : Ω → ℝ) (f g : Ω → ℝ) :
    diagObservable π_prob (fun x => f x + g x) =
      diagObservable π_prob f + diagObservable π_prob g := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [diagObservable]
    ring
  · simp [diagObservable, hxy]

/-- Linearity of `diagObservable` under real scalar multiplication. -/
theorem diagObservable_smul (π_prob : Ω → ℝ) (c : ℝ) (f : Ω → ℝ) :
    diagObservable π_prob (fun x => c * f x) =
      (c : ℂ) • diagObservable π_prob f := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [diagObservable]
    ring
  · simp [diagObservable, hxy]

/-- `realDiag π_prob` is a left inverse to `diagObservable π_prob` whenever `π_prob` is
strictly positive. -/
@[simp] theorem realDiag_diagObservable {π_prob : Ω → ℝ}
    (hpos : ∀ x : Ω, 0 < π_prob x) (f : Ω → ℝ) :
    realDiag π_prob (diagObservable π_prob f) = f := by
  ext x
  dsimp [realDiag, diagObservable]
  rw [Matrix.diagonal_apply_eq]
  have hx : π_prob x ≠ 0 := ne_of_gt (hpos x)
  have hre : ((π_prob x : ℂ) * (f x : ℂ)).re = π_prob x * f x := by
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre, mul_div_cancel_left₀ (f x) hx]

/-- `realDiag` depends only on the diagonal part `diagPart A`. -/
@[simp] theorem realDiag_diagPart (π_prob : Ω → ℝ) (A : Matrix Ω Ω ℂ) :
    realDiag π_prob (diagPart A) = realDiag π_prob A := by
  ext x
  simp [realDiag, diagPart]

/-- `realDiag` vanishes on the off-diagonal coherence part `offDiagPart A`. -/
@[simp] theorem realDiag_offDiagPart (π_prob : Ω → ℝ) (A : Matrix Ω Ω ℂ) :
    realDiag π_prob (offDiagPart A) = 0 := by
  ext x
  simp [realDiag, offDiagPart]

variable [Fintype Ω]

/-- Embedding a constant function `fun _ => c` via `diagObservable π.prob` yields
`(c : ℂ) • diagonalTarget π`. -/
theorem diagObservable_const {S : CouplingSource Ω} (π : StationaryLaw S) (c : ℝ) :
    diagObservable π.prob (fun _ => c) = (c : ℂ) • diagonalTarget π := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [diagObservable, diagonalTarget]
    ring
  · simp [diagObservable, diagonalTarget, hxy]

omit [DecidableEq Ω] in
/-- The stationary expectation of `realDiag π_prob A` equals `(Matrix.trace A).re`
whenever `π_prob` is strictly positive. -/
theorem stationaryExpectation_realDiag {π_prob : Ω → ℝ}
    (hpos : ∀ x : Ω, 0 < π_prob x) (A : Matrix Ω Ω ℂ) :
    stationaryExpectation π_prob (realDiag π_prob A) = (Matrix.trace A).re := by
  dsimp [stationaryExpectation, realDiag, Matrix.trace]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  have hx : π_prob x ≠ 0 := ne_of_gt (hpos x)
  exact mul_div_cancel₀ (A x x).re hx

omit [DecidableEq Ω] in
/-- Symmetry of `kmsDiagInner`. -/
theorem kmsDiagInner_comm (π_prob : Ω → ℝ) (A B : Matrix Ω Ω ℂ) :
    kmsDiagInner π_prob A B = kmsDiagInner π_prob B A :=
  stationaryInner_comm π_prob (realDiag π_prob A) (realDiag π_prob B)

omit [DecidableEq Ω] in
/-- Non-negativity of `kmsDiagInner π_prob A A` for non-negative weights `0 ≤ π_prob`. -/
theorem kmsDiagInner_self_nonneg {π_prob : Ω → ℝ}
    (hpos : ∀ x : Ω, 0 ≤ π_prob x) (A : Matrix Ω Ω ℂ) :
    0 ≤ kmsDiagInner π_prob A A :=
  stationaryInner_self_nonneg hpos (realDiag π_prob A)

/-- On embedded classical observables `diagObservable π_prob f` and `diagObservable π_prob g`,
`kmsDiagInner` coincides with `stationaryInner π_prob f g`. -/
@[simp] theorem kmsDiagInner_diagObservable {π_prob : Ω → ℝ}
    (hpos : ∀ x : Ω, 0 < π_prob x) (f g : Ω → ℝ) :
    kmsDiagInner π_prob (diagObservable π_prob f) (diagObservable π_prob g) =
      stationaryInner π_prob f g := by
  unfold kmsDiagInner
  rw [realDiag_diagObservable hpos f, realDiag_diagObservable hpos g]

@[simp] theorem kmsDiagInner_diagPart_left (π_prob : Ω → ℝ) (A B : Matrix Ω Ω ℂ) :
    kmsDiagInner π_prob (diagPart A) B = kmsDiagInner π_prob A B := by
  unfold kmsDiagInner
  rw [realDiag_diagPart]

@[simp] theorem kmsDiagInner_diagPart_right (π_prob : Ω → ℝ) (A B : Matrix Ω Ω ℂ) :
    kmsDiagInner π_prob A (diagPart B) = kmsDiagInner π_prob A B := by
  unfold kmsDiagInner
  rw [realDiag_diagPart]

@[simp] theorem kmsDiagInner_offDiagPart_left (π_prob : Ω → ℝ) (A B : Matrix Ω Ω ℂ) :
    kmsDiagInner π_prob (offDiagPart A) B = 0 := by
  unfold kmsDiagInner
  rw [realDiag_offDiagPart]
  simp [stationaryInner]

@[simp] theorem kmsDiagInner_offDiagPart_right (π_prob : Ω → ℝ) (A B : Matrix Ω Ω ℂ) :
    kmsDiagInner π_prob A (offDiagPart B) = 0 := by
  unfold kmsDiagInner
  rw [realDiag_offDiagPart]
  simp [stationaryInner]

/-! ## 2. Exact Quantum–Classical Intertwining of `weightedLift`, Iterates, and `cesaroLift` -/

/-- Exact $t$-step intertwining of `diagPart ∘ (weightedLift S π)^[t]` with `iterKernelAct S t`
on `diagObservable π.prob f`. -/
theorem weightedLift_iter_diagObservable
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (f : Ω → ℝ) :
    diagPart (((weightedLift S π)^[t]) (diagObservable π.prob f)) =
      diagObservable π.prob (iterKernelAct S t f) := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    rw [diagPart_apply_eq, diagObservable_apply_eq]
    exact weightedLift_iter_diagonal_classical_observable S π t f x
  · rw [diagPart_apply_ne _ hxy, diagObservable_apply_ne _ _ hxy]

/-- Exact 1-step intertwining of `diagPart ∘ weightedLift S π` with `kernelAct S`
on `diagObservable π.prob f`. -/
theorem weightedLift_diagObservable
    (S : CouplingSource Ω) (π : StationaryLaw S) (f : Ω → ℝ) :
    diagPart (weightedLift S π (diagObservable π.prob f)) =
      diagObservable π.prob (kernelAct S f) := by
  have h1 := weightedLift_iter_diagObservable S π 1 f
  have hfun : iterKernelAct S 1 f = kernelAct S f := by
    ext x
    exact iterKernelAct_one S f x
  simpa only [Function.iterate_one, hfun] using h1

/-- Exact $t$-step intertwining of `realDiag π.prob` with `(weightedLift S π)^[t]` and
`iterKernelAct S t` for any operator `A : Matrix Ω Ω ℂ`. -/
theorem realDiag_weightedLift_iter
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    realDiag π.prob (((weightedLift S π)^[t]) A) =
      iterKernelAct S t (realDiag π.prob A) := by
  ext x
  dsimp [realDiag, iterKernelAct]
  rw [weightedLift_iter_diagonal S π t A x, Complex.re_sum]
  have hsum :
      (∑ a : Ω, (((π.prob x : ℂ) / (π.prob a : ℂ) * (iterKernel S t a x : ℂ) * A a a)).re) =
        π.prob x * ∑ a : Ω, iterKernel S t a x * ((A a a).re / π.prob a) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have hcoeff :
        ((π.prob x : ℂ) / (π.prob a : ℂ) * (iterKernel S t a x : ℂ)) =
          ((π.prob x / π.prob a * iterKernel S t a x : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcoeff, Complex.re_ofReal_mul]
    ring
  have hx : π.prob x ≠ 0 := ne_of_gt (π.positive x)
  rw [hsum, mul_div_cancel_left₀ _ hx]

/-- Exact 1-step intertwining of `realDiag π.prob` with `weightedLift S π` and `kernelAct S`
for any operator `A : Matrix Ω Ω ℂ`. -/
theorem realDiag_weightedLift
    (S : CouplingSource Ω) (π : StationaryLaw S) (A : Matrix Ω Ω ℂ) :
    realDiag π.prob (weightedLift S π A) =
      kernelAct S (realDiag π.prob A) := by
  ext x
  have h1 := congr_fun (realDiag_weightedLift_iter S π 1 A) x
  simpa only [Function.iterate_one, iterKernelAct_one] using h1

/-- Exact intertwining of `realDiag π.prob` with `cesaroLift S π t` and `cesaroKernelAct S t`
for any operator `A : Matrix Ω Ω ℂ`. -/
theorem realDiag_cesaroLift
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    realDiag π.prob (cesaroLift S π t A) =
      cesaroKernelAct S t (realDiag π.prob A) := by
  ext x
  have hfun (s : ℕ) :
      (((weightedLift S π)^[s]) A x x).re / π.prob x =
        iterKernelAct S s (realDiag π.prob A) x :=
    congr_fun (realDiag_weightedLift_iter S π s A) x
  dsimp [realDiag, cesaroLift, cesaroKernelAct]
  simp only [Matrix.sum_apply, Complex.re_ofReal_mul, Complex.re_sum]
  rw [mul_div_assoc, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  exact hfun s

/-! ## 3. Quantum KMS Diagonal Self-Adjointness, Even-Power Positivity & Quantum Diagonal Dirichlet Energy -/

/-- Under `S.DetailedBalanced π.prob`, `weightedLift S π` is self-adjoint with respect to
`kmsDiagInner π.prob`. -/
theorem kmsDiagInner_weightedLift_selfAdjoint
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (A B : Matrix Ω Ω ℂ) :
    kmsDiagInner π.prob A (weightedLift S π B) =
      kmsDiagInner π.prob (weightedLift S π A) B := by
  unfold kmsDiagInner
  rw [realDiag_weightedLift S π B, realDiag_weightedLift S π A]
  exact stationaryInner_kernelAct_selfAdjoint S π.prob hDB
    (realDiag π.prob A) (realDiag π.prob B)

/-- Under `S.DetailedBalanced π.prob`, every iterate `(weightedLift S π)^[t]` is self-adjoint
with respect to `kmsDiagInner π.prob`. -/
theorem kmsDiagInner_weightedLift_iter_selfAdjoint
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (t : ℕ) (A B : Matrix Ω Ω ℂ) :
    kmsDiagInner π.prob A (((weightedLift S π)^[t]) B) =
      kmsDiagInner π.prob (((weightedLift S π)^[t]) A) B := by
  unfold kmsDiagInner
  rw [realDiag_weightedLift_iter S π t B, realDiag_weightedLift_iter S π t A]
  exact stationaryInner_iterKernelAct_selfAdjoint S π.prob hDB t
    (realDiag π.prob A) (realDiag π.prob B)

/-- Under `S.DetailedBalanced π.prob`, `cesaroLift S π t` is self-adjoint with respect to
`kmsDiagInner π.prob`. -/
theorem kmsDiagInner_cesaroLift_selfAdjoint
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (t : ℕ) (A B : Matrix Ω Ω ℂ) :
    kmsDiagInner π.prob A (cesaroLift S π t B) =
      kmsDiagInner π.prob (cesaroLift S π t A) B := by
  unfold kmsDiagInner
  rw [realDiag_cesaroLift S π t B, realDiag_cesaroLift S π t A]
  exact stationaryInner_cesaroKernelAct_selfAdjoint S π.prob hDB t
    (realDiag π.prob A) (realDiag π.prob B)

/-- Under `S.DetailedBalanced π.prob`, every even iterate `(weightedLift S π)^[2 * t]` has
non-negative `kmsDiagInner` quadratic form:
`0 ≤ kmsDiagInner π.prob A (((weightedLift S π)^[2 * t]) A)`. -/
theorem kmsDiagInner_weightedLift_iter_two_mul_nonneg
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    0 ≤ kmsDiagInner π.prob A (((weightedLift S π)^[2 * t]) A) := by
  unfold kmsDiagInner
  rw [realDiag_weightedLift_iter S π (2 * t) A]
  exact stationaryInner_iterKernelAct_two_mul_nonneg S
    (fun x => le_of_lt (π.positive x)) hDB t (realDiag π.prob A)

/-- The $t$-step quantum diagonal Dirichlet energy of an operator `A : Matrix Ω Ω ℂ`:
`quantumDiagDirichletEnergy S π_prob t A = iterDirichletEnergy S π_prob t (realDiag π_prob A)`. -/
noncomputable def quantumDiagDirichletEnergy
    (S : CouplingSource Ω) (π_prob : Ω → ℝ) (t : ℕ) (A : Matrix Ω Ω ℂ) : ℝ :=
  iterDirichletEnergy S π_prob t (realDiag π_prob A)

/-- On an embedded classical observable `diagObservable π_prob f`,
`quantumDiagDirichletEnergy` coincides with `iterDirichletEnergy S π_prob t f`. -/
@[simp] theorem quantumDiagDirichletEnergy_diagObservable
    (S : CouplingSource Ω) {π_prob : Ω → ℝ} (hpos : ∀ x : Ω, 0 < π_prob x)
    (t : ℕ) (f : Ω → ℝ) :
    quantumDiagDirichletEnergy S π_prob t (diagObservable π_prob f) =
      iterDirichletEnergy S π_prob t f := by
  unfold quantumDiagDirichletEnergy
  rw [realDiag_diagObservable hpos f]

/-- `quantumDiagDirichletEnergy` depends only on `diagPart A`. -/
@[simp] theorem quantumDiagDirichletEnergy_diagPart
    (S : CouplingSource Ω) (π_prob : Ω → ℝ) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    quantumDiagDirichletEnergy S π_prob t (diagPart A) =
      quantumDiagDirichletEnergy S π_prob t A := by
  unfold quantumDiagDirichletEnergy
  rw [realDiag_diagPart]

/-- `quantumDiagDirichletEnergy` vanishes identically on `offDiagPart A`. -/
@[simp] theorem quantumDiagDirichletEnergy_offDiagPart
    (S : CouplingSource Ω) (π_prob : Ω → ℝ) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    quantumDiagDirichletEnergy S π_prob t (offDiagPart A) = 0 := by
  unfold quantumDiagDirichletEnergy
  rw [realDiag_offDiagPart]
  unfold iterDirichletEnergy stationaryInner iterKernelAct
  simp

/-- Representation of `quantumDiagDirichletEnergy` via `kmsDiagInner` and `(weightedLift S π)^[t]`:
`quantumDiagDirichletEnergy S π.prob t A = kmsDiagInner π.prob A A - kmsDiagInner π.prob A (((weightedLift S π)^[t]) A)`. -/
theorem quantumDiagDirichletEnergy_eq_kmsDiagInner_sub
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    quantumDiagDirichletEnergy S π.prob t A =
      kmsDiagInner π.prob A A -
        kmsDiagInner π.prob A (((weightedLift S π)^[t]) A) := by
  unfold quantumDiagDirichletEnergy iterDirichletEnergy kmsDiagInner
  rw [realDiag_weightedLift_iter S π t A]

/-- Under `S.DetailedBalanced π.prob`, the $2t$-step quantum diagonal Dirichlet energy
equals the $t$-step variance drop of `realDiag`:
`quantumDiagDirichletEnergy S π.prob (2 * t) A = stationaryVariance π.prob (realDiag π.prob A) - stationaryVariance π.prob (realDiag π.prob (((weightedLift S π)^[t]) A))`. -/
theorem quantumDiagDirichletEnergy_two_mul_eq_variance_diff
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    quantumDiagDirichletEnergy S π.prob (2 * t) A =
      stationaryVariance π.prob (realDiag π.prob A) -
        stationaryVariance π.prob (realDiag π.prob (((weightedLift S π)^[t]) A)) := by
  unfold quantumDiagDirichletEnergy
  rw [realDiag_weightedLift_iter S π t A,
    iterDirichletEnergy_two_mul_eq_variance_diff S π hDB t (realDiag π.prob A)]

/-- Non-negativity of `quantumDiagDirichletEnergy S π.prob (2 * t) A` under `S.DetailedBalanced π.prob`. -/
theorem quantumDiagDirichletEnergy_two_mul_nonneg
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    0 ≤ quantumDiagDirichletEnergy S π.prob (2 * t) A :=
  iterDirichletEnergy_two_mul_nonneg S π hDB t (realDiag π.prob A)

/-- Monotonicity of `quantumDiagDirichletEnergy S π.prob (2 * t) A` in `t` under `S.DetailedBalanced π.prob`. -/
theorem quantumDiagDirichletEnergy_two_mul_mono
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) {s t : ℕ} (hst : s ≤ t) (A : Matrix Ω Ω ℂ) :
    quantumDiagDirichletEnergy S π.prob (2 * s) A ≤
      quantumDiagDirichletEnergy S π.prob (2 * t) A :=
  iterDirichletEnergy_two_mul_mono S π hDB hst (realDiag π.prob A)

/-- Quantitative lower bound on `quantumDiagDirichletEnergy` for `refreshSource` under
`S.DetailedBalanced π.prob`. -/
theorem quantumDiagDirichletEnergy_two_mul_refreshSource_ge
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hDB : S.DetailedBalanced π.prob) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    (1 - (1 - α) ^ (2 * t)) * stationaryVariance π.prob (realDiag π.prob A) ≤
      quantumDiagDirichletEnergy (refreshSource S π α hα0 hα1) π.prob (2 * t) A :=
  iterDirichletEnergy_two_mul_refreshSource_ge S π α hα0 hα1 hDB t (realDiag π.prob A)

/-! ## 4. Master Synthesis Theorem -/

/-- Master synthesis theorem bundling quantum–classical observable intertwining,
KMS diagonal self-adjointness of `weightedLift`, its iterates, and `cesaroLift`,
even-power KMS positivity, and $2t$-step quantum diagonal Dirichlet energy relaxation. -/
theorem general_quantum_kms_inner_product_and_detailed_balance_synthesis
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) {s t : ℕ} (hst : s ≤ t)
    (A B : Matrix Ω Ω ℂ) :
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
      quantumDiagDirichletEnergy S π.prob (2 * t) A :=
  ⟨realDiag_weightedLift_iter S π t A,
   realDiag_cesaroLift S π t A,
   kmsDiagInner_weightedLift_selfAdjoint S π hDB A B,
   kmsDiagInner_weightedLift_iter_selfAdjoint S π hDB t A B,
   kmsDiagInner_cesaroLift_selfAdjoint S π hDB t A B,
   kmsDiagInner_weightedLift_iter_two_mul_nonneg S π hDB t A,
   quantumDiagDirichletEnergy_two_mul_eq_variance_diff S π hDB t A,
   quantumDiagDirichletEnergy_two_mul_nonneg S π hDB t A,
   quantumDiagDirichletEnergy_two_mul_mono S π hDB hst A⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumKMSInnerProductAndDetailedBalance

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (diagObservable
   realDiag
   kmsDiagInner
   diagObservable_apply_eq
   diagObservable_apply_ne
   diagPart_diagObservable
   offDiagPart_diagObservable
   diagObservable_add
   diagObservable_smul
   diagObservable_const
   realDiag_diagObservable
   realDiag_diagPart
   realDiag_offDiagPart
   stationaryExpectation_realDiag
   kmsDiagInner_comm
   kmsDiagInner_self_nonneg
   kmsDiagInner_diagObservable
   kmsDiagInner_diagPart_left
   kmsDiagInner_diagPart_right
   kmsDiagInner_offDiagPart_left
   kmsDiagInner_offDiagPart_right
   weightedLift_iter_diagObservable
   weightedLift_diagObservable
   realDiag_weightedLift_iter
   realDiag_weightedLift
   realDiag_cesaroLift
   kmsDiagInner_weightedLift_selfAdjoint
   kmsDiagInner_weightedLift_iter_selfAdjoint
   kmsDiagInner_cesaroLift_selfAdjoint
   kmsDiagInner_weightedLift_iter_two_mul_nonneg
   quantumDiagDirichletEnergy
   quantumDiagDirichletEnergy_diagObservable
   quantumDiagDirichletEnergy_diagPart
   quantumDiagDirichletEnergy_offDiagPart
   quantumDiagDirichletEnergy_eq_kmsDiagInner_sub
   quantumDiagDirichletEnergy_two_mul_eq_variance_diff
   quantumDiagDirichletEnergy_two_mul_nonneg
   quantumDiagDirichletEnergy_two_mul_mono
   quantumDiagDirichletEnergy_two_mul_refreshSource_ge
   general_quantum_kms_inner_product_and_detailed_balance_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumKMSInnerProductAndDetailedBalance

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (diagObservable
   realDiag
   kmsDiagInner
   diagObservable_apply_eq
   diagObservable_apply_ne
   diagPart_diagObservable
   offDiagPart_diagObservable
   diagObservable_add
   diagObservable_smul
   diagObservable_const
   realDiag_diagObservable
   realDiag_diagPart
   realDiag_offDiagPart
   stationaryExpectation_realDiag
   kmsDiagInner_comm
   kmsDiagInner_self_nonneg
   kmsDiagInner_diagObservable
   kmsDiagInner_diagPart_left
   kmsDiagInner_diagPart_right
   kmsDiagInner_offDiagPart_left
   kmsDiagInner_offDiagPart_right
   weightedLift_iter_diagObservable
   weightedLift_diagObservable
   realDiag_weightedLift_iter
   realDiag_weightedLift
   realDiag_cesaroLift
   kmsDiagInner_weightedLift_selfAdjoint
   kmsDiagInner_weightedLift_iter_selfAdjoint
   kmsDiagInner_cesaroLift_selfAdjoint
   kmsDiagInner_weightedLift_iter_two_mul_nonneg
   quantumDiagDirichletEnergy
   quantumDiagDirichletEnergy_diagObservable
   quantumDiagDirichletEnergy_diagPart
   quantumDiagDirichletEnergy_offDiagPart
   quantumDiagDirichletEnergy_eq_kmsDiagInner_sub
   quantumDiagDirichletEnergy_two_mul_eq_variance_diff
   quantumDiagDirichletEnergy_two_mul_nonneg
   quantumDiagDirichletEnergy_two_mul_mono
   quantumDiagDirichletEnergy_two_mul_refreshSource_ge
   general_quantum_kms_inner_product_and_detailed_balance_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
