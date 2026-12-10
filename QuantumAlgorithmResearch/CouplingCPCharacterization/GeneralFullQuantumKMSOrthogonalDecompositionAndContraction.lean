import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumKMSInnerProductAndDetailedBalance
set_option backward.isDefEq.respectTransparency false
/-!
# Full quantum KMS–coherence orthogonal decomposition, block-decoupled self-adjointness, and total centered quantum energy contraction

This module combines the stationary KMS-weighted diagonal inner product `kmsDiagInner` on
`diagPart A` with the real Hilbert–Schmidt / Frobenius inner product `offDiagFrobInner` on
`offDiagPart A` to form a full-operator inner product and Lyapunov functional on `Matrix Ω Ω ℂ`:
1. **Off-Diagonal Real Frobenius Inner Product (`offDiagFrobInner`) and Full Quantum KMS–Coherence Inner Product (`fullKMSCoherenceInner`)**:
   - Defines `offDiagFrobInner A B` and proves symmetry, non-negativity, identity with
     `frobNormSq (offDiagPart A)` and `(Matrix.trace ((offDiagPart A).conjTranspose * offDiagPart B)).re`,
     and vanishing on `diagPart` and `diagObservable`.
   - Defines `fullKMSCoherenceInner π_prob A B = kmsDiagInner π_prob A B + offDiagFrobInner A B`
     and `fullKMSCoherenceNormSq π_prob A = fullKMSCoherenceInner π_prob A A`.
   - Proves exact orthogonality of `diagPart A` and `offDiagPart B` under `fullKMSCoherenceInner`,
     the orthogonal inner-product decomposition `fullKMSCoherenceInner_orthogonal_decomp`,
     and the Pythagorean theorem `fullKMSCoherenceNormSq_pythagorean`.
2. **Block-Decoupled Quantum Lift (`decoupledLift`), Self-Adjointness, and Even-Power Positivity**:
   - Proves `offDiagFrobInner` self-adjointness and even-power positivity of `weightedLift S π`,
     its iterates, and `cesaroLift S π t` on `offDiagPart` under `S.AmplitudeReversible π.prob`.
   - Defines `decoupledLift S π A = diagPart (weightedLift S π A) + weightedLift S π (offDiagPart A)`
     and `decoupledCesaroLift S π t A`, proving the exact $t$-step iterate formula
     `decoupledLift_iter_apply` and full-operator `fullKMSCoherenceInner` self-adjointness
     and even-power positivity under `S.DetailedBalanced π.prob` and `S.AmplitudeReversible π.prob`.
3. **Total Centered Quantum KMS–Coherence Energy (`totalCenteredQuantumEnergy`) & Geometric Contraction**:
   - Defines `totalCenteredQuantumEnergy π_prob A = stationaryVariance π_prob (realDiag π_prob A) + frobNormSq (offDiagPart A)`.
   - Proves non-negativity, connection to `fullKMSCoherenceNormSq`, Pythagorean splitting
     `totalCenteredQuantumEnergy_pythagorean`, and multi-step `(1 - α) ^ (2 * t)` geometric
     contraction under `refreshSource` and `lazyRefreshSource`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder


variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ## 1. Off-Diagonal Real Frobenius Inner Product & Full Quantum KMS–Coherence Inner Product -/

/-- Short alias `frobNormSq` for `frobeniusNormSq`. -/
noncomputable abbrev frobNormSq (A : Matrix Ω Ω ℂ) : ℝ :=
  frobeniusNormSq A

/-- Real Frobenius inner product on the off-diagonal coherence subspace:
`offDiagFrobInner A B = ∑ x, ∑ y, ((offDiagPart A x y).re * (offDiagPart B x y).re + (offDiagPart A x y).im * (offDiagPart B x y).im)`. -/
def offDiagFrobInner (A B : Matrix Ω Ω ℂ) : ℝ :=
  ∑ x : Ω, ∑ y : Ω,
    ((offDiagPart A x y).re * (offDiagPart B x y).re +
      (offDiagPart A x y).im * (offDiagPart B x y).im)

/-- Symmetry of `offDiagFrobInner`. -/
theorem offDiagFrobInner_comm (A B : Matrix Ω Ω ℂ) :
    offDiagFrobInner A B = offDiagFrobInner B A := by
  unfold offDiagFrobInner
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- `offDiagFrobInner A B` equals the real part of the Hilbert–Schmidt trace
`Matrix.trace ((offDiagPart A).conjTranspose * offDiagPart B)`. -/
theorem offDiagFrobInner_eq_trace_conjTranspose_mul_re (A B : Matrix Ω Ω ℂ) :
    offDiagFrobInner A B =
      (Matrix.trace ((offDiagPart A).conjTranspose * offDiagPart B)).re := by
  unfold offDiagFrobInner
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]

/-- On the diagonal `A = B`, `offDiagFrobInner A A` coincides with `frobNormSq (offDiagPart A)`. -/
theorem offDiagFrobInner_self_eq_frobNormSq_offDiagPart (A : Matrix Ω Ω ℂ) :
    offDiagFrobInner A A = frobNormSq (offDiagPart A) := by
  rw [offDiagFrobInner_eq_trace_conjTranspose_mul_re,
    frobNormSq, frobeniusNormSq_eq_trace_conjTranspose_mul_re]

/-- Non-negativity of `offDiagFrobInner A A`. -/
theorem offDiagFrobInner_self_nonneg (A : Matrix Ω Ω ℂ) :
    0 ≤ offDiagFrobInner A A := by
  rw [offDiagFrobInner_self_eq_frobNormSq_offDiagPart]
  exact frobeniusNormSq_nonneg (offDiagPart A)

@[simp] theorem offDiagFrobInner_diagPart_left (A B : Matrix Ω Ω ℂ) :
    offDiagFrobInner (diagPart A) B = 0 := by
  unfold offDiagFrobInner
  rw [offDiagPart_diagPart]
  simp

@[simp] theorem offDiagFrobInner_diagPart_right (A B : Matrix Ω Ω ℂ) :
    offDiagFrobInner A (diagPart B) = 0 := by
  unfold offDiagFrobInner
  rw [offDiagPart_diagPart]
  simp

@[simp] theorem offDiagFrobInner_offDiagPart_left (A B : Matrix Ω Ω ℂ) :
    offDiagFrobInner (offDiagPart A) B = offDiagFrobInner A B := by
  unfold offDiagFrobInner
  rw [offDiagPart_idem]

@[simp] theorem offDiagFrobInner_offDiagPart_right (A B : Matrix Ω Ω ℂ) :
    offDiagFrobInner A (offDiagPart B) = offDiagFrobInner A B := by
  unfold offDiagFrobInner
  rw [offDiagPart_idem]

@[simp] theorem offDiagFrobInner_diagObservable_left
    (π_prob : Ω → ℝ) (f : Ω → ℝ) (B : Matrix Ω Ω ℂ) :
    offDiagFrobInner (diagObservable π_prob f) B = 0 := by
  rw [← offDiagFrobInner_offDiagPart_left, offDiagPart_diagObservable]
  unfold offDiagFrobInner
  simp

@[simp] theorem offDiagFrobInner_diagObservable_right
    (π_prob : Ω → ℝ) (A : Matrix Ω Ω ℂ) (f : Ω → ℝ) :
    offDiagFrobInner A (diagObservable π_prob f) = 0 := by
  rw [offDiagFrobInner_comm, offDiagFrobInner_diagObservable_left]

/-- Full-operator KMS–coherence inner product on `Matrix Ω Ω ℂ`:
`fullKMSCoherenceInner π_prob A B = kmsDiagInner π_prob A B + offDiagFrobInner A B`. -/
noncomputable def fullKMSCoherenceInner (π_prob : Ω → ℝ) (A B : Matrix Ω Ω ℂ) : ℝ :=
  kmsDiagInner π_prob A B + offDiagFrobInner A B

/-- Full-operator KMS–coherence squared norm:
`fullKMSCoherenceNormSq π_prob A = fullKMSCoherenceInner π_prob A A`. -/
noncomputable def fullKMSCoherenceNormSq (π_prob : Ω → ℝ) (A : Matrix Ω Ω ℂ) : ℝ :=
  fullKMSCoherenceInner π_prob A A

/-- Symmetry of `fullKMSCoherenceInner`. -/
theorem fullKMSCoherenceInner_comm (π_prob : Ω → ℝ) (A B : Matrix Ω Ω ℂ) :
    fullKMSCoherenceInner π_prob A B = fullKMSCoherenceInner π_prob B A := by
  unfold fullKMSCoherenceInner
  rw [kmsDiagInner_comm, offDiagFrobInner_comm]

/-- Decomposition of `fullKMSCoherenceNormSq` into `kmsDiagInner π_prob A A` and
`frobNormSq (offDiagPart A)`. -/
theorem fullKMSCoherenceNormSq_eq (π_prob : Ω → ℝ) (A : Matrix Ω Ω ℂ) :
    fullKMSCoherenceNormSq π_prob A =
      kmsDiagInner π_prob A A + frobNormSq (offDiagPart A) := by
  unfold fullKMSCoherenceNormSq fullKMSCoherenceInner
  rw [offDiagFrobInner_self_eq_frobNormSq_offDiagPart]

/-- Non-negativity of `fullKMSCoherenceNormSq π_prob A` for `0 ≤ π_prob`. -/
theorem fullKMSCoherenceNormSq_nonneg {π_prob : Ω → ℝ}
    (hpos : ∀ x : Ω, 0 ≤ π_prob x) (A : Matrix Ω Ω ℂ) :
    0 ≤ fullKMSCoherenceNormSq π_prob A := by
  rw [fullKMSCoherenceNormSq_eq]
  exact add_nonneg (kmsDiagInner_self_nonneg hpos A) (frobeniusNormSq_nonneg (offDiagPart A))

/-- Exact orthogonality between `diagPart A` and `offDiagPart B` under `fullKMSCoherenceInner`. -/
@[simp] theorem fullKMSCoherenceInner_diagPart_offDiagPart
    (π_prob : Ω → ℝ) (A B : Matrix Ω Ω ℂ) :
    fullKMSCoherenceInner π_prob (diagPart A) (offDiagPart B) = 0 := by
  unfold fullKMSCoherenceInner
  rw [kmsDiagInner_offDiagPart_right, offDiagFrobInner_diagPart_left, add_zero]

/-- Exact orthogonality between `offDiagPart A` and `diagPart B` under `fullKMSCoherenceInner`. -/
@[simp] theorem fullKMSCoherenceInner_offDiagPart_diagPart
    (π_prob : Ω → ℝ) (A B : Matrix Ω Ω ℂ) :
    fullKMSCoherenceInner π_prob (offDiagPart A) (diagPart B) = 0 := by
  unfold fullKMSCoherenceInner
  rw [kmsDiagInner_offDiagPart_left, offDiagFrobInner_diagPart_right, add_zero]

/-- Orthogonal decomposition of `fullKMSCoherenceInner` across `diagPart` and `offDiagPart`. -/
theorem fullKMSCoherenceInner_orthogonal_decomp
    (π_prob : Ω → ℝ) (A B : Matrix Ω Ω ℂ) :
    fullKMSCoherenceInner π_prob A B =
      fullKMSCoherenceInner π_prob (diagPart A) (diagPart B) +
        fullKMSCoherenceInner π_prob (offDiagPart A) (offDiagPart B) := by
  unfold fullKMSCoherenceInner
  rw [kmsDiagInner_diagPart_left, kmsDiagInner_diagPart_right,
    offDiagFrobInner_diagPart_left, kmsDiagInner_offDiagPart_left,
    offDiagFrobInner_offDiagPart_left, offDiagFrobInner_offDiagPart_right]
  ring

/-- Pythagorean theorem for `fullKMSCoherenceNormSq` across `diagPart A` and `offDiagPart A`. -/
theorem fullKMSCoherenceNormSq_pythagorean
    (π_prob : Ω → ℝ) (A : Matrix Ω Ω ℂ) :
    fullKMSCoherenceNormSq π_prob A =
      fullKMSCoherenceNormSq π_prob (diagPart A) +
        fullKMSCoherenceNormSq π_prob (offDiagPart A) :=
  fullKMSCoherenceInner_orthogonal_decomp π_prob A A

/-! ## 2. Block-Decoupled Quantum Lift (`decoupledLift`) & Full KMS–Coherence Self-Adjointness -/

/-- Under `S.AmplitudeReversible π.prob`, `weightedLift S π` on `offDiagPart` is self-adjoint
with respect to `offDiagFrobInner`. -/
theorem offDiagFrobInner_weightedLift_selfAdjoint
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hAR : S.AmplitudeReversible π.prob) (A B : Matrix Ω Ω ℂ) :
    offDiagFrobInner (weightedLift S π (offDiagPart A)) B =
      offDiagFrobInner A (weightedLift S π (offDiagPart B)) := by
  rw [offDiagFrobInner_eq_trace_conjTranspose_mul_re,
    offDiagFrobInner_eq_trace_conjTranspose_mul_re,
    offDiagPart_weightedLift_offDiagPart,
    offDiagPart_weightedLift_offDiagPart,
    trace_conjTranspose_weightedLift_mul_eq S π hAR (offDiagPart A) (offDiagPart B)]

/-- Under `S.AmplitudeReversible π.prob`, every iterate `(weightedLift S π)^[t]` on `offDiagPart`
is self-adjoint with respect to `offDiagFrobInner`. -/
theorem offDiagFrobInner_weightedLift_iter_selfAdjoint
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hAR : S.AmplitudeReversible π.prob) (t : ℕ) (A B : Matrix Ω Ω ℂ) :
    offDiagFrobInner (((weightedLift S π)^[t]) (offDiagPart A)) B =
      offDiagFrobInner A (((weightedLift S π)^[t]) (offDiagPart B)) := by
  rw [offDiagFrobInner_eq_trace_conjTranspose_mul_re,
    offDiagFrobInner_eq_trace_conjTranspose_mul_re,
    offDiagPart_weightedLift_iter_offDiagPart,
    offDiagPart_weightedLift_iter_offDiagPart,
    trace_conjTranspose_weightedLift_iter_mul_eq S π hAR t (offDiagPart A) (offDiagPart B)]

/-- Under `S.AmplitudeReversible π.prob`, `cesaroLift S π t` on `offDiagPart` is self-adjoint
with respect to `offDiagFrobInner`. -/
theorem offDiagFrobInner_cesaroLift_selfAdjoint
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hAR : S.AmplitudeReversible π.prob) (t : ℕ) (A B : Matrix Ω Ω ℂ) :
    offDiagFrobInner (cesaroLift S π t (offDiagPart A)) B =
      offDiagFrobInner A (cesaroLift S π t (offDiagPart B)) := by
  rw [offDiagFrobInner_eq_trace_conjTranspose_mul_re,
    offDiagFrobInner_eq_trace_conjTranspose_mul_re,
    offDiagPart_cesaroLift_offDiagPart,
    offDiagPart_cesaroLift_offDiagPart]
  unfold cesaroLift
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.trace_sum, Matrix.trace_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro s _
  exact (trace_conjTranspose_weightedLift_iter_mul_eq S π hAR s
    (offDiagPart A) (offDiagPart B)).symm

/-- Under `S.AmplitudeReversible π.prob`, every even iterate `(weightedLift S π)^[2 * t]`
on `offDiagPart` has non-negative `offDiagFrobInner` quadratic form. -/
theorem offDiagFrobInner_weightedLift_iter_two_mul_nonneg
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hAR : S.AmplitudeReversible π.prob) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    0 ≤ offDiagFrobInner (((weightedLift S π)^[2 * t]) (offDiagPart A)) A := by
  have h2t :
      ((weightedLift S π)^[2 * t]) (offDiagPart A) =
        ((weightedLift S π)^[t]) (offDiagPart (((weightedLift S π)^[t]) (offDiagPart A))) := by
    rw [offDiagPart_weightedLift_iter_offDiagPart,
      ← Function.iterate_add_apply, two_mul]
  rw [h2t, offDiagFrobInner_weightedLift_iter_selfAdjoint S π hAR t
    (((weightedLift S π)^[t]) (offDiagPart A)) A]
  exact offDiagFrobInner_self_nonneg (((weightedLift S π)^[t]) (offDiagPart A))

/-- Block-decoupled quantum channel lift combining the autonomous diagonal evolution
`diagPart (weightedLift S π A)` with the autonomous coherence evolution
`weightedLift S π (offDiagPart A)`. -/
noncomputable def decoupledLift (S : CouplingSource Ω) (π : StationaryLaw S) (A : Matrix Ω Ω ℂ) :
    Matrix Ω Ω ℂ :=
  diagPart (weightedLift S π A) + weightedLift S π (offDiagPart A)

/-- Block-decoupled Cesàro quantum channel lift. -/
noncomputable def decoupledCesaroLift (S : CouplingSource Ω) (π : StationaryLaw S)
    (t : ℕ) (A : Matrix Ω Ω ℂ) : Matrix Ω Ω ℂ :=
  diagPart (cesaroLift S π t A) + cesaroLift S π t (offDiagPart A)

@[simp] theorem diagPart_decoupledLift
    (S : CouplingSource Ω) (π : StationaryLaw S) (A : Matrix Ω Ω ℂ) :
    diagPart (decoupledLift S π A) = diagPart (weightedLift S π A) := by
  unfold decoupledLift
  rw [diagPart_add, diagPart_idem, diagPart_weightedLift_offDiagPart_eq_zero, add_zero]

@[simp] theorem offDiagPart_decoupledLift
    (S : CouplingSource Ω) (π : StationaryLaw S) (A : Matrix Ω Ω ℂ) :
    offDiagPart (decoupledLift S π A) = weightedLift S π (offDiagPart A) := by
  unfold decoupledLift
  rw [offDiagPart_add, offDiagPart_diagPart, zero_add, offDiagPart_weightedLift_offDiagPart]

@[simp] theorem realDiag_decoupledLift
    (S : CouplingSource Ω) (π : StationaryLaw S) (A : Matrix Ω Ω ℂ) :
    realDiag π.prob (decoupledLift S π A) = realDiag π.prob (weightedLift S π A) := by
  rw [← realDiag_diagPart, diagPart_decoupledLift, realDiag_diagPart]

/-- Exact $t$-step iterate formula for `decoupledLift`:
`((decoupledLift S π)^[t]) A = diagPart (((weightedLift S π)^[t]) A) + ((weightedLift S π)^[t]) (offDiagPart A)`. -/
theorem decoupledLift_iter_apply
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    ((decoupledLift S π)^[t]) A =
      diagPart (((weightedLift S π)^[t]) A) +
        ((weightedLift S π)^[t]) (offDiagPart A) := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold decoupledLift
    have hdiag :
        diagPart (weightedLift S π
          (diagPart (((weightedLift S π)^[t]) A) + ((weightedLift S π)^[t]) (offDiagPart A))) =
          diagPart (((weightedLift S π)^[t + 1]) A) := by
      rw [weightedLift_add, diagPart_add,
        ← offDiagPart_weightedLift_iter_offDiagPart S π t A,
        diagPart_weightedLift_offDiagPart_eq_zero, add_zero,
        ← diagPart_weightedLift_eq_diagPart_weightedLift_diagPart,
        ← Function.iterate_succ_apply' (weightedLift S π) t A]
    have hoff :
        weightedLift S π
          (offDiagPart
            (diagPart (((weightedLift S π)^[t]) A) + ((weightedLift S π)^[t]) (offDiagPart A))) =
          ((weightedLift S π)^[t + 1]) (offDiagPart A) := by
      rw [offDiagPart_add, offDiagPart_diagPart, zero_add,
        offDiagPart_weightedLift_iter_offDiagPart,
        ← Function.iterate_succ_apply' (weightedLift S π) t (offDiagPart A)]
    rw [hdiag, hoff]

@[simp] theorem realDiag_decoupledLift_iter
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    realDiag π.prob (((decoupledLift S π)^[t]) A) =
      realDiag π.prob (((weightedLift S π)^[t]) A) := by
  rw [← realDiag_diagPart, decoupledLift_iter_apply, diagPart_add, diagPart_idem,
    diagPart_weightedLift_iter_offDiagPart_eq_zero, add_zero, realDiag_diagPart]

@[simp] theorem offDiagPart_decoupledLift_iter
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    offDiagPart (((decoupledLift S π)^[t]) A) =
      ((weightedLift S π)^[t]) (offDiagPart A) := by
  rw [decoupledLift_iter_apply, offDiagPart_add, offDiagPart_diagPart,
    zero_add, offDiagPart_weightedLift_iter_offDiagPart]

/-- Full-operator self-adjointness of `decoupledLift S π` with respect to `fullKMSCoherenceInner`
under `S.DetailedBalanced π.prob` and `S.AmplitudeReversible π.prob`. -/
theorem fullKMSCoherenceInner_weightedLift_selfAdjoint
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (hAR : S.AmplitudeReversible π.prob)
    (A B : Matrix Ω Ω ℂ) :
    fullKMSCoherenceInner π.prob (decoupledLift S π A) B =
      fullKMSCoherenceInner π.prob A (decoupledLift S π B) := by
  unfold fullKMSCoherenceInner kmsDiagInner
  rw [realDiag_decoupledLift, realDiag_decoupledLift,
    ← offDiagFrobInner_offDiagPart_left (decoupledLift S π A) B,
    ← offDiagFrobInner_offDiagPart_right A (decoupledLift S π B),
    offDiagPart_decoupledLift, offDiagPart_decoupledLift]
  have h1 := (kmsDiagInner_weightedLift_selfAdjoint S π hDB A B).symm
  unfold kmsDiagInner at h1
  rw [h1, offDiagFrobInner_weightedLift_selfAdjoint S π hAR A B]

/-- Full-operator $t$-step self-adjointness of `(decoupledLift S π)^[t]` with respect to
`fullKMSCoherenceInner` under `S.DetailedBalanced π.prob` and `S.AmplitudeReversible π.prob`. -/
theorem fullKMSCoherenceInner_weightedLift_iter_selfAdjoint
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (hAR : S.AmplitudeReversible π.prob)
    (t : ℕ) (A B : Matrix Ω Ω ℂ) :
    fullKMSCoherenceInner π.prob (((decoupledLift S π)^[t]) A) B =
      fullKMSCoherenceInner π.prob A (((decoupledLift S π)^[t]) B) := by
  unfold fullKMSCoherenceInner kmsDiagInner
  rw [realDiag_decoupledLift_iter, realDiag_decoupledLift_iter,
    ← offDiagFrobInner_offDiagPart_left (((decoupledLift S π)^[t]) A) B,
    ← offDiagFrobInner_offDiagPart_right A (((decoupledLift S π)^[t]) B),
    offDiagPart_decoupledLift_iter, offDiagPart_decoupledLift_iter]
  have h1 := (kmsDiagInner_weightedLift_iter_selfAdjoint S π hDB t A B).symm
  unfold kmsDiagInner at h1
  rw [h1, offDiagFrobInner_weightedLift_iter_selfAdjoint S π hAR t A B]

/-- Full-operator self-adjointness of `decoupledCesaroLift S π t` with respect to
`fullKMSCoherenceInner` under `S.DetailedBalanced π.prob` and `S.AmplitudeReversible π.prob`. -/
theorem fullKMSCoherenceInner_cesaroLift_selfAdjoint
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (hAR : S.AmplitudeReversible π.prob)
    (t : ℕ) (A B : Matrix Ω Ω ℂ) :
    fullKMSCoherenceInner π.prob (decoupledCesaroLift S π t A) B =
      fullKMSCoherenceInner π.prob A (decoupledCesaroLift S π t B) := by
  have hdiag (X : Matrix Ω Ω ℂ) :
      realDiag π.prob (decoupledCesaroLift S π t X) =
        realDiag π.prob (cesaroLift S π t X) := by
    rw [← realDiag_diagPart]
    unfold decoupledCesaroLift
    rw [diagPart_add, diagPart_idem, diagPart_cesaroLift_offDiagPart_eq_zero,
      add_zero, realDiag_diagPart]
  have hoff (X : Matrix Ω Ω ℂ) :
      offDiagPart (decoupledCesaroLift S π t X) =
        cesaroLift S π t (offDiagPart X) := by
    unfold decoupledCesaroLift
    rw [offDiagPart_add, offDiagPart_diagPart, zero_add,
      offDiagPart_cesaroLift_offDiagPart]
  unfold fullKMSCoherenceInner kmsDiagInner
  rw [hdiag A, hdiag B,
    ← offDiagFrobInner_offDiagPart_left (decoupledCesaroLift S π t A) B,
    ← offDiagFrobInner_offDiagPart_right A (decoupledCesaroLift S π t B),
    hoff A, hoff B]
  have h1 := (kmsDiagInner_cesaroLift_selfAdjoint S π hDB t A B).symm
  unfold kmsDiagInner at h1
  rw [h1, offDiagFrobInner_cesaroLift_selfAdjoint S π hAR t A B]

/-- Full-operator even-power positivity of `(decoupledLift S π)^[2 * t]` with respect to
`fullKMSCoherenceInner` under `S.DetailedBalanced π.prob` and `S.AmplitudeReversible π.prob`. -/
theorem fullKMSCoherenceInner_weightedLift_iter_two_mul_nonneg
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (hAR : S.AmplitudeReversible π.prob)
    (t : ℕ) (A : Matrix Ω Ω ℂ) :
    0 ≤ fullKMSCoherenceInner π.prob (((decoupledLift S π)^[2 * t]) A) A := by
  rw [fullKMSCoherenceInner_comm]
  unfold fullKMSCoherenceInner kmsDiagInner
  rw [realDiag_decoupledLift_iter,
    ← offDiagFrobInner_offDiagPart_right A (((decoupledLift S π)^[2 * t]) A),
    offDiagPart_decoupledLift_iter, offDiagFrobInner_comm]
  have h1 : 0 ≤ kmsDiagInner π.prob A (((weightedLift S π)^[2 * t]) A) :=
    kmsDiagInner_weightedLift_iter_two_mul_nonneg S π hDB t A
  unfold kmsDiagInner at h1
  exact add_nonneg h1 (offDiagFrobInner_weightedLift_iter_two_mul_nonneg S π hAR t A)

/-! ## 3. Total Centered Quantum KMS–Coherence Energy & Multi-Step Geometric Contraction -/

/-- Total centered quantum KMS–coherence Lyapunov functional combining diagonal stationary
variance and off-diagonal squared Frobenius coherence norm:
`totalCenteredQuantumEnergy π_prob A = stationaryVariance π_prob (realDiag π_prob A) + frobNormSq (offDiagPart A)`. -/
noncomputable def totalCenteredQuantumEnergy (π_prob : Ω → ℝ) (A : Matrix Ω Ω ℂ) : ℝ :=
  stationaryVariance π_prob (realDiag π_prob A) + frobNormSq (offDiagPart A)

/-- Non-negativity of `totalCenteredQuantumEnergy π_prob A` for `0 ≤ π_prob`. -/
theorem totalCenteredQuantumEnergy_nonneg {π_prob : Ω → ℝ}
    (hpos : ∀ x : Ω, 0 ≤ π_prob x) (A : Matrix Ω Ω ℂ) :
    0 ≤ totalCenteredQuantumEnergy π_prob A :=
  add_nonneg (stationaryVariance_nonneg hpos (realDiag π_prob A))
    (frobeniusNormSq_nonneg (offDiagPart A))

/-- Exact identity relating `totalCenteredQuantumEnergy` to `fullKMSCoherenceNormSq`
under a normalized distribution `∑ x, π_prob x = 1`. -/
theorem totalCenteredQuantumEnergy_eq_fullKMSCoherenceNormSq_sub_expectationSq
    {π_prob : Ω → ℝ} (hnorm : ∑ x : Ω, π_prob x = 1) (A : Matrix Ω Ω ℂ) :
    totalCenteredQuantumEnergy π_prob A =
      fullKMSCoherenceNormSq π_prob A -
        (stationaryExpectation π_prob (realDiag π_prob A)) ^ 2 := by
  unfold totalCenteredQuantumEnergy
  rw [fullKMSCoherenceNormSq_eq, kmsDiagInner,
    stationaryVariance_eq_stationaryInner_sub_sq hnorm (realDiag π_prob A)]
  ring

@[simp] theorem totalCenteredQuantumEnergy_diagPart
    (π_prob : Ω → ℝ) (A : Matrix Ω Ω ℂ) :
    totalCenteredQuantumEnergy π_prob (diagPart A) =
      stationaryVariance π_prob (realDiag π_prob A) := by
  unfold totalCenteredQuantumEnergy
  have hzero : frobNormSq (0 : Matrix Ω Ω ℂ) = 0 := by
    unfold frobNormSq frobeniusNormSq
    simp
  rw [realDiag_diagPart, offDiagPart_diagPart, hzero, add_zero]

@[simp] theorem totalCenteredQuantumEnergy_offDiagPart
    (π_prob : Ω → ℝ) (A : Matrix Ω Ω ℂ) :
    totalCenteredQuantumEnergy π_prob (offDiagPart A) =
      frobNormSq (offDiagPart A) := by
  unfold totalCenteredQuantumEnergy
  have hvar0 : stationaryVariance π_prob 0 = 0 := by
    unfold stationaryVariance stationaryExpectation
    simp
  rw [realDiag_offDiagPart, offDiagPart_idem, hvar0, zero_add]

/-- Pythagorean decomposition of `totalCenteredQuantumEnergy` across `diagPart` and `offDiagPart`. -/
theorem totalCenteredQuantumEnergy_pythagorean
    (π_prob : Ω → ℝ) (A : Matrix Ω Ω ℂ) :
    totalCenteredQuantumEnergy π_prob A =
      totalCenteredQuantumEnergy π_prob (diagPart A) +
        totalCenteredQuantumEnergy π_prob (offDiagPart A) := by
  rw [totalCenteredQuantumEnergy_diagPart, totalCenteredQuantumEnergy_offDiagPart]
  rfl

/-- Multi-step bound on `totalCenteredQuantumEnergy` along `decoupledLift` of
`refreshSource S π α hα0 hα1`. -/
theorem totalCenteredQuantumEnergy_weightedLift_iter_RefreshSource_le
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    let S_ref := refreshSource S π α hα0 hα1
    let π_ref := refreshLaw S π α hα0 hα1
    totalCenteredQuantumEnergy π.prob (((decoupledLift S_ref π_ref)^[t]) A) ≤
      (1 - α) ^ (2 * t) * stationaryVariance π.prob (realDiag π.prob A) +
        (1 - α) ^ (2 * t) * frobNormSq (((weightedLift S π)^[t]) (offDiagPart A)) := by
  dsimp only
  unfold totalCenteredQuantumEnergy
  have hprob : (refreshLaw S π α hα0 hα1).prob = π.prob := rfl
  rw [← hprob, realDiag_decoupledLift_iter, realDiag_weightedLift_iter,
    offDiagPart_decoupledLift_iter, hprob]
  have hdiag :
      stationaryVariance π.prob
        (iterKernelAct (refreshSource S π α hα0 hα1) t (realDiag π.prob A)) ≤
      (1 - α) ^ (2 * t) * stationaryVariance π.prob (realDiag π.prob A) :=
    stationaryVariance_iterKernelAct_refreshSource_le S π α hα0 hα1 t (realDiag π.prob A)
  have hoff :
      frobNormSq
        (((weightedLift (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1))^[t])
          (offDiagPart A)) =
      (1 - α) ^ (2 * t) * frobNormSq (((weightedLift S π)^[t]) (offDiagPart A)) := by
    rw [frobNormSq, frobeniusNormSq_eq_trace_conjTranspose_mul_re,
      frobNormSq, frobeniusNormSq_eq_trace_conjTranspose_mul_re]
    exact refreshSource_offDiagPart_frobNormSq_eq S π α hα0 hα1 t A
  linarith

/-- Unified `(1 - α) ^ (2 * t)` geometric contraction of `totalCenteredQuantumEnergy`
under `refreshSource S π α hα0 hα1` whenever `S` does not expand the off-diagonal
Frobenius norm of `offDiagPart A` at step `t`. -/
theorem totalCenteredQuantumEnergy_weightedLift_iter_RefreshSource_geometric_contraction
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ) (A : Matrix Ω Ω ℂ)
    (hfrob : frobNormSq (((weightedLift S π)^[t]) (offDiagPart A)) ≤ frobNormSq (offDiagPart A)) :
    let S_ref := refreshSource S π α hα0 hα1
    let π_ref := refreshLaw S π α hα0 hα1
    totalCenteredQuantumEnergy π.prob (((decoupledLift S_ref π_ref)^[t]) A) ≤
      (1 - α) ^ (2 * t) * totalCenteredQuantumEnergy π.prob A := by
  have hle := totalCenteredQuantumEnergy_weightedLift_iter_RefreshSource_le S π α hα0 hα1 t A
  dsimp only at hle ⊢
  have hpow : 0 ≤ (1 - α) ^ (2 * t) := pow_nonneg (sub_nonneg.mpr hα1) (2 * t)
  have hmul :
      (1 - α) ^ (2 * t) * frobNormSq (((weightedLift S π)^[t]) (offDiagPart A)) ≤
        (1 - α) ^ (2 * t) * frobNormSq (offDiagPart A) :=
    mul_le_mul_of_nonneg_left hfrob hpow
  unfold totalCenteredQuantumEnergy at hle ⊢
  linarith

/-- Unified `(1 - α_ref) ^ (2 * t)` geometric contraction of `totalCenteredQuantumEnergy`
under `lazyRefreshSource`. -/
theorem totalCenteredQuantumEnergy_weightedLift_iter_LazyRefreshSource_geometric_contraction
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1) (t : ℕ) (A : Matrix Ω Ω ℂ)
    (hfrob :
      frobNormSq
        (((weightedLift
          (lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0))
          (lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π))^[t])
          (offDiagPart A)) ≤ frobNormSq (offDiagPart A)) :
    let S_lr := lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1
    let π_lr := lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1
    totalCenteredQuantumEnergy π.prob (((decoupledLift S_lr π_lr)^[t]) A) ≤
      (1 - α_ref) ^ (2 * t) * totalCenteredQuantumEnergy π.prob A :=
  totalCenteredQuantumEnergy_weightedLift_iter_RefreshSource_geometric_contraction
    (lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0))
    (lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π)
    α_ref hr0 hr1 t A hfrob

/-! ## 4. Master Synthesis Theorem -/

/-- Master synthesis theorem bundling the orthogonal `fullKMSCoherenceInner` /
`fullKMSCoherenceNormSq` decomposition, full-operator self-adjointness and even-power
positivity of `decoupledLift`, Pythagorean splitting of `totalCenteredQuantumEnergy`,
and `(1 - α) ^ (2 * t)` multi-step contraction under `refreshSource`. -/
theorem general_full_quantum_kms_orthogonal_decomposition_and_contraction_synthesis
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (hAR : S.AmplitudeReversible π.prob)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ) (A B : Matrix Ω Ω ℂ) :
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
         (1 - α) ^ (2 * t) * frobNormSq (((weightedLift S π)^[t]) (offDiagPart A))) :=
  ⟨⟨fullKMSCoherenceInner_diagPart_offDiagPart π.prob A B,
    fullKMSCoherenceInner_orthogonal_decomp π.prob A B,
    fullKMSCoherenceNormSq_pythagorean π.prob A⟩,
   ⟨fullKMSCoherenceInner_weightedLift_selfAdjoint S π hDB hAR A B,
    fullKMSCoherenceInner_weightedLift_iter_selfAdjoint S π hDB hAR t A B,
    fullKMSCoherenceInner_cesaroLift_selfAdjoint S π hDB hAR t A B,
    fullKMSCoherenceInner_weightedLift_iter_two_mul_nonneg S π hDB hAR t A⟩,
   ⟨totalCenteredQuantumEnergy_pythagorean π.prob A,
    totalCenteredQuantumEnergy_weightedLift_iter_RefreshSource_le S π α hα0 hα1 t A⟩⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralFullQuantumKMSOrthogonalDecompositionAndContraction

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (frobNormSq
   offDiagFrobInner
   offDiagFrobInner_comm
   offDiagFrobInner_eq_trace_conjTranspose_mul_re
   offDiagFrobInner_self_eq_frobNormSq_offDiagPart
   offDiagFrobInner_self_nonneg
   offDiagFrobInner_diagPart_left
   offDiagFrobInner_diagPart_right
   offDiagFrobInner_offDiagPart_left
   offDiagFrobInner_offDiagPart_right
   offDiagFrobInner_diagObservable_left
   offDiagFrobInner_diagObservable_right
   fullKMSCoherenceInner
   fullKMSCoherenceNormSq
   fullKMSCoherenceInner_comm
   fullKMSCoherenceNormSq_eq
   fullKMSCoherenceNormSq_nonneg
   fullKMSCoherenceInner_diagPart_offDiagPart
   fullKMSCoherenceInner_offDiagPart_diagPart
   fullKMSCoherenceInner_orthogonal_decomp
   fullKMSCoherenceNormSq_pythagorean
   offDiagFrobInner_weightedLift_selfAdjoint
   offDiagFrobInner_weightedLift_iter_selfAdjoint
   offDiagFrobInner_cesaroLift_selfAdjoint
   offDiagFrobInner_weightedLift_iter_two_mul_nonneg
   decoupledLift
   decoupledCesaroLift
   diagPart_decoupledLift
   offDiagPart_decoupledLift
   realDiag_decoupledLift
   decoupledLift_iter_apply
   realDiag_decoupledLift_iter
   offDiagPart_decoupledLift_iter
   fullKMSCoherenceInner_weightedLift_selfAdjoint
   fullKMSCoherenceInner_weightedLift_iter_selfAdjoint
   fullKMSCoherenceInner_cesaroLift_selfAdjoint
   fullKMSCoherenceInner_weightedLift_iter_two_mul_nonneg
   totalCenteredQuantumEnergy
   totalCenteredQuantumEnergy_nonneg
   totalCenteredQuantumEnergy_eq_fullKMSCoherenceNormSq_sub_expectationSq
   totalCenteredQuantumEnergy_diagPart
   totalCenteredQuantumEnergy_offDiagPart
   totalCenteredQuantumEnergy_pythagorean
   totalCenteredQuantumEnergy_weightedLift_iter_RefreshSource_le
   totalCenteredQuantumEnergy_weightedLift_iter_RefreshSource_geometric_contraction
   totalCenteredQuantumEnergy_weightedLift_iter_LazyRefreshSource_geometric_contraction
   general_full_quantum_kms_orthogonal_decomposition_and_contraction_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralFullQuantumKMSOrthogonalDecompositionAndContraction

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (frobNormSq
   offDiagFrobInner
   offDiagFrobInner_comm
   offDiagFrobInner_eq_trace_conjTranspose_mul_re
   offDiagFrobInner_self_eq_frobNormSq_offDiagPart
   offDiagFrobInner_self_nonneg
   offDiagFrobInner_diagPart_left
   offDiagFrobInner_diagPart_right
   offDiagFrobInner_offDiagPart_left
   offDiagFrobInner_offDiagPart_right
   offDiagFrobInner_diagObservable_left
   offDiagFrobInner_diagObservable_right
   fullKMSCoherenceInner
   fullKMSCoherenceNormSq
   fullKMSCoherenceInner_comm
   fullKMSCoherenceNormSq_eq
   fullKMSCoherenceNormSq_nonneg
   fullKMSCoherenceInner_diagPart_offDiagPart
   fullKMSCoherenceInner_offDiagPart_diagPart
   fullKMSCoherenceInner_orthogonal_decomp
   fullKMSCoherenceNormSq_pythagorean
   offDiagFrobInner_weightedLift_selfAdjoint
   offDiagFrobInner_weightedLift_iter_selfAdjoint
   offDiagFrobInner_cesaroLift_selfAdjoint
   offDiagFrobInner_weightedLift_iter_two_mul_nonneg
   decoupledLift
   decoupledCesaroLift
   diagPart_decoupledLift
   offDiagPart_decoupledLift
   realDiag_decoupledLift
   decoupledLift_iter_apply
   realDiag_decoupledLift_iter
   offDiagPart_decoupledLift_iter
   fullKMSCoherenceInner_weightedLift_selfAdjoint
   fullKMSCoherenceInner_weightedLift_iter_selfAdjoint
   fullKMSCoherenceInner_cesaroLift_selfAdjoint
   fullKMSCoherenceInner_weightedLift_iter_two_mul_nonneg
   totalCenteredQuantumEnergy
   totalCenteredQuantumEnergy_nonneg
   totalCenteredQuantumEnergy_eq_fullKMSCoherenceNormSq_sub_expectationSq
   totalCenteredQuantumEnergy_diagPart
   totalCenteredQuantumEnergy_offDiagPart
   totalCenteredQuantumEnergy_pythagorean
   totalCenteredQuantumEnergy_weightedLift_iter_RefreshSource_le
   totalCenteredQuantumEnergy_weightedLift_iter_RefreshSource_geometric_contraction
   totalCenteredQuantumEnergy_weightedLift_iter_LazyRefreshSource_geometric_contraction
   general_full_quantum_kms_orthogonal_decomposition_and_contraction_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
