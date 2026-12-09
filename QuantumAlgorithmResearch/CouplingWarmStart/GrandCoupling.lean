import QuantumAlgorithmResearch.CouplingWarmStart.Kernel
import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace


/-!
# Shared random maps give the prescribed source Kraus operators

Frozen contract `SW-GRAND`: for a finite seed type `R`, real nonnegative weights
`w`, and actual state maps `F`, define the pair kernel by the shared pushforward
`Σ_k w_k 1_{(a,b)=(F_k(i),F_k(j))}`. The source Kraus operator has row `i`,
column `a`, and entry `sqrt(w_k) sqrt(π_i) / sqrt(π_a)` exactly when `a=F_k(i)`.
Its direction is therefore the stationary-weighted adjoint, not the forward
classical update.

The main equality proves that the already-defined `couplingLift` of this
actual pair kernel is exactly the sum of these Kraus conjugations. Complete
positivity follows from that equality, rather than being an input assumption.
Normalized seed weights give genuine column stochasticity, both marginals,
and diagonal absorption. Stationarity remains a separate classical condition;
an arbitrary family of random maps need not preserve an arbitrary `π`.

The algebraic Kraus equality even holds for zero stationary weights under
Lean's total division convention. Physical channel consumers below explicitly
retain strictly positive `π`, as required by the source construction.
These matrix identities make no claim of efficient enumeration, state-table
access, Kraus synthesis, or a finite-gate implementation for arbitrary `F`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QuantumAlgorithmResearch.CouplingWarmStart

open Matrix
open scoped BigOperators ComplexOrder

variable {N : ℕ} {R : Type*} [Fintype R]

/-- The exact shared-random-map coupling, in output-row/input-column convention. -/
noncomputable def grandKernel (w : R → ℝ) (F : R → Fin N → Fin N) :
    CouplingMatrix N :=
  fun a i => ∑ k : R, if a = (F k i.1, F k i.2) then w k else 0

/-- Its actual single-copy classical kernel. -/
noncomputable def grandMarginal (w : R → ℝ) (F : R → Fin N → Fin N) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun a i => ∑ k : R, if a = F k i then w k else 0

/-- The prescribed source Kraus operator; rows are classical preimages. -/
noncomputable def sourceGrandKraus (π : Fin N → ℝ) (w : R → ℝ)
    (F : R → Fin N → Fin N) (k : R) : Operator N :=
  fun i a => if a = F k i then
    (Real.sqrt (w k) : ℂ) * stationaryAmplitude π i / stationaryAmplitude π a else 0

theorem grandKernel_nonneg (w : R → ℝ) (F : R → Fin N → Fin N)
    (hw : ∀ k, 0 ≤ w k) (a i : PairState N) : 0 ≤ grandKernel w F a i := by
  apply Finset.sum_nonneg
  intro k _
  split_ifs
  · exact hw k
  · exact le_rfl

theorem grandKernel_column_sum (w : R → ℝ) (F : R → Fin N → Fin N)
    (hsum : ∑ k, w k = 1) (i : PairState N) : ∑ a, grandKernel w F a i = 1 := by
  unfold grandKernel
  rw [Finset.sum_comm]
  simpa using hsum

theorem grandKernel_column_stochastic (w : R → ℝ) (F : R → Fin N → Fin N)
    (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1) :
    grandKernel w F ∈ Matrix.colStochastic ℝ (PairState N) := by
  rw [Matrix.mem_colStochastic_iff_sum]
  exact ⟨grandKernel_nonneg w F hw, grandKernel_column_sum w F hsum⟩

theorem grandMarginal_column_stochastic (w : R → ℝ) (F : R → Fin N → Fin N)
    (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1) :
    grandMarginal w F ∈ Matrix.colStochastic ℝ (Fin N) := by
  rw [Matrix.mem_colStochastic_iff_sum]
  constructor
  · intro a i
    apply Finset.sum_nonneg
    intro k _
    split_ifs
    · exact hw k
    · exact le_rfl
  · intro i
    unfold grandMarginal
    rw [Finset.sum_comm]
    simpa using hsum

theorem grandKernel_first_marginal (w : R → ℝ) (F : R → Fin N → Fin N)
    (a i j : Fin N) : ∑ b : Fin N, grandKernel w F (a, b) (i, j) = grandMarginal w F a i := by
  unfold grandKernel grandMarginal
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases ha : a = F k i <;> simp [Prod.mk.injEq, ha]

theorem grandKernel_second_marginal (w : R → ℝ) (F : R → Fin N → Fin N)
    (b i j : Fin N) : ∑ a : Fin N, grandKernel w F (a, b) (i, j) = grandMarginal w F b j := by
  unfold grandKernel grandMarginal
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hb : b = F k j <;> simp [Prod.mk.injEq, hb]

/-- Exchanging the two copies preserves this shared-map coupling exactly. -/
theorem grandKernel_exchange (w : R → ℝ) (F : R → Fin N → Fin N)
    (a b i j : Fin N) : grandKernel w F (a, b) (i, j) = grandKernel w F (b, a) (j, i) := by
  simp [grandKernel, Prod.mk.injEq, and_comm]

theorem grandKernel_diagonal_absorbing (w : R → ℝ) (F : R → Fin N → Fin N)
    (a b i : Fin N) (hab : a ≠ b) : grandKernel w F (a, b) (i, i) = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  apply if_neg
  intro h
  have ha := congrArg Prod.fst h
  have hb := congrArg Prod.snd h
  exact hab (ha.trans hb.symm)

/-- The explicit forward shared maps have exactly the source diagonal transition. -/
theorem grandKernel_diagonal (w : R → ℝ) (F : R → Fin N → Fin N)
    (a b i : Fin N) :
    grandKernel w F (a, b) (i, i) = if a = b then grandMarginal w F a i else 0 :=
  diagonal_coupling_of_absorbing_marginal (grandMarginal w F) (grandKernel w F)
    (grandKernel_first_marginal w F) (grandKernel_diagonal_absorbing w F) a b i

/-- Collapse the actual pair-kernel sum; this is not an assumed output formula. -/
theorem couplingLift_grandKernel_apply (π : Fin N → ℝ) (w : R → ℝ)
    (F : R → Fin N → Fin N) (A : Operator N) (i j : Fin N) :
    couplingLift π (grandKernel w F) A i j = stationaryWeight π i j *
      ∑ k : R, (w k : ℂ) *
        (A (F k i) (F k j) / stationaryWeight π (F k i) (F k j)) := by
  rw [couplingLift_apply]
  congr 1
  simp only [grandKernel, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp [apply_ite Complex.ofReal, ite_mul]

omit [Fintype R] in
/-- A single source Kraus conjugation, including all off-diagonal entries. -/
theorem sourceGrandKraus_conj_apply (π : Fin N → ℝ) (w : R → ℝ)
    (F : R → Fin N → Fin N) (hw : ∀ k, 0 ≤ w k)
    (k : R) (A : Operator N) (i j : Fin N) :
    conjBranch (sourceGrandKraus π w F k) A i j =
      stationaryWeight π i j * ((w k : ℂ) *
        (A (F k i) (F k j) / stationaryWeight π (F k i) (F k j))) := by
  have he : conjBranch (sourceGrandKraus π w F k) A i j =
      ((Real.sqrt (w k) : ℂ) * stationaryAmplitude π i / stationaryAmplitude π (F k i)) *
        A (F k i) (F k j) *
      ((Real.sqrt (w k) : ℂ) * stationaryAmplitude π j / stationaryAmplitude π (F k j)) := by
    rw [conjBranch_apply]
    simp [sourceGrandKraus, Matrix.mul_apply, Matrix.conjTranspose_apply,
      apply_ite (starRingEnd ℂ), mul_ite, ite_mul, stationaryAmplitude]
  have hwroot : (Real.sqrt (w k) : ℂ) * (Real.sqrt (w k) : ℂ) = (w k : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (hw k)
  rw [he]
  unfold stationaryWeight
  calc
    _ = ((Real.sqrt (w k) : ℂ) * (Real.sqrt (w k) : ℂ)) *
        ((stationaryAmplitude π i * stationaryAmplitude π j) *
          (A (F k i) (F k j) /
            (stationaryAmplitude π (F k i) * stationaryAmplitude π (F k j)))) := by
      simp only [div_eq_mul_inv, _root_.mul_inv_rev]
      ring
    _ = _ := by rw [hwroot]; ring

/-- The real prescribed lift equals the source Kraus sum, not an alternative quantum map. -/
theorem couplingLift_grandKernel_eq_kraus (π : Fin N → ℝ) (w : R → ℝ)
    (F : R → Fin N → Fin N) (hw : ∀ k, 0 ≤ w k) :
    couplingLift π (grandKernel w F) = ∑ k : R, conjBranch (sourceGrandKraus π w F k) := by
  ext A i j
  simp only [couplingLift_grandKernel_apply, LinearMap.sum_apply, Matrix.sum_apply,
    sourceGrandKraus_conj_apply π w F hw, Finset.mul_sum]

/-- Complete positivity is derived from the actual random maps and stationary ratios. -/
theorem grandKernel_lift_completelyPositive (π : Fin N → ℝ) (w : R → ℝ)
    (F : R → Fin N → Fin N) (hw : ∀ k, 0 ≤ w k) :
    CompletelyPositive (couplingLift π (grandKernel w F)) := by
  rw [couplingLift_grandKernel_eq_kraus π w F hw]
  exact Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive.sum fun k _ => completelyPositive_conjBranch (sourceGrandKraus π w F k)

/-- Stationarity of the actual single-copy marginal supplies the classical invariant law. -/
theorem grandKernel_weighted_diagonal_stationarity
    (π : Fin N → ℝ) (w : R → ℝ) (F : R → Fin N → Fin N)
    (hstat : grandMarginal w F *ᵥ π = π) (a b : Fin N) :
    ∑ i : Fin N, π i * grandKernel w F (a, b) (i, i) = if a = b then π a else 0 := by
  apply weighted_diagonal_stationarity_of_classical π (grandMarginal w F) (grandKernel w F)
  · intro i
    exact congrFun hstat i
  · exact grandKernel_diagonal w F

/-- A valid channel from the source random maps, with no assumed CP certificate. -/
noncomputable def grandChannel (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (w : R → ℝ) (F : R → Fin N → Fin N) (hw : ∀ k, 0 ≤ w k)
    (hstat : grandMarginal w F *ᵥ π = π) : QuantumChannel N N :=
  couplingChannel π hπ (grandKernel w F) (grandKernel_lift_completelyPositive π w F hw)
    (grandKernel_weighted_diagonal_stationarity π w F hstat)

end QuantumAlgorithmResearch.CouplingWarmStart
