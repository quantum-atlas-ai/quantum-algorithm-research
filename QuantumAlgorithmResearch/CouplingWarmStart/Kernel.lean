import Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# The prescribed coupling lift and its stationary diagonal input

Frozen contract `SW-KERNEL`: `C` is a real, column-stochastic matrix on pairs
of states. Its row is the output pair and its column is the input pair.
`couplingLift π C` is the stationary-weighted adjoint map from Temme--Wocjan,
arXiv:2504.02651v2, Definition 6 (not a newly selected state-preparation map).
For strictly positive `π`, its actual powers are proved equal to the lift of
`C ^ m`. Their action on `stationaryDiagonal π` is then computed from the
actual diagonal mass of `C ^ m`. The off-diagonal mass `survival` is a sum of
entries of that power, not a hypothesis about the quantum output.

Complete positivity is an explicit legality assumption on this prescribed
linear map. Trace preservation is proved from weighted diagonal stationarity,
which is also derived from the classical stationary law and diagonal coupling
identity. No convergence inequality, output identity, or qsample oracle is a
field of the input.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QuantumAlgorithmResearch.CouplingWarmStart

open Matrix
open scoped BigOperators ComplexOrder

variable {N : ℕ}

abbrev PairState (N : ℕ) := Fin N × Fin N
abbrev CouplingMatrix (N : ℕ) := Matrix (PairState N) (PairState N) ℝ

noncomputable section

/-- The square-root stationary amplitude, not a preparation oracle. -/
def stationaryAmplitude (π : Fin N → ℝ) (i : Fin N) : ℂ :=
  (Real.sqrt (π i) : ℂ)

/-- The scalar similarity weight of a matrix coordinate. -/
def stationaryWeight (π : Fin N → ℝ) (i j : Fin N) : ℂ :=
  stationaryAmplitude π i * stationaryAmplitude π j

/-- The classical stationary distribution loaded incoherently. -/
def stationaryDiagonal (π : Fin N → ℝ) : Operator N :=
  Matrix.diagonal fun i => (π i : ℂ)

/-- The pure square-root target as a matrix, without a preparation assumption. -/
def qsampleMatrix (π : Fin N → ℝ) : Operator N := stationaryWeight π

/-- The original stationary-weighted *adjoint* lift, on the full matrix space. -/
def couplingLift (π : Fin N → ℝ) (C : CouplingMatrix N) :
    Operator N →ₗ[ℂ] Operator N where
  toFun A i j := stationaryWeight π i j *
    ∑ q : PairState N, (C q (i, j) : ℂ) * (A q.1 q.2 / stationaryWeight π q.1 q.2)
  map_add' A B := by
    ext i j
    simp [add_div, mul_add, Finset.sum_add_distrib]
  map_smul' z A := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_div_assoc, mul_left_comm (C _ _ : ℂ) z,
      ← Finset.mul_sum]
    ring

/-- Repeated application of the actual linear map, rather than an assigned output. -/
def couplingIterate (π : Fin N → ℝ) (C : CouplingMatrix N)
    (m : ℕ) (A : Operator N) : Operator N := (couplingLift π C ^ m) A

/-- The classical non-coalescence mass after `m` steps of this same coupling. -/
def survival (C : CouplingMatrix N) (m : ℕ) (i j : Fin N) : ℝ :=
  ∑ q : PairState N, if q.1 ≠ q.2 then (C ^ m) q (i, j) else 0

@[simp] theorem couplingLift_apply (π : Fin N → ℝ) (C : CouplingMatrix N)
    (A : Operator N) (i j : Fin N) :
    couplingLift π C A i j = stationaryWeight π i j *
      ∑ q : PairState N, (C q (i, j) : ℂ) *
        (A q.1 q.2 / stationaryWeight π q.1 q.2) := rfl

theorem stationaryWeight_ne_zero (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (i j : Fin N) : stationaryWeight π i j ≠ 0 := by
  unfold stationaryWeight stationaryAmplitude
  exact mul_ne_zero (by exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (hπ i))))
    (by exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (hπ j))))

@[simp] theorem stationaryWeight_diag (π : Fin N → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (i : Fin N) : stationaryWeight π i i = (π i : ℂ) := by
  simp only [stationaryWeight, stationaryAmplitude, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (hπ i)]

@[simp] theorem stationaryDiagonal_div_weight (π : Fin N → ℝ)
    (hπ : ∀ i, 0 < π i) (i j : Fin N) :
    stationaryDiagonal π i j / stationaryWeight π i j = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    rw [stationaryWeight_diag π (fun i => (hπ i).le)]
    simp [stationaryDiagonal, ne_of_gt (hπ i)]
  · simp [stationaryDiagonal, h]

theorem couplingLift_one (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i) :
    couplingLift π (1 : CouplingMatrix N) = LinearMap.id := by
  ext A i j
  simp only [couplingLift_apply, Matrix.one_apply, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, LinearMap.id_apply]
  exact mul_div_cancel₀ _ (stationaryWeight_ne_zero π hπ i j)

/-- Different classical kernels compose in the reverse order under the adjoint lift. -/
theorem couplingLift_mul (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (C D : CouplingMatrix N) :
    couplingLift π (C * D) = (couplingLift π D).comp (couplingLift π C) := by
  ext A i j
  simp only [LinearMap.comp_apply, couplingLift_apply, Matrix.mul_apply,
    Complex.ofReal_sum, Complex.ofReal_mul]
  simp_rw [mul_div_cancel_left₀ _ (stationaryWeight_ne_zero π hπ _ _)]
  congr 1
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- The powers of the prescribed lift are the lifts of the actual coupling powers. -/
theorem couplingLift_pow (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (C : CouplingMatrix N) (m : ℕ) :
    couplingLift π C ^ m = couplingLift π (C ^ m) := by
  induction m with
  | zero => simpa only [pow_zero, Module.End.one_eq_id] using (couplingLift_one π hπ).symm
  | succ m ih =>
      rw [pow_succ', ih, pow_succ, couplingLift_mul π hπ]
      rfl

theorem couplingIterate_eq_function_iterate (π : Fin N → ℝ)
    (C : CouplingMatrix N) (m : ℕ) (A : Operator N) :
    couplingIterate π C m A = ((couplingLift π C : Operator N → Operator N)^[m]) A :=
  Module.End.pow_apply _ _ _

theorem couplingIterate_eq_lift_pow (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (C : CouplingMatrix N) (m : ℕ) (A : Operator N) :
    couplingIterate π C m A = couplingLift π (C ^ m) A := by
  rw [couplingIterate, couplingLift_pow π hπ]

/-- Exact all-step stationary-diagonal output in terms of coalesced classical mass. -/
theorem iterate_stationaryDiagonal_apply (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (C : CouplingMatrix N) (m : ℕ) (i j : Fin N) :
    couplingIterate π C m (stationaryDiagonal π) i j =
      stationaryWeight π i j * ((∑ a : Fin N, (C ^ m) (a, a) (i, j) : ℝ) : ℂ) := by
  rw [couplingIterate_eq_lift_pow π hπ, couplingLift_apply]
  simp_rw [stationaryDiagonal_div_weight π hπ]
  simp [Fintype.sum_prod_type, mul_ite, ← Complex.ofReal_sum]

@[simp] theorem couplingIterate_zero (π : Fin N → ℝ) (C : CouplingMatrix N)
    (A : Operator N) : couplingIterate π C 0 A = A := rfl

@[simp] theorem couplingIterate_succ (π : Fin N → ℝ) (C : CouplingMatrix N)
    (m : ℕ) (A : Operator N) :
    couplingIterate π C (m + 1) A = couplingLift π C (couplingIterate π C m A) := by
  simp only [couplingIterate, pow_succ', Module.End.mul_apply]

/-- Column stochasticity alone makes the square-root target a fixed point of the lift. -/
theorem couplingLift_qsampleMatrix (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (C : CouplingMatrix N) (hC : C ∈ Matrix.colStochastic ℝ (PairState N)) :
    couplingLift π C (qsampleMatrix π) = qsampleMatrix π := by
  ext i j
  simp [couplingLift_apply, qsampleMatrix, stationaryWeight_ne_zero π hπ,
    ← Complex.ofReal_sum, Matrix.sum_col_of_mem_colStochastic hC]

/-- Column stochasticity propagates to every actual matrix power. -/
theorem coupling_pow_column_stochastic (C : CouplingMatrix N)
    (hC : C ∈ Matrix.colStochastic ℝ (PairState N)) (m : ℕ) :
    C ^ m ∈ Matrix.colStochastic ℝ (PairState N) :=
  (Matrix.colStochastic ℝ (PairState N)).pow_mem hC m

theorem survival_nonneg (C : CouplingMatrix N)
    (hC : C ∈ Matrix.colStochastic ℝ (PairState N)) (m : ℕ) (i j : Fin N) :
    0 ≤ survival C m i j := by
  apply Finset.sum_nonneg
  intro q _
  split_ifs
  · exact Matrix.nonneg_of_mem_colStochastic (coupling_pow_column_stochastic C hC m)
  · exact le_rfl

theorem survival_le_one (C : CouplingMatrix N)
    (hC : C ∈ Matrix.colStochastic ℝ (PairState N)) (m : ℕ) (i j : Fin N) :
    survival C m i j ≤ 1 := by
  have hm := coupling_pow_column_stochastic C hC m
  rw [← Matrix.sum_col_of_mem_colStochastic hm (i, j)]
  apply Finset.sum_le_sum
  intro q _
  split_ifs
  · exact le_rfl
  · exact Matrix.nonneg_of_mem_colStochastic hm

/-- Diagonal absorption propagates under genuine matrix multiplication. -/
theorem coupling_pow_diagonal_absorbing (C : CouplingMatrix N)
    (habs : ∀ (a b i : Fin N), a ≠ b → C (a, b) (i, i) = 0)
    (m : ℕ) (a b i : Fin N) (hab : a ≠ b) : (C ^ m) (a, b) (i, i) = 0 := by
  induction m generalizing a b i with
  | zero =>
      simp only [pow_zero, Matrix.one_apply]
      split_ifs with h
      · have ha := congrArg Prod.fst h
        have hb := congrArg Prod.snd h
        exact (hab (ha.trans hb.symm)).elim
      · rfl
  | succ m ih =>
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro q _
      rcases q with ⟨q₁, q₂⟩
      by_cases hq : q₁ = q₂
      · subst q₂
        rw [ih a b q₁ hab, zero_mul]
      · rw [habs q₁ q₂ i hq, mul_zero]

theorem survival_diagonal_zero (C : CouplingMatrix N)
    (habs : ∀ (a b i : Fin N), a ≠ b → C (a, b) (i, i) = 0)
    (m : ℕ) (i : Fin N) : survival C m i i = 0 := by
  apply Finset.sum_eq_zero
  intro q _
  split_ifs with hq
  · exact coupling_pow_diagonal_absorbing C habs m q.1 q.2 i hq
  · rfl

theorem diagonal_mass_add_survival (C : CouplingMatrix N)
    (hC : C ∈ Matrix.colStochastic ℝ (PairState N)) (m : ℕ) (i j : Fin N) :
    (∑ a : Fin N, (C ^ m) (a, a) (i, j)) + survival C m i j = 1 := by
  have hd : (∑ q : PairState N, if q.1 = q.2 then (C ^ m) q (i, j) else 0) =
      ∑ a : Fin N, (C ^ m) (a, a) (i, j) := by
    simp [Fintype.sum_prod_type]
  rw [← hd, survival, ← Finset.sum_add_distrib]
  calc
    (∑ q : PairState N,
        ((if q.1 = q.2 then (C ^ m) q (i, j) else 0) +
        (if q.1 ≠ q.2 then (C ^ m) q (i, j) else 0))) =
        ∑ q : PairState N, (C ^ m) q (i, j) := by
      apply Finset.sum_congr rfl
      intro q _
      by_cases hq : q.1 = q.2 <;> simp [hq]
    _ = 1 := Matrix.sum_col_of_mem_colStochastic
      (coupling_pow_column_stochastic C hC m) (i, j)

/-- The survival representation is derived, not included in the channel assumptions. -/
theorem iterate_stationaryDiagonal_survival (π : Fin N → ℝ)
    (hπ : ∀ i, 0 < π i) (C : CouplingMatrix N)
    (hC : C ∈ Matrix.colStochastic ℝ (PairState N)) (m : ℕ) (i j : Fin N) :
    couplingIterate π C m (stationaryDiagonal π) i j =
      stationaryWeight π i j * ((1 - survival C m i j : ℝ) : ℂ) := by
  rw [iterate_stationaryDiagonal_apply π hπ]
  congr 2
  exact eq_sub_of_add_eq (diagonal_mass_add_survival C hC m i j)

/-- The pure target minus the genuine output has the nonnegative survival entries. -/
theorem target_sub_iterate_apply (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (C : CouplingMatrix N) (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (m : ℕ) (i j : Fin N) :
    (qsampleMatrix π - couplingIterate π C m (stationaryDiagonal π)) i j =
      stationaryWeight π i j * (survival C m i j : ℂ) := by
  simp only [Matrix.sub_apply, qsampleMatrix, iterate_stationaryDiagonal_survival π hπ C hC,
    Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- The invariant classical diagonal law is the exact condition needed for TP. -/
theorem couplingLift_tracePreserving (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (C : CouplingMatrix N)
    (hstat : ∀ a b : Fin N, ∑ i : Fin N, π i * C (a, b) (i, i) =
      if a = b then π a else 0) : TracePreserving (couplingLift π C) := by
  intro A
  simp only [Matrix.trace, Matrix.diag, couplingLift_apply,
    stationaryWeight_diag π (fun i => (hπ i).le), Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sum, hstat]
  simp [Fintype.sum_prod_type, stationaryWeight_diag π (fun i => (hπ i).le),
    apply_ite Complex.ofReal, ite_mul, mul_div_cancel₀, ne_of_gt (hπ _)]

/-- Marginal correctness and absorption give the exact transition on diagonal pairs. -/
theorem diagonal_coupling_of_absorbing_marginal
    (P : Matrix (Fin N) (Fin N) ℝ) (C : CouplingMatrix N)
    (hmarginal : ∀ a i j : Fin N, ∑ b : Fin N, C (a, b) (i, j) = P a i)
    (habs : ∀ (a b i : Fin N), a ≠ b → C (a, b) (i, i) = 0)
    (a b i : Fin N) : C (a, b) (i, i) = if a = b then P a i else 0 := by
  by_cases hab : a = b
  · subst b
    rw [if_pos rfl, ← hmarginal a i i]
    symm
    apply Finset.sum_eq_single a
    · intro b _ hba
      exact habs a b i (Ne.symm hba)
    · simp
  · simp [hab, habs a b i hab]

/-- Derive weighted diagonal stationarity from the classical stationary equation. -/
theorem weighted_diagonal_stationarity_of_classical
    (π : Fin N → ℝ) (P : Matrix (Fin N) (Fin N) ℝ) (C : CouplingMatrix N)
    (hstat : ∀ a : Fin N, ∑ i : Fin N, P a i * π i = π a)
    (hdiag : ∀ a b i : Fin N, C (a, b) (i, i) = if a = b then P a i else 0)
    (a b : Fin N) :
    ∑ i : Fin N, π i * C (a, b) (i, i) = if a = b then π a else 0 := by
  by_cases hab : a = b
  · subst b
    simpa [hdiag, mul_comm] using hstat a
  · simp [hdiag, hab]

/-- Only actual CP legality and classical stationarity are packaged as a channel. -/
def couplingChannel (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (C : CouplingMatrix N) (hCP : CompletelyPositive (couplingLift π C))
    (hstat : ∀ a b : Fin N, ∑ i : Fin N, π i * C (a, b) (i, i) =
      if a = b then π a else 0) : QuantumChannel N N where
  map := couplingLift π C
  completelyPositive := hCP
  tracePreserving := couplingLift_tracePreserving π hπ C hstat

/-- The algebraic qsample matrix agrees with the library's actual pure outer product. -/
theorem qsampleMatrix_eq_outerProduct (π : Fin N → ℝ) :
    qsampleMatrix π = outerProduct (stationaryAmplitude π) := by
  ext i j
  simp [qsampleMatrix, stationaryWeight, stationaryAmplitude, outerProduct]

theorem stationaryAmplitude_normalized (π : Fin N → ℝ)
    (hπ : ∀ i, 0 ≤ π i) (hsum : ∑ i, π i = 1) :
    Qatlib.Foundations.PureStateMath.Normalized (stationaryAmplitude π) := by
  simpa [Qatlib.Foundations.PureStateMath.Normalized, stationaryAmplitude, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hπ _)] using hsum

/-- Actual loading of a normalized nonnegative distribution is a density matrix. -/
theorem stationaryDiagonal_density (π : Fin N → ℝ)
    (hπ : ∀ i, 0 ≤ π i) (hsum : ∑ i, π i = 1) :
    IsDensityOperator (stationaryDiagonal π) := by
  constructor
  · rw [stationaryDiagonal, Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast hπ i
  · simp only [stationaryDiagonal, Matrix.trace_diagonal,
      ← Complex.ofReal_sum, hsum, Complex.ofReal_one]

/-- The exact iterated map preserves physical states by its proved TP and input CP legality. -/
theorem couplingIterate_preservesDensity (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (C : CouplingMatrix N) (hCP : CompletelyPositive (couplingLift π C))
    (hstat : ∀ a b : Fin N, ∑ i : Fin N, π i * C (a, b) (i, i) =
      if a = b then π a else 0)
    (m : ℕ) (A : Operator N) (hA : IsDensityOperator A) :
    IsDensityOperator (couplingIterate π C m A) := by
  induction m with
  | zero => exact hA
  | succ m ih =>
      rw [couplingIterate_succ]
      exact (couplingChannel π hπ C hCP hstat).preservesDensity ih

@[simp] theorem stationaryAmplitude_norm (π : Fin N → ℝ) (i : Fin N) :
    ‖stationaryAmplitude π i‖ = Real.sqrt (π i) := by
  simp [stationaryAmplitude, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Reality of the error is proved from the actual classical entries. -/
theorem target_sub_iterate_im (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (C : CouplingMatrix N) (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (m : ℕ) (i j : Fin N) :
    ((qsampleMatrix π - couplingIterate π C m (stationaryDiagonal π)) i j).im = 0 := by
  rw [target_sub_iterate_apply π hπ C hC]
  simp [stationaryWeight, stationaryAmplitude]

/-- Entrywise nonnegativity is not confused with a Loewner-order inequality. -/
theorem target_sub_iterate_re_nonneg (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (C : CouplingMatrix N) (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (m : ℕ) (i j : Fin N) :
    0 ≤ ((qsampleMatrix π - couplingIterate π C m (stationaryDiagonal π)) i j).re := by
  rw [target_sub_iterate_apply π hπ C hC]
  simp only [stationaryWeight, stationaryAmplitude, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (survival_nonneg C hC m i j)

/-- A classical survival envelope supplies the genuine matrix entries needed by the spectral lemma. -/
theorem target_sub_iterate_entrywise_bound (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (C : CouplingMatrix N) (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (m : ℕ) (s : ℝ) (hs : ∀ i j : Fin N, survival C m i j ≤ s) (i j : Fin N) :
    ((qsampleMatrix π - couplingIterate π C m (stationaryDiagonal π)) i j).re ≤
      s * ‖stationaryAmplitude π i‖ * ‖stationaryAmplitude π j‖ := by
  rw [target_sub_iterate_apply π hπ C hC]
  simp only [stationaryWeight, stationaryAmplitude, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  calc
    Real.sqrt (π i) * Real.sqrt (π j) * survival C m i j ≤
        Real.sqrt (π i) * Real.sqrt (π j) * s :=
      mul_le_mul_of_nonneg_left (hs i j)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = s * ‖(Real.sqrt (π i) : ℂ)‖ * ‖(Real.sqrt (π j) : ℂ)‖ := by
      simp only [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      ring

end

end QuantumAlgorithmResearch.CouplingWarmStart
