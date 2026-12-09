import QuantumAlgorithmResearch.CouplingWarmStart.Kernel
import QuantumAlgorithmResearch.CouplingWarmStart.Classical
import Qatlib.Concepts.MixedInstrument.Contraction.ChannelHelpers
set_option backward.isDefEq.respectTransparency false
/-!
# The actual classical coupling bounds the paid preheating law

Frozen supporting contract `SW-CLASSICAL`: from a column-stochastic coupling
matrix `C`, both of its actual marginals `P`, and a stationary probability law
`π`, prove

```
classicalTV (fun a => (P ^ r) a x) π ≤ s
```

whenever every actual off-diagonal mass `survival C r x y` is at most `s`.
No classical mixing inequality is assumed. The proof constructs the joint law
`Σ_y π_y (C^r)_(a,b),(x,y)`, proves both marginals by matrix multiplication,
and proves the coupling inequality for any nonnegative joint matrix.
Absorption is needed to interpret terminal disagreement as a coalescence-time
survival event, but is not needed for this stronger terminal-disagreement
inequality. The same `survival` already used by the quantum lift is consumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QuantumAlgorithmResearch.CouplingWarmStart

open Matrix
open scoped BigOperators

variable {N : ℕ}

/-- The first marginal propagates through the genuine pair-kernel powers. -/
theorem coupling_pow_first_marginal
    (P : Matrix (Fin N) (Fin N) ℝ) (C : CouplingMatrix N)
    (hmarginal : ∀ a i j : Fin N, ∑ b : Fin N, C (a, b) (i, j) = P a i)
    (r : ℕ) (a i j : Fin N) :
    ∑ b : Fin N, (C ^ r) (a, b) (i, j) = (P ^ r) a i := by
  induction r generalizing a i j with
  | zero =>
      by_cases hai : a = i <;>
        simp [pow_zero, Matrix.one_apply, Prod.mk.injEq, hai]
  | succ r ih =>
      simp only [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ih]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hmarginal]

/-- The second marginal propagates through the same powers, not a separate chain. -/
theorem coupling_pow_second_marginal
    (P : Matrix (Fin N) (Fin N) ℝ) (C : CouplingMatrix N)
    (hmarginal : ∀ b i j : Fin N, ∑ a : Fin N, C (a, b) (i, j) = P b j)
    (r : ℕ) (b i j : Fin N) :
    ∑ a : Fin N, (C ^ r) (a, b) (i, j) = (P ^ r) b j := by
  induction r generalizing b i j with
  | zero =>
      by_cases hbj : b = j <;>
        simp [pow_zero, Matrix.one_apply, Prod.mk.injEq, hbj]
  | succ r ih =>
      simp only [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ih]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hmarginal]

/-- A marginal of a stochastic pair kernel is itself column stochastic. -/
theorem classical_column_stochastic_of_marginal
    (P : Matrix (Fin N) (Fin N) ℝ) (C : CouplingMatrix N)
    (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (hmarginal : ∀ a i j : Fin N, ∑ b : Fin N, C (a, b) (i, j) = P a i) :
    P ∈ Matrix.colStochastic ℝ (Fin N) := by
  rw [Matrix.mem_colStochastic_iff_sum]
  constructor
  · intro a i
    rw [← hmarginal a i i]
    exact Finset.sum_nonneg fun b _ => Matrix.nonneg_of_mem_colStochastic hC
  · intro i
    simp_rw [← hmarginal _ i i]
    simpa only [Fintype.sum_prod_type] using Matrix.sum_col_of_mem_colStochastic hC (i, i)

/-- Stationarity propagates by actual powers of the classical matrix. -/
theorem stationary_power_mulVec (P : Matrix (Fin N) (Fin N) ℝ)
    (π : Fin N → ℝ) (hstat : P *ᵥ π = π) (r : ℕ) : P ^ r *ᵥ π = π := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hstat]

/-- Actual joint law from a fixed first state and an independent stationary second state. -/
noncomputable def stationaryCoupledLaw (π : Fin N → ℝ) (C : CouplingMatrix N)
    (r : ℕ) (x : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  fun a b => ∑ y : Fin N, π y * (C ^ r) (a, b) (x, y)

/-- Terminal disagreement mass of a nonnegative joint array. -/
noncomputable def jointOffDiagonal (J : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ q : PairState N, if q.1 ≠ q.2 then J q.1 q.2 else 0

theorem stationaryCoupledLaw_nonneg (π : Fin N → ℝ) (hπ : ∀ y, 0 ≤ π y)
    (C : CouplingMatrix N) (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (r : ℕ) (x a b : Fin N) : 0 ≤ stationaryCoupledLaw π C r x a b := by
  apply Finset.sum_nonneg
  intro y _
  exact mul_nonneg (hπ y)
    (Matrix.nonneg_of_mem_colStochastic (coupling_pow_column_stochastic C hC r))

theorem stationaryCoupledLaw_first_marginal
    (π : Fin N → ℝ) (hsum : ∑ y, π y = 1)
    (P : Matrix (Fin N) (Fin N) ℝ) (C : CouplingMatrix N)
    (hmarginal : ∀ a i j : Fin N, ∑ b : Fin N, C (a, b) (i, j) = P a i)
    (r : ℕ) (x a : Fin N) :
    ∑ b : Fin N, stationaryCoupledLaw π C r x a b = (P ^ r) a x := by
  unfold stationaryCoupledLaw
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, coupling_pow_first_marginal P C hmarginal]
  rw [← Finset.sum_mul, hsum, one_mul]

theorem stationaryCoupledLaw_second_marginal
    (π : Fin N → ℝ) (P : Matrix (Fin N) (Fin N) ℝ) (C : CouplingMatrix N)
    (hmarginal : ∀ b i j : Fin N, ∑ a : Fin N, C (a, b) (i, j) = P b j)
    (hstat : P *ᵥ π = π) (r : ℕ) (x b : Fin N) :
    ∑ a : Fin N, stationaryCoupledLaw π C r x a b = π b := by
  unfold stationaryCoupledLaw
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, coupling_pow_second_marginal P C hmarginal]
  have hs := congrFun (stationary_power_mulVec P π hstat r) b
  simpa only [Matrix.mulVec, dotProduct, mul_comm] using hs

/-- The coupling inequality is proved for the joint matrix; no mixing premise is used. -/
theorem classicalTV_joint_marginals_le (J : Matrix (Fin N) (Fin N) ℝ)
    (hJ : ∀ i j, 0 ≤ J i j) :
    Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV (fun i => ∑ j, J i j) (fun j => ∑ i, J i j) ≤ jointOffDiagonal J := by
  have hpoint (i : Fin N) :
      |(∑ j, J i j) - (∑ j, J j i)| ≤
        ∑ j : Fin N, ((if i ≠ j then J i j else 0) + (if i ≠ j then J j i else 0)) := by
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : i = j
    · subst j
      simp
    · simp only [if_pos hij]
      apply abs_le.2
      constructor <;> linarith [hJ i j, hJ j i]
  have hforward : (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then J i j else 0) =
      jointOffDiagonal J := by
    simp only [jointOffDiagonal, Fintype.sum_prod_type]
  have hreverse : (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then J j i else 0) =
      jointOffDiagonal J := by
    rw [Finset.sum_comm]
    simp only [jointOffDiagonal, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [ne_comm]
  have htotal := Finset.sum_le_sum
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) => hpoint i)
  have hdouble : (∑ i : Fin N, ∑ j : Fin N,
      ((if i ≠ j then J i j else 0) + (if i ≠ j then J j i else 0))) =
      2 * jointOffDiagonal J := by
    simp_rw [Finset.sum_add_distrib]
    rw [hforward, hreverse]
    ring
  rw [hdouble] at htotal
  unfold Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV
  linarith

/-- Mixing over the stationary second input retains exactly the same survival masses. -/
theorem stationaryCoupledLaw_offDiagonal
    (π : Fin N → ℝ) (C : CouplingMatrix N) (r : ℕ) (x : Fin N) :
    jointOffDiagonal (stationaryCoupledLaw π C r x) =
      ∑ y : Fin N, π y * survival C r x y := by
  unfold jointOffDiagonal stationaryCoupledLaw
  calc
    (∑ q : PairState N, if q.1 ≠ q.2 then
        ∑ y : Fin N, π y * (C ^ r) (q.1, q.2) (x, y) else 0) =
        ∑ q : PairState N, ∑ y : Fin N,
          π y * (if q.1 ≠ q.2 then (C ^ r) q (x, y) else 0) := by
      apply Finset.sum_congr rfl
      intro q _
      by_cases hq : q.1 = q.2 <;> simp [hq]
    _ = ∑ y : Fin N, π y * survival C r x y := by
      rw [Finset.sum_comm]
      simp only [survival, Finset.mul_sum]

/-- The genuinely evolved classical preheating law is controlled by this same coupling. -/
theorem classical_preheat_tv_le_survival
    (π : Fin N → ℝ) (hπ : ∀ i, 0 ≤ π i) (hsum : ∑ i, π i = 1)
    (P : Matrix (Fin N) (Fin N) ℝ) (C : CouplingMatrix N)
    (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (hfst : ∀ a i j : Fin N, ∑ b : Fin N, C (a, b) (i, j) = P a i)
    (hsnd : ∀ b i j : Fin N, ∑ a : Fin N, C (a, b) (i, j) = P b j)
    (hstat : P *ᵥ π = π) (r : ℕ) (x : Fin N) (s : ℝ)
    (hs : ∀ y : Fin N, survival C r x y ≤ s) :
    Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV (fun a => (P ^ r) a x) π ≤ s := by
  have hJ := classicalTV_joint_marginals_le (stationaryCoupledLaw π C r x)
    (stationaryCoupledLaw_nonneg π hπ C hC r x)
  simp_rw [stationaryCoupledLaw_first_marginal π hsum P C hfst,
    stationaryCoupledLaw_second_marginal π P C hsnd hstat] at hJ
  apply hJ.trans
  rw [stationaryCoupledLaw_offDiagonal]
  calc
    (∑ y : Fin N, π y * survival C r x y) ≤ ∑ y : Fin N, π y * s :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hs y) (hπ y)
    _ = s := by rw [← Finset.sum_mul, hsum, one_mul]

/-- A literal classical point mass, used to state the paid preparation algorithm. -/
def classicalPointMass (x : Fin N) : Fin N → ℝ := fun i => if i = x then 1 else 0

theorem classicalPointMass_probability (x : Fin N) :
    (∀ i, 0 ≤ classicalPointMass x i) ∧ ∑ i, classicalPointMass x i = 1 := by
  constructor
  · intro i
    unfold classicalPointMass
    split_ifs <;> norm_num
  · simp [classicalPointMass]

/-- A real repeated classical program agrees with the matrix power on its actual input. -/
theorem classicalRun_constant_eq_power (P : Matrix (Fin N) (Fin N) ℝ)
    (p : Fin N → ℝ) (r : ℕ) : classicalRun (fun _ => P) p r = P ^ r *ᵥ p := by
  induction r with
  | zero => simp
  | succ r ih => rw [classicalRun_succ, ih, pow_succ', Matrix.mulVec_mulVec]

@[simp] theorem mulVec_classicalPointMass (P : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N) : P *ᵥ classicalPointMass x = fun i => P i x := by
  ext i
  simp [Matrix.mulVec, dotProduct, classicalPointMass, mul_ite]

/-- The same theorem written as `P^r δ_x`, rather than an abstract warm law. -/
theorem classical_preheat_pointMass_tv_le_survival
    (π : Fin N → ℝ) (hπ : ∀ i, 0 ≤ π i) (hsum : ∑ i, π i = 1)
    (P : Matrix (Fin N) (Fin N) ℝ) (C : CouplingMatrix N)
    (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (hfst : ∀ a i j : Fin N, ∑ b : Fin N, C (a, b) (i, j) = P a i)
    (hsnd : ∀ b i j : Fin N, ∑ a : Fin N, C (a, b) (i, j) = P b j)
    (hstat : P *ᵥ π = π) (r : ℕ) (x : Fin N) (s : ℝ)
    (hs : ∀ y : Fin N, survival C r x y ≤ s) :
    Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV (P ^ r *ᵥ classicalPointMass x) π ≤ s := by
  rw [mulVec_classicalPointMass]
  exact classical_preheat_tv_le_survival π hπ hsum P C hC hfst hsnd hstat r x s hs

end QuantumAlgorithmResearch.CouplingWarmStart
