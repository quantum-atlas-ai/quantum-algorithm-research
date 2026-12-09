import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralWeightedChannel
/-!
# The original general-source lift and its classical pair survival

The pair observable uses the forward classical array `C a b x y`, whereas
the weighted quantum matrix has output indices `x,y` and summed input indices
`a,b`. The identities below retain this direction, including time zero.
They use no CP or convergence certificate. Positivity of arbitrary iterated
inputs, physical execution and preparation of the stationary diagonal are
separate obligations.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.SourcePair

set_option autoImplicit false
open scoped BigOperators Classical ComplexOrder

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Survival of inequality under the SAME prescribed classical coupling. -/
noncomputable def survival (S : CouplingSource Ω) : ℕ → Ω → Ω → ℝ
  | 0, x, y => if x = y then 0 else 1
  | t + 1, x, y => ∑ a, ∑ b, S.coupling a b x y * survival S t a b

theorem survival_bounds (S : CouplingSource Ω) (t : ℕ) (x y : Ω) :
    0 ≤ survival S t x y ∧ survival S t x y ≤ 1 := by
  induction t generalizing x y with
  | zero => simp only [survival]; split_ifs <;> norm_num
  | succ t ih =>
    constructor
    · apply Finset.sum_nonneg
      intro a _
      apply Finset.sum_nonneg
      intro b _
      exact mul_nonneg (S.nonneg a b x y) (ih a b).1
    · calc
        survival S (t+1) x y ≤ ∑ a, ∑ b, S.coupling a b x y * 1 := by
          apply Finset.sum_le_sum
          intro a _
          apply Finset.sum_le_sum
          intro b _
          exact mul_le_mul_of_nonneg_left (ih a b).2 (S.nonneg a b x y)
        _ = 1 := by simpa only [mul_one] using source_coupling_sum (S:=S) x y

theorem survival_diagonal (S : CouplingSource Ω) (t : ℕ) (x : Ω) :
    survival S t x x = 0 := by
  induction t generalizing x with
  | zero => simp [survival]
  | succ t ih =>
    rw [survival]
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    by_cases hab : a = b
    · subst b
      rw [ih]
      exact mul_zero _
    · rw [S.absorbing, if_neg hab, zero_mul]

variable {S : CouplingSource Ω} (π : StationaryLaw S)

/-- The true stationary diagonal, not its coherent qsample projector. -/
noncomputable def diagonal : Matrix Ω Ω ℂ :=
  Matrix.diagonal (fun x => (π.prob x : ℂ))

theorem diagonal_trace : Matrix.trace (diagonal π) = 1 := by
  simpa only [diagonal, Matrix.trace_diagonal, ← Complex.ofReal_sum,
    Complex.ofReal_one] using congrArg Complex.ofReal π.normalized

theorem diagonal_posSemidef : (diagonal π).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro x
  change (0 : ℂ) ≤ (π.prob x : ℂ)
  exact_mod_cast (π.positive x).le

theorem iterate_trace (t : ℕ) (A : Matrix Ω Ω ℂ) :
    Matrix.trace (((weightedLift S π)^[t]) A) = Matrix.trace A := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', weightedLift_trace, ih]

/-- All entries of the actual lift power applied to its stationary diagonal.
No transpose, reversibility assumption or new quantum map is used. -/
theorem diagonal_entry (t : ℕ) (x y : Ω) :
    ((weightedLift S π)^[t]) (diagonal π) x y =
      sourceAmplitude π x * sourceAmplitude π y *
        ((1 - survival S t x y : ℝ) : ℂ) := by
  induction t generalizing x y with
  | zero =>
    by_cases h : x = y
    · subst y
      simp [diagonal, survival, ← pow_two]
    · simp [diagonal, survival, h]
  | succ t ih =>
    have term (a b : Ω) :
        (sourceAmplitude π x * sourceAmplitude π y /
          (sourceAmplitude π a * sourceAmplitude π b)) * (S.coupling a b x y : ℂ) *
          (sourceAmplitude π a * sourceAmplitude π b *
            ((1 - survival S t a b : ℝ) : ℂ)) =
        sourceAmplitude π x * sourceAmplitude π y *
          ((S.coupling a b x y * (1 - survival S t a b) : ℝ) : ℂ) := by
      push_cast
      field_simp [sourceAmplitude_ne_zero]
    have hsum : (∑ a, ∑ b, S.coupling a b x y * (1 - survival S t a b)) =
        1 - survival S (t+1) x y := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [source_coupling_sum (S:=S) x y]
      rfl
    rw [Function.iterate_succ_apply']
    change (∑ a, ∑ b,
      (sourceAmplitude π x * sourceAmplitude π y /
        (sourceAmplitude π a * sourceAmplitude π b)) * (S.coupling a b x y : ℂ) *
        (((weightedLift S π)^[t]) (diagonal π)) a b) = _
    simp_rw [ih, term]
    simp only [← Finset.mul_sum, ← Complex.ofReal_sum, hsum]

private theorem target_trace_entries (A : Matrix Ω Ω ℂ) :
    Matrix.trace (sourceTarget π * A) =
      ∑ x, ∑ y, sourceAmplitude π x * sourceAmplitude π y * A x y := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    sourceTarget, sourceAmplitude_star]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- The target overlap is one minus the stationary average survival of the
same forward classical pair chain, at every time including zero. -/
theorem target_overlap (t : ℕ) :
    Matrix.trace (sourceTarget π * ((weightedLift S π)^[t]) (diagonal π)) =
      ((1 - ∑ x, ∑ y, π.prob x * π.prob y * survival S t x y : ℝ) : ℂ) := by
  have hnorm : (∑ x, ∑ y, π.prob x * π.prob y) = 1 := by
    simp_rw [← Finset.mul_sum, π.normalized, mul_one]
    exact π.normalized
  have hsum : (∑ x, ∑ y, π.prob x * π.prob y * (1 - survival S t x y)) =
      1 - ∑ x, ∑ y, π.prob x * π.prob y * survival S t x y := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [hnorm]
  rw [target_trace_entries]
  simp_rw [diagonal_entry]
  have term (x y : Ω) :
      sourceAmplitude π x * sourceAmplitude π y *
        (sourceAmplitude π x * sourceAmplitude π y *
          ((1 - survival S t x y : ℝ) : ℂ)) =
      ((π.prob x * π.prob y * (1 - survival S t x y) : ℝ) : ℂ) := by
    calc
      _ = sourceAmplitude π x ^ 2 * sourceAmplitude π y ^ 2 *
          ((1 - survival S t x y : ℝ) : ℂ) := by ring
      _ = _ := by rw [sourceAmplitude_sq, sourceAmplitude_sq]; push_cast; rfl
  simp_rw [term]
  simp only [← Complex.ofReal_sum]
  rw [hsum]

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.SourcePair
