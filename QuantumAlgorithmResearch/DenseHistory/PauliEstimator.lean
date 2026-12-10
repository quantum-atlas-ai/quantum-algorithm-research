import QuantumAlgorithmResearch.DenseHistory.DensityEvolution
import QuantumAlgorithmResearch.DenseHistory.ClockReadout
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.MonteCarloMean.FinDistBounds.Estimator
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-! Actual fair X/Y measurement on a center qubit and an arbitrary finite
sector/environment register. The Born law, readout and concentration all refer
to the same fixed basis gates; no supplied unbiasedness assumption is used. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

open Qatlib Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Pauli Y in the existing Bool computational basis. -/
noncomputable def pauliY : Matrix Bool Bool ℂ :=
  Complex.I • (PauliX * PauliZ)

/-- The fixed inverse phase gate used before a Y measurement. -/
noncomputable def phaseSdag : Matrix Bool Bool ℂ :=
  Matrix.diagonal (fun z : Bool => if z then -Complex.I else 1)

/-- False selects X; true selects Y. Execution of H*S† first applies S†. -/
noncomputable def fairPauliBasis (a : Bool) : Matrix Bool Bool ℂ :=
  if a then Hadamard * phaseSdag else Hadamard

/-- The actual state after the chosen single-center-qubit basis change. -/
noncomputable def fairPauliState (a : Bool) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × C)) :
    Qatlib.Foundations.PureStateMath.QState (Bool × C) :=
  ApplyGate (TensorGate (fairPauliBasis a) (1 : Matrix C C ℂ)) ψ

private theorem phaseSdag_unitary : phaseSdag ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  cases i <;> cases j <;>
    simp [phaseSdag, Matrix.mul_apply, Matrix.diagonal_apply]

private theorem fairPauliBasis_unitary (a : Bool) :
    fairPauliBasis a ∈ Matrix.unitaryGroup Bool ℂ := by
  cases a
  · exact hadamard_unitary
  · exact Submonoid.mul_mem _ hadamard_unitary phaseSdag_unitary

private theorem fairPauliState_normalized (a : Bool) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × C))
    (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) : Qatlib.Foundations.PureStateMath.Normalized (fairPauliState a ψ) :=
  normalized_applyGate
    (tensorGate_unitary (fairPauliBasis_unitary a) (Submonoid.one_mem _)) hψ

/-- A real finite probability law from the chosen axis and the same state's
actual Born readout. Each axis has probability exactly one half. -/
noncomputable def fairPauliLaw (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × C)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    FinDist (Bool × (Bool × C)) where
  prob o := BornProb (fairPauliState o.1 ψ) o.2 / 2
  nonneg o := div_nonneg (bornProb_nonneg _ _) (by norm_num)
  sum_one := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp_rw [← Finset.sum_div,
      bornProb_sum_eq_one (fairPauliState_normalized _ ψ hψ)]
    norm_num

/-- The signed, sector-weighted outcome, with false the +1 computational result. -/
noncomputable def pauliScore (c d : C → ℝ) (o : Bool × (Bool × C)) : ℝ :=
  if o.1 then -2 * d o.2.2 * (if o.2.1 then -1 else 1)
  else 2 * c o.2.2 * (if o.2.1 then -1 else 1)

/-- The real target observable actually read by the fair-axis estimator. -/
noncomputable def integratedPauli (c d : C → ℝ) :
    Matrix (Bool × C) (Bool × C) ℂ :=
  Matrix.blockDiagonal (fun j => (c j : ℂ) • PauliX - (d j : ℂ) • pauliY)

private theorem fairPauliState_apply (a z : Bool) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × C)) (j : C) :
    fairPauliState a ψ (z,j) = ∑ u : Bool, fairPauliBasis a z u * ψ (u,j) := by
  simp [fairPauliState, ApplyGate, TensorGate, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.one_apply]

private theorem sqrt_two_inverse_normSq :
    Complex.normSq ((Real.sqrt 2 : ℂ)⁻¹) = 1/2 := by
  rw [Complex.normSq_inv, Complex.normSq_ofReal, ← sq,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem fairPauliState_false (a : Bool) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × C)) (j : C) :
    fairPauliState a ψ (false,j) = (Real.sqrt 2 : ℂ)⁻¹ *
      (ψ (false,j) + (if a then -Complex.I else 1) * ψ (true,j)) := by
  rw [fairPauliState_apply]
  cases a <;>
    simp [fairPauliBasis, Hadamard, phaseSdag, Matrix.mul_apply,
      Matrix.diagonal_apply] <;> ring

private theorem fairPauliState_true (a : Bool) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × C)) (j : C) :
    fairPauliState a ψ (true,j) = (Real.sqrt 2 : ℂ)⁻¹ *
      (ψ (false,j) - (if a then -Complex.I else 1) * ψ (true,j)) := by
  rw [fairPauliState_apply]
  cases a <;>
    simp [fairPauliBasis, Hadamard, phaseSdag, Matrix.mul_apply,
      Matrix.diagonal_apply] <;> ring

private theorem fairPauliBorn_false (a : Bool) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × C)) (j : C) :
    BornProb (fairPauliState a ψ) (false,j) = (1/2) *
      Complex.normSq (ψ (false,j) + (if a then -Complex.I else 1) * ψ (true,j)) := by
  rw [BornProb, fairPauliState_false, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_mul, sqrt_two_inverse_normSq]

private theorem fairPauliBorn_true (a : Bool) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × C)) (j : C) :
    BornProb (fairPauliState a ψ) (true,j) = (1/2) *
      Complex.normSq (ψ (false,j) - (if a then -Complex.I else 1) * ψ (true,j)) := by
  rw [BornProb, fairPauliState_true, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_mul, sqrt_two_inverse_normSq]

private theorem fairPauliBorn_difference (a : Bool) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × C)) (j : C) :
    BornProb (fairPauliState a ψ) (false,j) -
      BornProb (fairPauliState a ψ) (true,j) =
      if a then 2 * (star (ψ (false,j)) * ψ (true,j)).im
      else 2 * (star (ψ (false,j)) * ψ (true,j)).re := by
  rw [fairPauliBorn_false, fairPauliBorn_true]
  cases a <;>
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

private theorem fairPauliBorn_sum (a : Bool) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × C)) (j : C) :
    (∑ z : Bool, BornProb (fairPauliState a ψ) (z,j)) =
      ∑ z : Bool, BornProb ψ (z,j) := by
  rw [Fintype.sum_bool, Fintype.sum_bool, fairPauliBorn_false, fairPauliBorn_true]
  cases a <;>
    simp [BornProb, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im] <;> ring

private theorem integratedPauli_trace (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × C)) (c d : C → ℝ) :
    (Matrix.trace (integratedPauli c d * ketDensity ψ)).re =
      ∑ j, (2 * c j * (star (ψ (false,j)) * ψ (true,j)).re -
        2 * d j * (star (ψ (false,j)) * ψ (true,j)).im) := by
  rw [integratedPauli, clock_readout_trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Matrix.trace, Matrix.mul_apply, pauliY,
    PauliX, PauliZ, permMatrix, ketDensity, Matrix.submatrix_apply,
    Complex.mul_re, Complex.mul_im]
  ring

/-- Actual gate/Born calculation of the mean, with no supplied target equality. -/
theorem fair_pauli_mean (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × C)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (c d : C → ℝ) :
    (fairPauliLaw ψ hψ).expect (pauliScore c d) =
      (Matrix.trace (integratedPauli c d * ketDensity ψ)).re := by
  rw [integratedPauli_trace]
  simp only [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.expect, fairPauliLaw, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_bool]
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hx := fairPauliBorn_difference false ψ j
  have hy := fairPauliBorn_difference true ψ j
  simp only [Bool.false_eq_true, if_false, if_true] at hx hy
  simp only [pauliScore, if_false, if_true, Bool.false_eq_true]
  calc
    _ = c j * (BornProb (fairPauliState false ψ) (false,j) -
          BornProb (fairPauliState false ψ) (true,j)) -
        d j * (BornProb (fairPauliState true ψ) (false,j) -
          BornProb (fairPauliState true ψ) (true,j)) := by ring
    _ = _ := by rw [hx, hy]; ring

private theorem fair_pauli_second_moment (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × C))
    (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (c d : C → ℝ) :
    (fairPauliLaw ψ hψ).expect (fun o => (pauliScore c d o)^2) =
      2 * ∑ j, (∑ z : Bool, BornProb ψ (z,j)) * (c j^2 + d j^2) := by
  simp only [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.expect, fairPauliLaw, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_bool]
  simp_rw [← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hx := fairPauliBorn_sum false ψ j
  have hy := fairPauliBorn_sum true ψ j
  simp only [Fintype.sum_bool] at hx hy
  simp only [pauliScore, if_false, if_true, Bool.false_eq_true]
  calc
    _ = 2 * (c j^2 * (BornProb (fairPauliState false ψ) (true,j) +
          BornProb (fairPauliState false ψ) (false,j)) +
        d j^2 * (BornProb (fairPauliState true ψ) (true,j) +
          BornProb (fairPauliState true ψ) (false,j))) := by ring
    _ = _ := by rw [hx, hy]; ring

private theorem variance_le_second {X : Type*} [Fintype X] [DecidableEq X]
    (p : FinDist X) (f : X → ℝ) : p.variance f ≤ p.expect (fun x => (f x)^2) := by
  set μ := p.expect f with hμ
  have hsum : (∑ x, p.prob x * f x) = μ := hμ.symm
  have hform : p.variance f = p.expect (fun x => (f x)^2) - μ^2 := by
    show (∑ x, p.prob x * (f x-μ)^2) = (∑ x, p.prob x*(f x)^2)-μ^2
    have hp (x : X) : p.prob x*(f x-μ)^2 =
        p.prob x*(f x)^2-(2*μ)*(p.prob x*f x)+p.prob x*μ^2 := by ring
    rw [Finset.sum_congr rfl (fun x _ => hp x), Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
      ← Finset.sum_mul, p.sum_one, one_mul]
    ring
  rw [hform]
  exact sub_le_self _ (sq_nonneg μ)

/-- The physical estimator's variance is bounded by the squared block radii. -/
theorem fair_pauli_variance_bound (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × C)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ)
    (c d : C → ℝ) (A : ℝ) (hcd : ∀ j, c j ^ 2 + d j ^ 2 ≤ A ^ 2) :
    (fairPauliLaw ψ hψ).variance (pauliScore c d) ≤ 2 * A ^ 2 := by
  apply (variance_le_second _ _).trans
  rw [fair_pauli_second_moment]
  have hsum : (∑ j : C, ∑ z : Bool, BornProb ψ (z,j)) = 1 := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact bornProb_sum_eq_one hψ
  calc
    2 * ∑ j, (∑ z : Bool, BornProb ψ (z,j)) * (c j^2+d j^2) ≤
        2 * ∑ j, (∑ z : Bool, BornProb ψ (z,j)) * A^2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hcd j)
        (Finset.sum_nonneg (fun z _ => bornProb_nonneg ψ (z,j)))
    _ = 2*A^2 := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Fresh independent batches estimate the same actual matrix target. -/
theorem fair_pauli_median_error (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × C)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ)
    (c d : C → ℝ) (A ε : ℝ) (L M : ℕ) (hL : 0 < L) (hM : 0 < M)
    (hε : 0 < ε) (hcd : ∀ j, c j ^ 2 + d j ^ 2 ≤ A ^ 2)
    (hsamples : 8 * A ^ 2 ≤ (L : ℝ) * ε ^ 2) :
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin M → Fin L → Bool × (Bool × C) =>
        ε < |(fairPauliLaw ψ hψ).medianOfMeans (pauliScore c d) ω -
          (Matrix.trace (integratedPauli c d * ketDensity ψ)).re|),
      ∏ m, (fairPauliLaw ψ hψ).probOf (ω m)) ≤ 3 ^ (M / 2) / 2 ^ M := by
  rw [← fair_pauli_mean ψ hψ c d]
  apply Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.median_of_means_concentration _ _ hL hM ε hε
  have hv := fair_pauli_variance_bound ψ hψ c d A hcd
  linarith

end QuantumAlgorithmResearch.DenseHistory
