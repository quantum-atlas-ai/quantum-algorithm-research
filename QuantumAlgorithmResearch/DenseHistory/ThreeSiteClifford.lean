import Qatlib.Concepts.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs
import Qatlib.Foundations.PureStateMath.MixedState
import Mathlib.Tactic
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs
open Qatlib.Concepts.TensorRegisters.RegisterModel

/-! The four physical Pauli words of the connected three-site dense-output
model. No Clifford relations or trace orthogonality are supplied as inputs.
This module does not assert the long-time integral or an algorithmic cost. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section
namespace QuantumAlgorithmResearch.DenseHistory.ThreeSite

open Matrix


open scoped BigOperators ComplexOrder

abbrev SpinMatrix := Matrix (Reg 3) (Reg 3) ℂ

/-- The physical order is YII, XZI, XYI, XXZ. -/
def word (j : Fin 4) : PauliWord 3 :=
  ![![Qatlib.Concepts.PauliClifford.PauliAlgebra.Pauli1.Y, .I, .I], ![Qatlib.Concepts.PauliClifford.PauliAlgebra.Pauli1.X, .Z, .I],
    ![Qatlib.Concepts.PauliClifford.PauliAlgebra.Pauli1.X, .Y, .I], ![Qatlib.Concepts.PauliClifford.PauliAlgebra.Pauli1.X, .X, .Z]] j

def gamma (j : Fin 4) : SpinMatrix := pauliWordOp 3 (word j)

theorem gamma_hermitian (j : Fin 4) : (gamma j)ᴴ = gamma j :=
  pauliWordOp_herm 3 (word j)

theorem gamma_square (j : Fin 4) : gamma j * gamma j = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp (pauliWordOp_unitary 3 (word j))
  change (gamma j)ᴴ * gamma j = 1 at h
  rwa [gamma_hermitian] at h

theorem gamma_anticommute (i j : Fin 4) (hij : i ≠ j) :
    gamma i * gamma j = -(gamma j * gamma i) := by
  have hs : symplecticForm (symplecticX (word i), symplecticZ (word i))
      (symplecticX (word j), symplecticZ (word j)) = 1 := by
    fin_cases i <;> fin_cases j <;> first | contradiction | decide
  have h := pauliWordOp_symplectic 3 (word i) (word j)
  simpa only [gamma, hs, zmod2_val_one, pow_one, neg_one_smul] using h

theorem gamma_trace (j : Fin 4) : Matrix.trace (gamma j) = 0 := by
  rw [gamma, pauliWordOp_eq, productMatrix_trace]
  fin_cases j <;>
    norm_num [word, Fin.prod_univ_succ, Matrix.trace, Fintype.sum_bool, P1]

theorem gamma_trace_pair (i j : Fin 4) :
    Matrix.trace (gamma i * gamma j) = if i = j then 8 else 0 := by
  by_cases h : i = j
  · subst j
    rw [gamma_square]
    simp [Matrix.trace_one, Reg]
  · rw [ite_eq_right h]
    have hc := congrArg Matrix.trace (gamma_anticommute i j h)
    rw [Matrix.trace_neg, Matrix.trace_mul_comm] at hc
    rw [Matrix.trace_mul_comm]
    linear_combination hc / 2

/-- Real coefficients are applied to actual three-spin operators. -/
def observable (v : Fin 4 → ℝ) : SpinMatrix :=
  ∑ j, (v j : ℂ) • gamma j

theorem observable_trace (v : Fin 4 → ℝ) :
    Matrix.trace (observable v) = 0 := by
  simp [observable, Matrix.trace_sum, Matrix.trace_smul, gamma_trace]

theorem observable_hermitian (v : Fin 4 → ℝ) :
    (observable v)ᴴ = observable v := by
  simp [observable, Matrix.conjTranspose_sum, gamma_hermitian]

theorem observable_trace_pair (v w : Fin 4 → ℝ) :
    Matrix.trace (observable v * observable w) =
      (8 : ℂ) * ((∑ j, v j * w j : ℝ) : ℂ) := by
  simp only [observable, Finset.sum_mul, Finset.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    gamma_trace_pair, smul_eq_mul]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem observable_square (v : Fin 4 → ℝ) :
    observable v * observable v = (∑ j, v j ^ 2 : ℝ) • (1 : SpinMatrix) := by
  let f (j : Fin 4) : SpinMatrix := (v j : ℂ) • gamma j
  have hs (j : Fin 4) : f j * f j = (v j ^ 2 : ℝ) • (1 : SpinMatrix) := by
    simp [f, gamma_square, smul_smul, pow_two]
  have hc (i j : Fin 4) (hij : i ≠ j) : f i * f j + f j * f i = 0 := by
    simp only [f, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm (v j : ℂ) (v i : ℂ), ← smul_add, gamma_anticommute i j hij]
    simp
  have hsum (s : Finset (Fin 4)) :
      (∑ j ∈ s, f j) * (∑ j ∈ s, f j) =
        (∑ j ∈ s, v j ^ 2) • (1 : SpinMatrix) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hcross : f a * (∑ j ∈ s, f j) + (∑ j ∈ s, f j) * f a = 0 := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro j hj
        exact hc a j (by intro h; subst j; exact ha hj)
      simp only [Finset.sum_insert ha]
      calc
        (f a + ∑ j ∈ s, f j) * (f a + ∑ j ∈ s, f j) =
            f a * f a + (∑ j ∈ s, f j) * (∑ j ∈ s, f j) +
              (f a * (∑ j ∈ s, f j) + (∑ j ∈ s, f j) * f a) := by noncomm_ring
        _ = (v a ^ 2 + ∑ j ∈ s, v j ^ 2) • (1 : SpinMatrix) := by
          rw [hs, ih, hcross, add_zero, add_smul]
  simpa [observable, f] using hsum Finset.univ

private theorem positive_shift (A : SpinMatrix) (hA : Aᴴ = A)
    (hsq : A * A = 1) : (1 + A).PosSemidef := by
  have hp := (Matrix.posSemidef_conjTranspose_mul_self (1 + A)).smul
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have he : (1 / 2 : ℝ) • ((1 + A)ᴴ * (1 + A)) = 1 + A := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hA]
    simp only [add_mul, mul_add, one_mul, mul_one, hsq]
    module
  rwa [he] at hp

/-- The witness is an actual matrix on all three physical spins. -/
def witness (v : Fin 4 → ℝ) (α : ℝ) : SpinMatrix :=
  (1 / 8 : ℝ) • (1 + α • observable v)

theorem witness_trace (v : Fin 4 → ℝ) (α : ℝ) :
    Matrix.trace (witness v α) = 1 := by
  simp [witness, Matrix.trace_smul, Matrix.trace_add, observable_trace,
    Matrix.trace_one, Reg]

theorem witness_posSemidef (v : Fin 4 → ℝ) (α : ℝ)
    (hv : ∑ j, v j ^ 2 = 1) (hα : -1 ≤ α ∧ α ≤ 1) :
    (witness v α).PosSemidef := by
  have hs : observable v * observable v = 1 := by
    rw [observable_square, hv, one_smul]
  have hp := positive_shift (observable v) (observable_hermitian v) hs
  have hn := positive_shift (-observable v) (by simp [observable_hermitian])
    (by simpa using hs)
  have hc := (hp.smul (show (0 : ℝ) ≤ (1 + α) / 2 by linarith)).add
    (hn.smul (show (0 : ℝ) ≤ (1 - α) / 2 by linarith))
  have he : ((1 + α) / 2 : ℝ) • (1 + observable v) +
      ((1 - α) / 2 : ℝ) • (1 + -observable v) = 1 + α • observable v := by
    module
  rw [he] at hc
  exact hc.smul (show (0 : ℝ) ≤ 1 / 8 by norm_num)

/-- The target signal is derived from trace orthogonality of the physical words. -/
theorem witness_target (v w : Fin 4 → ℝ) (α : ℝ) :
    (Matrix.trace (observable w * witness v α)).re = α * ∑ j, v j * w j := by
  simp only [witness, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
    Matrix.trace_smul, Matrix.trace_add, observable_trace,
    observable_trace_pair, zero_add, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
  rw [show (∑ j, w j * v j) = ∑ j, v j * w j from
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)]
  norm_num
  ring

/-- Binary measurement effects. `true` is the positive outcome. Circuit
implementation and the equation to a time-evolved Y observable are separate. -/
def effect (m : Fin 4 → ℝ) (b : Bool) : SpinMatrix :=
  (1 / 2 : ℝ) • (1 + (if b then (1 : ℝ) else -1) • observable m)

theorem effect_posSemidef (m : Fin 4 → ℝ) (hm : ∑ j, m j ^ 2 = 1) (b : Bool) :
    (effect m b).PosSemidef := by
  have hs : observable m * observable m = 1 := by
    rw [observable_square, hm, one_smul]
  cases b
  · have hp := positive_shift (-observable m) (by simp [observable_hermitian])
      (by simpa using hs)
    simpa [effect] using hp.smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  · simpa [effect] using (positive_shift (observable m) (observable_hermitian m)
      hs).smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)

theorem effect_complete (m : Fin 4 → ℝ) : effect m false + effect m true = 1 := by
  simp only [effect, Bool.false_eq_true, ↓reduceIte, neg_one_smul, one_smul]
  module

theorem effect_hermitian (m : Fin 4 → ℝ) (b : Bool) :
    (effect m b)ᴴ = effect m b := by
  cases b <;> simp [effect, observable_hermitian]

theorem effect_square (m : Fin 4 → ℝ) (hm : ∑ j, m j ^ 2 = 1) (b : Bool) :
    effect m b * effect m b = effect m b := by
  have hs : observable m * observable m = 1 := by
    rw [observable_square, hm, one_smul]
  cases b <;> simp only [effect, Bool.false_eq_true, ↓reduceIte, neg_one_smul,
    one_smul, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
    one_mul, mul_one, mul_neg, neg_mul, hs] <;> module

theorem effect_kraus_complete (m : Fin 4 → ℝ) (hm : ∑ j, m j ^ 2 = 1) :
    (∑ b : Bool, (effect m b)ᴴ * effect m b) = 1 := by
  simp only [Fintype.sum_bool, effect_hermitian, effect_square m hm]
  rw [add_comm]
  exact effect_complete m

/-- Actual Lüders branch mass, not an assumed Bernoulli law. -/
theorem effect_branch_trace (m : Fin 4 → ℝ) (hm : ∑ j, m j ^ 2 = 1)
    (b : Bool) (ρ : SpinMatrix) :
    Matrix.trace (effect m b * ρ * (effect m b)ᴴ) =
      Matrix.trace (effect m b * ρ) := by
  rw [effect_hermitian, Matrix.trace_mul_cycle, effect_square m hm]

theorem witness_born (v m : Fin 4 → ℝ) (α : ℝ) (b : Bool) :
    (Matrix.trace (effect m b * witness v α)).re =
      (1 + (if b then (1 : ℝ) else -1) * α * ∑ j, v j * m j) / 2 := by
  simp only [effect, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
    Matrix.trace_smul, Matrix.trace_add, witness_trace,
    Complex.add_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.one_re, witness_target]
  ring

theorem witness_branch_born (v m : Fin 4 → ℝ) (hm : ∑ j, m j ^ 2 = 1)
    (α : ℝ) (b : Bool) :
    (Matrix.trace (effect m b * witness v α * (effect m b)ᴴ)).re =
      (1 + (if b then (1 : ℝ) else -1) * α * ∑ j, v j * m j) / 2 := by
  rw [effect_branch_trace m hm, witness_born]

end QuantumAlgorithmResearch.DenseHistory.ThreeSite
