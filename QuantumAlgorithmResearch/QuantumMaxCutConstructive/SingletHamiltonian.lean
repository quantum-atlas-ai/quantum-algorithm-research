import Qatlib.Concepts.ChannelTheory.Stinespring.ShadowEstimator
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.Tensor
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ChannelTheory.Stinespring

/-!
# The concrete singlet projector and the statement-normalized QMC edge

The QMC term here uses the statement's factor `1/4`, not the paper's `1/2`.
The singlet ket and its normalization are explicit. The tensor-product trace
identity is an equality in `Complex` for arbitrary input matrices; it does not
split real parts of products without a Hermiticity premise.

This is an isolated proof draft, not yet checked by Lean. It does not assert
the Bloch frame, Gaussian rounding, graph energy, or algorithmic guarantees.
-/

open Matrix
open scoped BigOperators Matrix ComplexOrder

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive

noncomputable section

/-- `(ket 01 - ket 10) / sqrt 2` on the actual two-qubit product basis. -/
def canonicalSinglet : Qatlib.Foundations.PureStateMath.QState (Fin 2 × Fin 2) :=
  fun p => if p = (0, 1) then (Real.sqrt 2 : ℂ)⁻¹
    else if p = (1, 0) then -(Real.sqrt 2 : ℂ)⁻¹
    else 0

/-- The single-edge Hamiltonian in the normalization of the statement, with maximum
eigenvalue one once the projector identity below is established. -/
def qmcEdgeTerm : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 4 : ℂ) •
    ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
      TensorGate pauliX pauliX - TensorGate pauliY pauliY - TensorGate pauliZ pauliZ)

private theorem singlet_coefficient_norm_sq :
    ‖(Real.sqrt 2 : ℂ)⁻¹‖ ^ 2 = (1 / 2 : ℝ) := by
  rw [norm_inv, inv_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The four-amplitude singlet ket is normalized. -/
theorem canonicalSinglet_normalized : Qatlib.Foundations.PureStateMath.Normalized canonicalSinglet := by
  simp only [Qatlib.Foundations.PureStateMath.Normalized, Fintype.sum_prod_type, Fin.sum_univ_two]
  change (‖(0 : ℂ)‖ ^ 2 + ‖(Real.sqrt 2 : ℂ)⁻¹‖ ^ 2) +
    (‖-(Real.sqrt 2 : ℂ)⁻¹‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2) = 1
  norm_num only [norm_neg, singlet_coefficient_norm_sq, norm_zero]

/-- The statement-normalized Pauli edge term is exactly the singlet projector. -/
theorem qmcEdgeTerm_eq_outerProduct_singlet :
    qmcEdgeTerm = outerProduct canonicalSinglet := by
  have hconj : (starRingEnd ℂ) ((Real.sqrt 2 : ℂ)⁻¹) =
      (Real.sqrt 2 : ℂ)⁻¹ := by simp
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, Qatlib.Foundations.PureStateMath.sqrt2_sq]
    norm_num
  have hmul : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    simpa only [pow_two] using hsq
  let s : Fin 2 × Fin 2 → ℂ :=
    fun p => if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
  have hamp (p : Fin 2 × Fin 2) :
      canonicalSinglet p = s p * (Real.sqrt 2 : ℂ)⁻¹ := by
    rcases p with ⟨i, a⟩
    fin_cases i <;> fin_cases a <;> simp [canonicalSinglet, s]
  have hsign (p : Fin 2 × Fin 2) : (starRingEnd ℂ) (s p) = s p := by
    rcases p with ⟨i, a⟩
    fin_cases i <;> fin_cases a <;> simp [s]
  have houter : outerProduct canonicalSinglet =
      (fun p q : Fin 2 × Fin 2 => s p * s q / 2) := by
    ext p q
    rw [outerProduct_apply, hamp p, hamp q, map_mul, hsign q, hconj]
    calc
      (s p * (Real.sqrt 2 : ℂ)⁻¹) * (s q * (Real.sqrt 2 : ℂ)⁻¹) =
          (s p * s q) * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
      _ = s p * s q / 2 := by rw [hmul]; ring
  rw [houter]
  ext p q
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    norm_num [qmcEdgeTerm, s, TensorGate, Matrix.kronecker_apply,
      pauliX, pauliY, pauliZ, Matrix.one_apply, Complex.ext_iff]

/-- Physical positivity and trace one follow from the proved normalized ket
and the concrete Pauli/projector identity. -/
theorem qmcEdgeTerm_density :
    qmcEdgeTerm.PosSemidef ∧ Matrix.trace qmcEdgeTerm = 1 := by
  rw [qmcEdgeTerm_eq_outerProduct_singlet]
  exact outerProduct_density canonicalSinglet_normalized

/-- Exact complex trace formula for arbitrary one-qubit matrices.
No density or Hermiticity condition is needed for this algebraic equality. -/
theorem trace_qmcEdgeTerm_tensor
    (ρ σ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (qmcEdgeTerm * TensorGate ρ σ) =
      (Matrix.trace ρ * Matrix.trace σ -
        ∑ a : Fin 3, Matrix.trace (pauliMatrix a * ρ) *
          Matrix.trace (pauliMatrix a * σ)) / 4 := by
  have hbase : Matrix.trace (TensorGate ρ σ) = Matrix.trace ρ * Matrix.trace σ :=
    Matrix.trace_kronecker ρ σ
  have hterm (A B : Matrix (Fin 2) (Fin 2) ℂ) :
      Matrix.trace (TensorGate A B * TensorGate ρ σ) =
        Matrix.trace (A * ρ) * Matrix.trace (B * σ) := by
    rw [tensorGate_mul]
    exact Matrix.trace_kronecker (A * ρ) (B * σ)
  simp only [qmcEdgeTerm, smul_mul_assoc, sub_mul, one_mul,
    Matrix.trace_smul, Matrix.trace_sub, Fin.sum_univ_three,
    pauliMatrix_zero, pauliMatrix_one, pauliMatrix_two]
  rw [hbase, hterm pauliX pauliX, hterm pauliY pauliY, hterm pauliZ pauliZ]
  simp only [smul_eq_mul]
  ring

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive
