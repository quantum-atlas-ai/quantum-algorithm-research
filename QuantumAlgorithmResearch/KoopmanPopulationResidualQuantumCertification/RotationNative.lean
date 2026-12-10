module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.TreePreparation
public import Qatlib.Concepts.UnbiasedBases.ThreeBasis.SolovayKitaevCount
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

The preparation requests are single-qubit SU(2) matrices. The
approximation here uses the actual Clifford–T matrices and operator
norm, including the phase needed when the word is controlled.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.RotationNative

open scoped Matrix.Norms.L2Operator ComplexConjugate
open Matrix
open InverseFourier hiding Gate execute
open TreePreparation
open Qatlib.Concepts.UnbiasedBases.ThreeBasis (su2Set)
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo.CliffordT
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo.SU2

noncomputable section

def signedSine (q : ℚ) (adjoint : Bool) : ℂ :=
  if adjoint then -s q else s q

/-- Single-qubit unitary in the computational order zero, one. -/
def matrix (q : ℚ) (adjoint : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![c q, -signedSine q adjoint; signedSine q adjoint, c q]

private theorem rotation_circle (q : ℚ) (hq : 0 ≤ q ∧ q ≤ 1) (adjoint : Bool) :
    c q*c q + signedSine q adjoint*signedSine q adjoint = 1 := by
  have hl : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.1
  have hu : (q : ℝ) ≤ 1 := by exact_mod_cast hq.2
  have h : c q*c q+s q*s q = 1 := by
    rw [c, s, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← pow_two, ← pow_two,
      Real.sq_sqrt (sub_nonneg.mpr hu), Real.sq_sqrt hl, ← Complex.ofReal_add]
    simp
  cases adjoint <;> simpa [signedSine] using h

/-- The rotation lies in SU(2), so synthesis controls the matrix
    itself rather than a class modulo global phase. -/
theorem matrix_su2 (q : ℚ) (hq : 0 ≤ q ∧ q ≤ 1) (adjoint : Bool) :
    matrix q adjoint ∈ su2Set := by
  have hc : conj (c q) = c q := Complex.conj_ofReal _
  have hs : conj (signedSine q adjoint) = signedSine q adjoint := by
    cases adjoint <;> simp [signedSine, s]
  have he := rotation_circle q hq adjoint
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrix, Matrix.mul_apply, Matrix.conjTranspose_apply, hc, hs, he]
    all_goals first | simpa [pow_two, add_comm] using he | ring
  · rw [Matrix.det_fin_two]
    change c q*c q - (-(signedSine q adjoint)) * signedSine q adjoint = 1
    simpa using he

/-- The matrix request is exactly the original preparation step on
    each pair of addressed amplitudes. -/
theorem matrix_apply (k : ℕ) (q : ℚ) (adjoint : Bool) (f : Bits (k+1) → ℂ)
    (r : Bits k) (b : Bool) :
    Matrix.mulVec (matrix q adjoint) (fun i => f (finTwoEquiv i,r)) (finTwoEquiv.symm b) =
      TreePreparation.Gate.apply (k+1) (.rotation q adjoint) f (b,r) := by
  cases b <;> cases adjoint <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, matrix, signedSine,
      TreePreparation.Gate.apply, finTwoEquiv, sub_eq_add_neg]

/-- One constant bounds the actual word for every rational rotation,
    either direction, and every precision in bits. -/
theorem uniform_rotation_synthesis :
    ∃ C : ℕ, ∀ (q : ℚ) (adjoint : Bool) (k : ℕ), 0 ≤ q → q ≤ 1 →
      ∃ word : List (Fin 3),
        ‖matrix q adjoint - ctEval word‖ ≤ ((2 : ℝ)⁻¹)^k ∧ word.length ≤ C*(k+1)^4 := by
  obtain ⟨K,e,hK,he,hsk⟩ := exists_word_approx_polylog
  obtain ⟨p,hp⟩ := exists_pow_lt_of_lt_one he (by norm_num : ((2 : ℝ)⁻¹) < 1)
  refine ⟨Nat.ceil K*(p+1)^4, ?_⟩
  intro q adjoint k hq₀ hq₁
  let δ := ((2 : ℝ)⁻¹)^(k+p)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall : δ ≤ e := by
    dsimp only [δ]
    rw [pow_add]
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))).trans hp.le
  obtain ⟨word,hu,hlen⟩ := hsk δ hδ hsmall _ (matrix_su2 q ⟨hq₀,hq₁⟩ adjoint)
  refine ⟨word, hu.trans ?_, ?_⟩
  · dsimp [δ]
    rw [pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  · have hlog : Real.log δ⁻¹ ≤ ((p+1)*(k+1) : ℕ) := by
      dsimp only [δ]
      rw [← inv_pow, inv_inv, Real.log_pow]
      have htwo : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      push_cast
      have hh : ((k : ℝ)+p)*Real.log 2 ≤ ((k : ℝ)+p)*1 :=
        mul_le_mul_of_nonneg_left htwo (by positivity)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (Nat.cast_nonneg (α := ℝ) k)]
    have hlog₀ : 0 ≤ Real.log δ⁻¹ := by
      apply Real.log_nonneg
      exact (one_le_inv₀ hδ).2 (pow_le_one₀ (by norm_num) (by norm_num))
    have h1 : (1 : ℝ) ≤ (((p+1)*(k+1) : ℕ) : ℝ) := by exact_mod_cast (by positivity :
      0 < (p+1)*(k+1))
    have hpow := (Real.rpow_le_rpow hlog₀ hlog skExponent_pos.le).trans
      (Real.rpow_le_rpow_of_exponent_le h1 skExponent_lt_four.le)
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] at hpow
    have hh := hlen.trans ((mul_le_mul_of_nonneg_left hpow hK.le).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil K) (by positivity)))
    exact_mod_cast (by simpa only [Nat.cast_pow, Nat.cast_mul,
      mul_pow, mul_assoc] using hh :
      (word.length : ℝ) ≤ ((Nat.ceil K*(p+1)^4*(k+1)^4 : ℕ) : ℝ))

end

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.RotationNative
