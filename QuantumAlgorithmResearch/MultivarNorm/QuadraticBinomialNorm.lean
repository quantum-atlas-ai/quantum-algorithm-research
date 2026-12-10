module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticBinomialCertificate
public import QuantumAlgorithmResearch.MultivarNorm.QuadraticNormAttainer
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # The sharp norm of a constant plus xy on the unchanged physical joint domain -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

theorem quadratic_unit_phase_norm (z : ℂ) : ‖quadraticUnitPhase z‖ = 1 := by
  by_cases hz : z = 0
  · simp [quadraticUnitPhase, hz]
  · simp [quadraticUnitPhase, hz, norm_ne_zero_iff.mpr hz]

theorem quadratic_unit_phase_factor (z : ℂ) : (‖z‖ : ℂ) * quadraticUnitPhase z = z := by
  by_cases hz : z = 0
  · simp [hz]
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
  simp only [quadraticUnitPhase, if_neg hz]
  field_simp

theorem quadratic_unit_phase_cancel (z : ℂ) :
    quadraticUnitPhase z * star (quadraticUnitPhase z) = 1 := by
  change quadraticUnitPhase z * starRingEnd ℂ (quadraticUnitPhase z) = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, quadratic_unit_phase_norm]
  norm_num

/-- Align the ordered product with the constant, including either zero coefficient. -/
theorem quadratic_binomial_alignment (d z : ℂ) :
    d + z*(quadraticUnitPhase d * star (quadraticUnitPhase z))/2 =
      (quadraticBinomialScale d z : ℂ) * quadraticUnitPhase d := by
  calc
    _ = (‖d‖ : ℂ)*quadraticUnitPhase d +
        ((‖z‖ : ℂ)*quadraticUnitPhase z)*(quadraticUnitPhase d * star (quadraticUnitPhase z))/2 := by
      rw [quadratic_unit_phase_factor, quadratic_unit_phase_factor]
    _ = (‖d‖ : ℂ)*quadraticUnitPhase d +
        (‖z‖ : ℂ)*(quadraticUnitPhase z * star (quadraticUnitPhase z))*quadraticUnitPhase d/2 := by ring
    _ = (quadraticBinomialScale d z : ℂ)*quadraticUnitPhase d := by
      rw [quadratic_unit_phase_cancel]
      simp only [quadraticBinomialScale, Complex.ofReal_add, Complex.ofReal_div,
        Complex.ofReal_ofNat]
      ring

theorem quadratic_binomial_alignment_norm (d z : ℂ) :
    ‖d + z*(quadraticUnitPhase d * star (quadraticUnitPhase z))/2‖ =
      quadraticBinomialScale d z := by
  rw [quadratic_binomial_alignment, norm_mul, quadratic_unit_phase_norm, mul_one]
  simp [Complex.norm_real, abs_of_nonneg (quadratic_binomial_scale_nonneg d z)]

/-- Uniform upper bound at every finite matrix level, including the empty signal. -/
theorem quadratic_binomial_norm_bound {S : Type} [Fintype S] [DecidableEq S]
    (d z : ℂ) (A : Bool → Matrix S S ℂ) (hA : ‖packingJointBlock quadraticF A‖ ≤ 1) :
    ‖reenteredQuadraticTarget d z A‖ ≤ quadraticBinomialScale d z := by
  have hI : ‖(1 : Matrix S S ℂ)‖ ≤ 1 := unitary_norm_le_one (by simp)
  have hxy := quadratic_xy_norm_bound A hA
  calc
    ‖reenteredQuadraticTarget d z A‖ ≤ ‖d • (1 : Matrix S S ℂ)‖ + ‖z • (A false * A true)‖ :=
      norm_add_le _ _
    _ = ‖d‖*‖(1 : Matrix S S ℂ)‖ + ‖z‖*‖A false * A true‖ := by rw [norm_smul, norm_smul]
    _ ≤ ‖d‖*1 + ‖z‖*(1/2) :=
      add_le_add (mul_le_mul_of_nonneg_left hI (norm_nonneg d))
        (mul_le_mul_of_nonneg_left hxy (norm_nonneg z))
    _ = quadraticBinomialScale d z := by simp [quadraticBinomialScale, div_eq_mul_inv]

/-- Phase alignment preserves the complete joint block contraction. -/
theorem quadratic_binomial_tuple_contraction (d z : ℂ) :
    ‖packingJointBlock quadraticF (quadraticBinomialTuple d z)‖ ≤ 1 := by
  apply Qatlib.Concepts.ReferenceError.RefTraceError.l2_opNorm_le_of_mulVec_le zero_le_one
  intro w
  simp only [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  norm_num [Qatlib.Foundations.PureStateMath.BornBridge.norm_toEuclidean_fromVec_sq, Matrix.mulVec, dotProduct,
    packingJointBlock, quadraticF, quadraticBinomialTuple, quadraticSharpTuple,
    Fintype.sum_prod_type, Fintype.sum_sum_type, Fin.sum_univ_succ,
    Matrix.cons_val_two, norm_mul, quadratic_unit_phase_norm]
  nlinarith [sq_nonneg ‖w (Sum.inl 0,0)‖, sq_nonneg ‖w (Sum.inl 2,0)‖,
    sq_nonneg ‖w (Sum.inl 1,1)‖, sq_nonneg ‖w (Sum.inl 2,1)‖]

/-- The same two-dimensional physical domain attains the upper bound. -/
theorem quadratic_binomial_tuple_norm (d z : ℂ) :
    ‖reenteredQuadraticTarget d z (quadraticBinomialTuple d z)‖ = quadraticBinomialScale d z := by
  have he : reenteredQuadraticTarget d z (quadraticBinomialTuple d z) =
      Matrix.diagonal ![d + z*(quadraticUnitPhase d * star (quadraticUnitPhase z))/2, d] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [reenteredQuadraticTarget, quadraticBinomialTuple, quadraticSharpTuple,
        Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_succ]; ring
  have hupper := quadratic_binomial_norm_bound d z (quadraticBinomialTuple d z)
    (quadratic_binomial_tuple_contraction d z)
  rw [he, Matrix.l2_opNorm_diagonal] at hupper ⊢
  refine le_antisymm hupper ?_
  have h := norm_le_pi_norm
    (![d + z*(quadraticUnitPhase d * star (quadraticUnitPhase z))/2, d] : Fin 2 → ℂ) 0
  simpa only [Matrix.cons_val_zero, quadratic_binomial_alignment_norm] using h

/-- G46: sharp uniform norm on the original physical access domain. -/
theorem quadratic_binomial_joint_norm : ∀ (d z : ℂ),
  (∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ),
    ‖packingJointBlock quadraticF A‖ ≤ 1 →
      ‖reenteredQuadraticTarget d z A‖ ≤ quadraticBinomialScale d z) ∧
  ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    (Matrix.kronecker quadraticFrame (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * U *
      Matrix.kronecker quadraticFrame (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        packingJointBlock quadraticF (quadraticBinomialTuple d z) ∧
    ‖reenteredQuadraticTarget d z (quadraticBinomialTuple d z)‖ = quadraticBinomialScale d z := by
  intro d z
  refine ⟨fun S _ _ A hA => quadratic_binomial_norm_bound d z A hA, ?_⟩
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction (quadraticBinomialTuple d z)
    (quadratic_binomial_tuple_contraction d z)
  exact ⟨U,hU,hs,quadratic_binomial_tuple_norm d z⟩

/-- No exact normalized unitary compression of the physical attainer can use a smaller scale.
This is a normalization lower bound, not a lower bound on the number of queries. -/
theorem quadratic_binomial_normalization_floor {H : Type} [Fintype H] [DecidableEq H]
    (d z : ℂ) (a : ℝ) (ha : 0 < a) (W : Matrix H H ℂ)
    (L R : Matrix H (Fin 2) ℂ)
    (he : ProjectedUnitaryEncoding
      ((a : ℂ)⁻¹ • reenteredQuadraticTarget d z (quadraticBinomialTuple d z)) W L R) :
    quadraticBinomialScale d z ≤ a := by
  have hn := Qatlib.Concepts.BlockEncoding.EncodingCore.l2_norm_compress_le_one he.left_isometry he.unitary he.right_isometry
  rw [he.encoded, norm_smul, quadratic_binomial_tuple_norm, norm_inv] at hn
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at hn
  have hdiv : quadraticBinomialScale d z / a ≤ 1 := by
    simpa only [div_eq_mul_inv, mul_comm] using hn
  simpa using (div_le_iff₀ ha).mp hdiv

end QuantumAlgorithmResearch.MultivarNorm
