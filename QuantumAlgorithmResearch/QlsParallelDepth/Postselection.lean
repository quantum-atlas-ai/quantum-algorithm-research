module

public import QuantumAlgorithmResearch.QlsParallelDepth.FilterLcu
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!

The success probability and normalized output of the same matrix Kraus block.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator ComplexOrder
open Matrix

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.Postselection

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The unnormalized output obtained from the designated successful Kraus block. -/
noncomputable def successOutput (C ρ : Matrix I I ℂ) : Matrix I I ℂ :=
  C * ρ * Cᴴ

/-- The scalar read by a successful-flag measurement on a density input. -/
noncomputable def successMass (C ρ : Matrix I I ℂ) : ℝ :=
  (successOutput C ρ).trace.re

/-- The conditional matrix state of the successful output. -/
noncomputable def successState (C ρ : Matrix I I ℂ) : Matrix I I ℂ :=
  ((successMass C ρ : ℂ)⁻¹) • successOutput C ρ

/-- Replacing a contractive success block by a nearby contractive block costs at most
twice their operator error in the trace norm of the unnormalized output. -/
theorem successOutput_sub_le (C T ρ : Matrix I I ℂ)
    (hC : ‖C‖ ≤ 1) (hT : ‖T‖ ≤ 1) :
    (successOutput C ρ - successOutput T ρ).traceNorm ≤
      2 * ‖C - T‖ * ρ.traceNorm := by
  have hsplit : successOutput C ρ - successOutput T ρ =
      (C - T) * (ρ * Cᴴ) + (T * ρ) * (C - T)ᴴ := by
    unfold successOutput
    rw [Matrix.conjTranspose_sub]
    noncomm_ring
  have hleft : (ρ * Cᴴ).traceNorm ≤ ρ.traceNorm := by
    calc
      _ ≤ ρ.traceNorm * ‖Cᴴ‖ := Matrix.traceNorm_mul_le_traceNorm_opNorm _ _
      _ ≤ ρ.traceNorm * 1 := by
        rw [Matrix.l2_opNorm_conjTranspose]
        exact mul_le_mul_of_nonneg_left hC (Matrix.traceNorm_nonneg _)
      _ = _ := mul_one _
  have hright : (T * ρ).traceNorm ≤ ρ.traceNorm := by
    calc
      _ ≤ ‖T‖ * ρ.traceNorm := Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
      _ ≤ 1 * ρ.traceNorm := mul_le_mul_of_nonneg_right hT (Matrix.traceNorm_nonneg _)
      _ = _ := one_mul _
  rw [hsplit]
  calc
    _ ≤ ((C - T) * (ρ * Cᴴ)).traceNorm + ((T * ρ) * (C - T)ᴴ).traceNorm :=
      Matrix.traceNorm_add_le _ _
    _ ≤ ‖C - T‖ * (ρ * Cᴴ).traceNorm + (T * ρ).traceNorm * ‖(C - T)ᴴ‖ :=
      add_le_add (Matrix.traceNorm_mul_le_opNorm_traceNorm _ _)
        (Matrix.traceNorm_mul_le_traceNorm_opNorm _ _)
    _ ≤ ‖C - T‖ * ρ.traceNorm + ρ.traceNorm * ‖C - T‖ := by
      rw [Matrix.l2_opNorm_conjTranspose]
      exact add_le_add (mul_le_mul_of_nonneg_left hleft (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hright (norm_nonneg _))
    _ = _ := by ring

/-- The difference of successful-flag probabilities is controlled by the same trace norm. -/
theorem successMass_sub_le (C T ρ : Matrix I I ℂ) :
    |successMass C ρ - successMass T ρ| ≤
      (successOutput C ρ - successOutput T ρ).traceNorm := by
  unfold successMass
  rw [← Complex.sub_re, ← Matrix.trace_sub]
  exact (Complex.abs_re_le_norm _).trans (Matrix.abs_trace_le_traceNorm _)

/-- The Born success mass of a contractive block cannot exceed the input trace norm. -/
theorem successMass_le (C ρ : Matrix I I ℂ) (hC : ‖C‖ ≤ 1) :
    successMass C ρ ≤ ρ.traceNorm := by
  apply (Complex.re_le_norm _).trans
  refine (Matrix.abs_trace_le_traceNorm _).trans ?_
  unfold successOutput
  calc
    _ ≤ (C * ρ).traceNorm * ‖Cᴴ‖ := Matrix.traceNorm_mul_le_traceNorm_opNorm _ _
    _ ≤ (C * ρ).traceNorm * 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]
      exact mul_le_mul_of_nonneg_left hC (Matrix.traceNorm_nonneg _)
    _ = (C * ρ).traceNorm := mul_one _
    _ ≤ ‖C‖ * ρ.traceNorm := Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
    _ ≤ 1 * ρ.traceNorm := mul_le_mul_of_nonneg_right hC (Matrix.traceNorm_nonneg _)
    _ = _ := one_mul _

/-- Normalizing the actual success state costs at most the sum of the unnormalized
trace error and the success-mass error divided by the actual success mass. -/
theorem successState_sub_le (C T ρ σ : Matrix I I ℂ)
    (hp : 0 < successMass C ρ) (hσ : σ.traceNorm = 1)
    (hideal : successOutput T ρ = (successMass T ρ : ℂ) • σ) :
    (successState C ρ - σ).traceNorm ≤
      2 * (successOutput C ρ - successOutput T ρ).traceNorm / successMass C ρ := by
  let p := successMass C ρ
  let q := successMass T ρ
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hs : successState C ρ - σ = (p : ℂ)⁻¹ •
      ((successOutput C ρ - successOutput T ρ) + ((q - p : ℝ) : ℂ) • σ) := by
    change (p : ℂ)⁻¹ • successOutput C ρ - σ = _
    rw [hideal, Complex.ofReal_sub, sub_smul]
    have hcancel :
        successOutput C ρ - (q : ℂ) • σ + ((q : ℂ) • σ - (p : ℂ) • σ) =
          successOutput C ρ - (p : ℂ) • σ := by abel
    rw [hcancel, smul_sub, smul_smul, inv_mul_cancel₀ hpC, one_smul]
  rw [hs, Matrix.traceNorm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hp]
  calc
    _ ≤ p⁻¹ * ((successOutput C ρ - successOutput T ρ).traceNorm +
        (((q - p : ℝ) : ℂ) • σ).traceNorm) :=
      mul_le_mul_of_nonneg_left (Matrix.traceNorm_add_le _ _) (inv_nonneg.mpr hp.le)
    _ ≤ p⁻¹ * ((successOutput C ρ - successOutput T ρ).traceNorm +
        (successOutput C ρ - successOutput T ρ).traceNorm) := by
      rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, hσ, mul_one, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (successMass_sub_le C T ρ))
        (inv_nonneg.mpr hp.le)
    _ = _ := by ring

/-- A single success block yields both the repeated success bound and the conditional
trace-distance error, from its operator-norm deviation from the ideal block. -/
theorem filter_postselection (C T ρ σ : Matrix I I ℂ) {ε mass overlap : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (hC : ‖C‖ ≤ 1) (hT : ‖T‖ ≤ 1)
    (hρ : ρ.traceNorm = 1) (hσ : σ.traceNorm = 1) (herror : ‖C - T‖ ≤ ε / 128)
    (hmass : 1 / 2 ≤ mass) (hoverlap : 1 / 2 ≤ overlap)
    (hidealMass : successMass T ρ = mass ^ 2 * overlap)
    (hideal : successOutput T ρ = (successMass T ρ : ℂ) • σ) :
    1 / 10 ≤ successMass C ρ ∧ 2 / 3 ≤ 1 - (1 - successMass C ρ) ^ 12 ∧
      (successState C ρ - σ).traceNorm / 2 ≤ ε := by
  let p := successMass C ρ
  have hraw : (successOutput C ρ - successOutput T ρ).traceNorm ≤ 2 * (ε / 128) := by
    have h := successOutput_sub_le C T ρ hC hT
    rw [hρ, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left herror (by norm_num))
  have hp : mass ^ 2 * overlap - 2 * (ε / 128) ≤ p := by
    have h := (abs_le.mp ((successMass_sub_le C T ρ).trans hraw)).1
    rw [hidealMass] at h
    linarith
  have hp1 := (successMass_le C ρ hC).trans_eq hρ
  obtain ⟨htrial, hrepeated⟩ :=
    FilterLcu.padded_filter_success hmass hoverlap (by linarith) hp hp1
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) htrial
  have hnorm := successState_sub_le C T ρ σ hp0 hσ hideal
  refine ⟨htrial, hrepeated, ?_⟩
  have hscaled : 2 * (successOutput C ρ - successOutput T ρ).traceNorm / p ≤ 2 * ε := by
    apply (div_le_iff₀ hp0).2
    have hprod := mul_le_mul_of_nonneg_left htrial (show 0 ≤ 2 * ε by positivity)
    linarith
  linarith [hnorm.trans hscaled]


/-- The rank-one matrix associated with a normalized solution vector. -/
noncomputable def solutionProjector (x : I → ℂ) : Matrix I I ℂ :=
  Matrix.vecMulVec x (star x)

/-- A positive input's overlap with the normalized solution vector. -/
noncomputable def solutionOverlap (ρ : Matrix I I ℂ) (x : I → ℂ) : ℝ :=
  (star x ⬝ᵥ (ρ *ᵥ x)).re

omit [DecidableEq I] in
/-- The ideal scaled rank-one block returns the solution projector with mass
equal to the squared scaling times the input overlap. -/
theorem ideal_successOutput (ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (x : I → ℂ) (mass : ℝ) :
    successOutput ((mass : ℂ) • solutionProjector x) ρ =
      ((mass ^ 2 * solutionOverlap ρ x : ℝ) : ℂ) • solutionProjector x := by
  have hP : (solutionProjector x)ᴴ = solutionProjector x := by
    simp [solutionProjector, Matrix.conjTranspose_vecMulVec]
  have hreal : (((star x ⬝ᵥ (ρ *ᵥ x)).re : ℝ) : ℂ) = star x ⬝ᵥ (ρ *ᵥ x) := by
    have hz := hρ.dotProduct_mulVec_nonneg x
    apply Complex.ext
    · exact Complex.ofReal_re _
    · simpa only [Complex.ofReal_im] using (Complex.nonneg_iff.mp hz).2
  have houter : solutionProjector x * ρ * solutionProjector x =
      (star x ⬝ᵥ (ρ *ᵥ x)) • solutionProjector x := by
    unfold solutionProjector
    rw [Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec, ← dotProduct_mulVec,
      Matrix.vecMulVec_smul]
  rw [successOutput, Matrix.conjTranspose_smul, hP, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two,
    houter, smul_smul, Complex.ofReal_mul, Complex.ofReal_pow, solutionOverlap, hreal]

omit [DecidableEq I] in
/-- The ideal solution projector has trace and trace norm one. -/
theorem solutionProjector_trace (x : I → ℂ) (hx : ∑ i, ‖x i‖ ^ 2 = 1) :
    (solutionProjector x).trace = 1 ∧ (solutionProjector x).traceNorm = 1 := by
  have ht : (solutionProjector x).trace = 1 := by
    rw [solutionProjector, Matrix.trace_vecMulVec, dotProduct]
    simp_rw [Pi.star_apply, mul_comm (x _), Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_sum, hx, Complex.ofReal_one]
  refine ⟨ht, ?_⟩
  apply Complex.ofReal_injective
  exact (Matrix.posSemidef_vecMulVec_self_star x).traceNorm_eq_trace.trans ht

/-- The conditional trace-distance and probability guarantee specialized to the
actual normalized solution projector and a positive coarse state. -/
theorem rankOne_filter_postselection (C ρ : Matrix I I ℂ) (x : I → ℂ) {ε mass : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (hC : ‖C‖ ≤ 1)
    (hT : ‖(mass : ℂ) • solutionProjector x‖ ≤ 1)
    (hρ : ρ.PosSemidef) (hρtrace : ρ.traceNorm = 1) (hx : ∑ i, ‖x i‖ ^ 2 = 1)
    (herror : ‖C - (mass : ℂ) • solutionProjector x‖ ≤ ε / 128)
    (hmass : 1 / 2 ≤ mass) (hoverlap : 1 / 2 ≤ solutionOverlap ρ x) :
    1 / 10 ≤ successMass C ρ ∧ 2 / 3 ≤ 1 - (1 - successMass C ρ) ^ 12 ∧
      (successState C ρ - solutionProjector x).traceNorm / 2 ≤ ε := by
  obtain ⟨ht, hn⟩ := solutionProjector_trace x hx
  have hout := ideal_successOutput ρ hρ x mass
  have hm : successMass ((mass : ℂ) • solutionProjector x) ρ = mass ^ 2 * solutionOverlap ρ x := by
    rw [successMass, hout, Matrix.trace_smul, ht, smul_eq_mul, mul_one, Complex.ofReal_re]
  exact filter_postselection C _ ρ _ hε0 hε hC hT hρtrace hn herror hmass hoverlap hm (by rwa [hm])

end QuantumAlgorithmResearch.QlsParallelDepth.Postselection
