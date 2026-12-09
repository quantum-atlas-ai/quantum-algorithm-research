module

public import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetTwirl
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelStructureKraus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!

# The physical cone of the qubit phase twirl

The six retained Choi entries give a scalar complete-positivity and
trace-nonincreasing criterion, including singular coherence blocks.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Foundations.PureStateMath
open scoped BigOperators ComplexOrder

/-- The four-phase Choi matrix in input-output pair order, with the two
coherence entries determined by one complex parameter. -/
@[expose] public def phaseConeChoi (a b c d : ℝ) (z : ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal (fun i =>
    ((if i.1 = 0 then if i.2 = 0 then a else b else if i.2 = 0 then c else d : ℝ) : ℂ)) +
      Matrix.single (0, 0) (1, 1) z + Matrix.single (1, 1) (0, 0) (star z)

/-- The principal matrix on the two equal-index Choi coordinates. -/
private def coherenceBlock (a d : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a : ℂ), z; star z, (d : ℂ)]

/-- The determinant of the coherence block is real and equals its diagonal
product minus the coherence norm squared. -/
private theorem coherenceBlock_det (a d : ℝ) (z : ℂ) :
    (coherenceBlock a d z).det = ((a * d - Complex.normSq z : ℝ) : ℂ) := by
  have hNorm : z * star z = (Complex.normSq z : ℂ) := by
    rw [mul_comm]
    exact Complex.normSq_eq_conj_mul_self.symm
  rw [coherenceBlock, Matrix.det_fin_two_of, hNorm, Complex.ofReal_sub, Complex.ofReal_mul]

/-- The nonnegative trace and determinant give nonnegative eigenvalues
without division by a diagonal entry. -/
private theorem coherenceBlock_psd (a d : ℝ) (z : ℂ)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hz : Complex.normSq z ≤ a * d) :
    (coherenceBlock a d z).PosSemidef := by
  have hH : (coherenceBlock a d z).IsHermitian := by
    apply Matrix.IsHermitian.ext_iff.mpr
    intro i j
    fin_cases i <;> fin_cases j <;> simp [coherenceBlock]
  have ht : hH.eigenvalues 0 + hH.eigenvalues 1 = a + d := by
    have h := congrArg Complex.re hH.trace_eq_sum_eigenvalues
    simpa [coherenceBlock, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using h.symm
  have hp : hH.eigenvalues 0 * hH.eigenvalues 1 = a * d - Complex.normSq z := by
    have h := hH.det_eq_prod_eigenvalues
    rw [coherenceBlock_det, Fin.prod_univ_two] at h
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul]
    exact h.symm
  have hp0 : 0 ≤ hH.eigenvalues 0 * hH.eigenvalues 1 := by
    rw [hp]
    exact sub_nonneg.mpr hz
  have h0 : 0 ≤ hH.eigenvalues 0 := by
    apply le_of_not_gt
    intro h
    exact (not_lt_of_ge hp0) (mul_neg_of_neg_of_pos h (by linarith))
  have h1 : 0 ≤ hH.eigenvalues 1 := by
    apply le_of_not_gt
    intro h
    exact (not_lt_of_ge hp0) (mul_neg_of_pos_of_neg (by linarith) h)
  apply hH.posSemidef_iff_eigenvalues_nonneg.mpr
  change ∀ i, 0 ≤ hH.eigenvalues i
  intro i
  fin_cases i
  · exact h0
  · exact h1

/-- The four diagonal inequalities and a single determinant inequality
characterize positivity of the masked qubit Choi matrix. -/
public theorem phaseConeChoi_posSemidef_iff (a b c d : ℝ) (z : ℂ) :
    (phaseConeChoi a b c d z).PosSemidef ↔
      0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ Complex.normSq z ≤ a * d := by
  constructor
  · intro h
    have hsub :
        (phaseConeChoi a b c d z).submatrix (fun i : Fin 2 => (i, i))
          (fun i : Fin 2 => (i, i)) = coherenceBlock a d z := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [phaseConeChoi, coherenceBlock, Matrix.submatrix_apply,
          Matrix.diagonal_apply, Matrix.single_apply]
    have hdet := (h.submatrix (fun i : Fin 2 => (i, i))).det_nonneg
    rw [hsub, coherenceBlock_det] at hdet
    have hreal (i j : Fin 2) := (RCLike.nonneg_iff.mp (h.diag_nonneg (i := (i, j)))).1
    refine ⟨?_, ?_, ?_, ?_, sub_nonneg.mp (Complex.zero_le_real.mp hdet)⟩
    · simpa [phaseConeChoi, Matrix.diagonal_apply, Matrix.single_apply] using hreal 0 0
    · simpa [phaseConeChoi, Matrix.diagonal_apply, Matrix.single_apply] using hreal 0 1
    · simpa [phaseConeChoi, Matrix.diagonal_apply, Matrix.single_apply] using hreal 1 0
    · simpa [phaseConeChoi, Matrix.diagonal_apply, Matrix.single_apply] using hreal 1 1
  · rintro ⟨ha, hb, hc, hd, hz⟩
    let V : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ := fun p j => if p = (j, j) then 1 else 0
    let w : Fin 2 × Fin 2 → ℂ := fun p =>
      if p = (0, 1) then (b : ℂ) else if p = (1, 0) then (c : ℂ) else 0
    have hw : (Matrix.diagonal w).PosSemidef := by
      apply Matrix.posSemidef_diagonal_iff.mpr
      intro p
      simp only [w]
      split
      · exact Complex.zero_le_real.mpr hb
      split
      · exact Complex.zero_le_real.mpr hc
      · exact le_rfl
    have hdecomp :
        phaseConeChoi a b c d z = V * coherenceBlock a d z * Vᴴ + Matrix.diagonal w := by
      ext p q
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      obtain ⟨i, j⟩ := p
      obtain ⟨k, l⟩ := q
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp [phaseConeChoi, coherenceBlock, V, w, Matrix.diagonal_apply,
          Matrix.single_apply]
    rw [hdecomp]
    exact ((coherenceBlock_psd a d z ha hd hz).mul_mul_conjTranspose_same V).add hw

/-- The diagonal entries of a positive semidefinite Choi matrix are real. -/
private theorem coercion_re_diagonal {J : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hJ : J.PosSemidef) (p : Fin 2 × Fin 2) : ((J p p).re : ℂ) = J p p := by
  apply Complex.ext
  · exact Complex.ofReal_re _
  · rw [Complex.ofReal_im]
    exact (RCLike.nonneg_iff.mp (hJ.diag_nonneg (i := p))).2.symm

/-- The diagonal coordinates of the Choi cone sum to the traces on the
two basis input states. -/
private theorem phaseCone_endpoints (T : Operator 2 →ₗ[ℂ] Operator 2)
    {a b c d : ℝ} {z : ℂ} (hJ : ChoiMatrix (quarterPhaseTwirl T) = phaseConeChoi a b c d z) :
    Matrix.trace (T (matrixUnit 0 0)) = ((a + b : ℝ) : ℂ) ∧
      Matrix.trace (T (matrixUnit 1 1)) = ((c + d : ℝ) : ℂ) := by
  have hdiag (i j : Fin 2) : ChoiMatrix T (i, j) (i, j) = phaseConeChoi a b c d z (i, j) (i, j) := by
    rw [← hJ, quarterPhaseTwirl_choi_mask, if_pos rfl]
  have htrace (i : Fin 2) : Matrix.trace (T (matrixUnit i i)) =
      ChoiMatrix T (i, 0) (i, 0) + ChoiMatrix T (i, 1) (i, 1) := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, ChoiMatrix]
  constructor
  · rw [htrace, hdiag, hdiag]
    simp [phaseConeChoi, Matrix.diagonal_apply, Matrix.single_apply, Complex.ofReal_add]
  · rw [htrace, hdiag, hdiag]
    simp [phaseConeChoi, Matrix.diagonal_apply, Matrix.single_apply, Complex.ofReal_add]

/-- A twirled qubit operation is CP and TNI exactly when its Choi matrix
belongs to the scalar cone and both endpoint effects are at most one. -/
public theorem quarterPhaseTwirl_cp_tni_iff (T : Operator 2 →ₗ[ℂ] Operator 2) :
    CompletelyPositive (quarterPhaseTwirl T) ∧ TraceNonIncreasing (quarterPhaseTwirl T) ↔
      ∃ (a b c d : ℝ) (z : ℂ),
        ChoiMatrix (quarterPhaseTwirl T) = phaseConeChoi a b c d z ∧
          0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ Complex.normSq z ≤ a * d ∧
          a + b ≤ 1 ∧ c + d ≤ 1 := by
  constructor
  · rintro ⟨hCP, hTNI⟩
    let J := ChoiMatrix (quarterPhaseTwirl T)
    let a := (J (0, 0) (0, 0)).re
    let b := (J (0, 1) (0, 1)).re
    let c := (J (1, 0) (1, 0)).re
    let d := (J (1, 1) (1, 1)).re
    let z := J (0, 0) (1, 1)
    have hp : J.PosSemidef := (clause2_conj1 (quarterPhaseTwirl T)).mp hCP
    have hrev : J (1, 1) (0, 0) = star z :=
      (Matrix.IsHermitian.ext_iff.mp hp.isHermitian (1, 1) (0, 0)).symm
    have hz (i j k l : Fin 2) (h : i.val + l.val ≠ k.val + j.val) :
        J (i, j) (k, l) = 0 := by
      change ChoiMatrix (quarterPhaseTwirl T) (i, j) (k, l) = 0
      rw [quarterPhaseTwirl_choi_mask, if_neg h]
    have hJ : J = phaseConeChoi a b c d z := by
      apply Matrix.ext
      rintro ⟨i, j⟩ ⟨k, l⟩
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp (disch := decide) [phaseConeChoi, Matrix.diagonal_apply, Matrix.single_apply,
          a, b, c, d, z, coercion_re_diagonal hp, hz, hrev]
    have hpsd : (phaseConeChoi a b c d z).PosSemidef := by
      rw [← hJ]
      exact hp
    have hcone := (phaseConeChoi_posSemidef_iff a b c d z).mp hpsd
    obtain ⟨h0, h1⟩ := (quarterPhaseTwirl_tni_iff T).mp hTNI
    obtain ⟨he0, he1⟩ := phaseCone_endpoints T hJ
    rw [he0, Complex.ofReal_re] at h0
    rw [he1, Complex.ofReal_re] at h1
    exact ⟨a, b, c, d, z, hJ, hcone.1, hcone.2.1, hcone.2.2.1, hcone.2.2.2.1,
      hcone.2.2.2.2, h0, h1⟩
  · rintro ⟨a, b, c, d, z, hJ, ha, hb, hc, hd, hz, h0, h1⟩
    constructor
    · apply (clause2_conj1 (quarterPhaseTwirl T)).mpr
      rw [hJ, phaseConeChoi_posSemidef_iff]
      exact ⟨ha, hb, hc, hd, hz⟩
    · obtain ⟨he0, he1⟩ := phaseCone_endpoints T hJ
      apply (quarterPhaseTwirl_tni_iff T).mpr
      rw [he0, he1, Complex.ofReal_re, Complex.ofReal_re]
      exact ⟨h0, h1⟩

/-- On a joint input the success trace uses the diagonal populations
of the supplied input and the two endpoint effects of the qubit cone. -/
public theorem quarterPhaseTwirl_reference_trace
    (T : Operator 2 →ₗ[ℂ] Operator 2) {a b c d : ℝ} {z : ℂ}
    (hJ : ChoiMatrix (quarterPhaseTwirl T) = phaseConeChoi a b c d z)
    (r : ℕ) (X : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ) :
    Matrix.trace (ChannelAmplification (quarterPhaseTwirl T) r X) =
      ∑ i : Fin r, (X (i, 0) (i, 0) * ((a + b : ℝ) : ℂ) +
        X (i, 1) (i, 1) * ((c + d : ℝ) : ℂ)) := by
  obtain ⟨he0, he1⟩ := phaseCone_endpoints T hJ
  rw [Matrix.trace, Fintype.sum_prod_type]
  change (∑ i : Fin r, Matrix.trace (quarterPhaseTwirl T (fun j k => X (i, j) (i, k)))) = _
  refine Finset.sum_congr rfl (fun i _ => ?_)
  let block : Operator 2 := Matrix.of (fun j k => X (i, j) (i, k))
  change Matrix.trace (quarterPhaseTwirl T block) = _
  have h0 : block 0 0 = X (i, 0) (i, 0) := rfl
  have h1 : block 1 1 = X (i, 1) (i, 1) := rfl
  rw [quarterPhaseTwirl_trace, he0, he1, h0, h1]

/-- A normalized joint input has success mass at least the lesser of the
two endpoint effects, independently of how it is correlated with the reference. -/
public theorem quarterPhaseTwirl_reference_success_lower
    (T : Operator 2 →ₗ[ℂ] Operator 2) {a b c d : ℝ} {z : ℂ}
    (hJ : ChoiMatrix (quarterPhaseTwirl T) = phaseConeChoi a b c d z)
    (r : ℕ) (X : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ)
    (hX : X.PosSemidef) (htrace : Matrix.trace X = 1) :
    min (a + b) (c + d) ≤ (Matrix.trace (ChannelAmplification (quarterPhaseTwirl T) r X)).re := by
  let p := min (a + b) (c + d)
  have hweights : (∑ i : Fin r, ((X (i, 0) (i, 0)).re + (X (i, 1) (i, 1)).re)) = 1 := by
    have h := congrArg Complex.re htrace
    simpa only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.re_sum, Complex.add_re, Complex.one_re] using h
  rw [quarterPhaseTwirl_reference_trace T hJ, Complex.re_sum]
  calc
    p = ∑ i : Fin r, ((X (i, 0) (i, 0)).re + (X (i, 1) (i, 1)).re) * p := by
      rw [← Finset.sum_mul, hweights, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have h0 := RCLike.nonneg_iff.mp (hX.diag_nonneg (i := (i, 0)))
      have h1 := RCLike.nonneg_iff.mp (hX.diag_nonneg (i := (i, 1)))
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) h0.1)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) h1.1)

end QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
