module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.FiniteSeedProbability
public import Qatlib.Concepts.MatrixWeights.WeightsCore
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!

# Spectral concentration of finite isotropic matrix samples
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset Matrix NormedSpace
open Qatlib.Concepts.MatrixWeights.WeightsCore
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

@[expose] public section

abbrev FinMatrix (k : ℕ) := Matrix (Fin k) (Fin k) ℂ

private theorem exp_chord (t x : ℝ) (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    Real.exp (t * x) ≤ 1 + (Real.exp t - 1) * x := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    (sub_nonneg.mpr hx₁) hx (sub_add_cancel 1 x)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  convert h using 1 <;> ring

/-- A positive matrix bounded by the identity has the same exponential chord
bound as its spectrum, for either sign of the tilt. -/
theorem matrix_exp_chord {k : ℕ} (hk : 0 < k) (M : FinMatrix k) (t : ℝ)
    (hM : M.PosSemidef) (hBound : M ≤ 1) :
    exp (t • M) ≤ 1 + (Real.exp t - 1) • M := by
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let H : HermitianMat (Fin k) ℂ := ⟨M, hM.isHermitian⟩
  have hEig (i : Fin k) : H.H.eigenvalues i ≤ 1 :=
    (Matrix.PosSemidef.le_smul_one_of_eigenvalues_iff hM.isHermitian 1).mpr (by simpa using hBound) i
  have hc : H.cfc (fun x => Real.exp (t * x)) ≤ H.cfc (fun x => 1 + (Real.exp t - 1) * x) := by
    rw [← sub_nonneg, ← HermitianMat.cfc_sub_apply, HermitianMat.cfc_nonneg_iff]
    intro i
    exact sub_nonneg.mpr (exp_chord t _ (hM.eigenvalues_nonneg i) (hEig i))
  have he : H.cfc (fun x => Real.exp (t * x)) = (t • H).exp := by
    rw [HermitianMat.exp, ← HermitianMat.cfc_const_mul_id (r := t),
      ← HermitianMat.cfc_comp_apply]
  have hr : H.cfc (fun x => 1 + (Real.exp t - 1) * x) = 1 + (Real.exp t - 1) • H := by
    rw [HermitianMat.cfc_add_apply, HermitianMat.cfc_const, HermitianMat.cfc_const_mul_id, one_smul]
  rw [he, hr] at hc
  rw [Matrix.le_iff]
  simpa only [HermitianMat.le_iff, HermitianMat.mat_sub, HermitianMat.mat_add, HermitianMat.mat_smul,
    HermitianMat.mat_one, mmw_hermitian_exp_mat] using! hc

/-- Real exponential trace used solely for the concentration proof. -/
noncomputable def exponentialTrace {k : ℕ} (A : FinMatrix k) : ℝ :=
  (Matrix.trace (exp A)).re

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {k : ℕ}

private theorem seedMean_trace_mul (W : FinMatrix k) (X : Ω → FinMatrix k) (μ : ℝ)
    (hMean : (∑ o, X o) = ((Fintype.card Ω : ℝ) * μ) • (1 : FinMatrix k)) :
    seedMean (fun o => (Matrix.trace (W * X o)).re) = μ * (Matrix.trace W).re := by
  unfold seedMean
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hMean,
    Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul]
  simp only [Complex.smul_re]
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- One finite matrix draw contracts the proof to a scalar MGF bound when the mean
of the normalized sample is isotropic. The exponential trace pays only the matrix dimension. -/
theorem finite_matrix_mgf_step (hk : 0 < k) (A : FinMatrix k) (hA : A.IsHermitian)
    (X : Ω → FinMatrix k) (hX : ∀ o, (X o).PosSemidef ∧ X o ≤ 1)
    (μ : ℝ) (hμ : 0 ≤ μ)
    (hMean : (∑ o, X o) = ((Fintype.card Ω : ℝ) * μ) • (1 : FinMatrix k))
    (t : ℝ) (ht : |t| ≤ 1) :
    seedMean (fun o => exponentialTrace (A + t • X o)) ≤
      Real.exp ((t + t ^ 2) * μ) * exponentialTrace A := by
  let W := exp A
  have hW := mmw_exp_positive_trace k A hk hA
  have hEach (o : Ω) : exponentialTrace (A + t • X o) ≤
      exponentialTrace A + (Real.exp t - 1) * (Matrix.trace (W * X o)).re := by
    have hXO : (t • X o).IsHermitian := (hX o).1.isHermitian.smul (by simp [IsSelfAdjoint])
    have hg := matrix_mw_golden_thompson_trace_potential k A (t • X o) hA hXO
    have hm := mmw_trace_mul_mono k W _ _ hW.1 (matrix_exp_chord hk (X o) t (hX o).1 (hX o).2)
    exact hg.trans (by simpa only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul,
      exponentialTrace, W] using hm)
  have hScalar : Real.exp t - 1 ≤ t + t ^ 2 := by
    linarith only [le_abs_self (Real.exp t - 1 - t), Real.abs_exp_sub_one_sub_id_le ht]
  calc
    _ ≤ seedMean (fun o => exponentialTrace A +
        (Real.exp t - 1) * (Matrix.trace (W * X o)).re) := seedMean_mono hEach
    _ = exponentialTrace A + (Real.exp t - 1) * (μ * exponentialTrace A) := by
      rw [seedMean_add, seedMean_const, seedMean_mul, seedMean_trace_mul W X μ hMean]
      rfl
    _ ≤ (1 + (t + t ^ 2) * μ) * exponentialTrace A := by
      have h := mul_le_mul_of_nonneg_right hScalar
        (mul_nonneg hμ (show 0 ≤ exponentialTrace A from hW.2.1.le))
      linear_combination h
    _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [add_comm]; exact Real.add_one_le_exp _) hW.2.1.le

/-- Sum the literal matrices selected by the finite seed tape. -/
noncomputable def sampledMatrixSum (X : Ω → FinMatrix k) {d : ℕ} (seed : Fin d → Ω) :
    FinMatrix k := ∑ i, X (seed i)

omit [Fintype Ω] [Nonempty Ω] in
theorem sampledMatrixSum_hermitian (X : Ω → FinMatrix k) (hX : ∀ o, (X o).PosSemidef)
    {d : ℕ} (seed : Fin d → Ω) : (sampledMatrixSum X seed).IsHermitian :=
  isSelfAdjoint_sum _ fun i _ => (hX (seed i)).isHermitian

/-- The matrix MGF bound for the literal independent seed tape. -/
theorem finite_matrix_mgf (hk : 0 < k) (X : Ω → FinMatrix k)
    (hX : ∀ o, (X o).PosSemidef ∧ X o ≤ 1) (μ : ℝ) (hμ : 0 ≤ μ)
    (hMean : (∑ o, X o) = ((Fintype.card Ω : ℝ) * μ) • (1 : FinMatrix k))
    (t : ℝ) (ht : |t| ≤ 1) (d : ℕ) :
    seedMean (fun seed : Fin d → Ω => exponentialTrace (t • sampledMatrixSum X seed)) ≤
      (k : ℝ) * Real.exp ((d : ℝ) * ((t + t ^ 2) * μ)) := by
  induction d with
  | zero =>
    simp [sampledMatrixSum, exponentialTrace, seedMean_const]
  | succ d ih =>
    let e : ((Fin d → Ω) × Ω) ≃ (Fin (d + 1) → Ω) :=
      (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => Ω))
    rw [← seedMean_equiv e, seedMean_prod
      (fun prior last => exponentialTrace (t • sampledMatrixSum X (e (prior, last))))]
    calc
      _ ≤ seedMean (fun prior : Fin d → Ω =>
          Real.exp ((t + t ^ 2) * μ) * exponentialTrace (t • sampledMatrixSum X prior)) := by
        refine seedMean_mono fun prior => ?_
        change seedMean (fun last => exponentialTrace (t • sampledMatrixSum X (Fin.snoc prior last))) ≤ _
        simp only [sampledMatrixSum, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, smul_add]
        change seedMean (fun last => exponentialTrace ((t • sampledMatrixSum X prior) + t • X last)) ≤ _
        exact finite_matrix_mgf_step hk _
          ((sampledMatrixSum_hermitian X (fun o => (hX o).1) prior).smul (by simp [IsSelfAdjoint]))
          X hX μ hμ hMean t ht
      _ = Real.exp ((t + t ^ 2) * μ) *
          seedMean (fun prior : Fin d → Ω => exponentialTrace (t • sampledMatrixSum X prior)) :=
        seedMean_mul _ _
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)).trans_eq ?_
        calc
          _ = (k : ℝ) * (Real.exp ((t + t ^ 2) * μ) *
              Real.exp ((d : ℝ) * ((t + t ^ 2) * μ))) := by ring
          _ = _ := by rw [← Real.exp_add, Nat.cast_succ]; congr 2; ring

/-- A spectral value above the threshold yields a large exponential trace. -/
theorem exponentialTrace_ge (A : FinMatrix k) (hA : A.IsHermitian) (c : ℝ)
    (hBad : ¬ A ≤ c • (1 : FinMatrix k)) : Real.exp c ≤ exponentialTrace A := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, c < hA.eigenvalues i := by
    by_contra! h
    exact hBad ((Matrix.PosSemidef.le_smul_one_of_eigenvalues_iff hA c).mp h)
  have hSum : exponentialTrace A = ∑ j, Real.exp (hA.eigenvalues j) := by
    let U := Unitary.toUnits hA.eigenvectorUnitary
    have hd : A = (U : FinMatrix k) * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
        (↑U⁻¹ : FinMatrix k) := hA.spectral_theorem
    unfold exponentialTrace
    conv_lhs => rw [hd, Matrix.exp_units_conj, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp only [Units.inv_mul, Matrix.one_mul, Matrix.exp_diagonal, Matrix.trace_diagonal,
      Complex.re_sum, Pi.exp_def, ← Complex.exp_eq_exp_ℂ, Complex.exp_ofReal_re]
  rw [hSum]
  exact (Real.exp_le_exp.mpr hi.le).trans (single_le_sum (fun j _ => Real.exp_nonneg _) (mem_univ i))

/-- A positive real rescaling reflects positive semidefiniteness. -/
theorem psd_of_pos_smul (A : FinMatrix k) {t : ℝ} (ht : 0 < t)
    (h : (t • A).PosSemidef) : A.PosSemidef := by
  have hs := h.rsmul (inv_nonneg.mpr ht.le)
  simpa only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] using hs

/-- A finite sample sum fails the simultaneous spectral comparison only if one of
its two exponential trace potentials is too large. -/
theorem finite_matrix_spectral_failure (hk : 0 < k) (X : Ω → FinMatrix k)
    (hX : ∀ o, (X o).PosSemidef ∧ X o ≤ 1) (μ : ℝ) (hμ : 0 ≤ μ)
    (hMean : (∑ o, X o) = ((Fintype.card Ω : ℝ) * μ) • (1 : FinMatrix k))
    (d : ℕ) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    seedChance (fun seed : Fin d → Ω =>
      ¬ ((1 - ε) * (d : ℝ) * μ) • (1 : FinMatrix k) ≤ sampledMatrixSum X seed ∨
      ¬ sampledMatrixSum X seed ≤ ((1 + ε) * (d : ℝ) * μ) • (1 : FinMatrix k)) ≤
      2 * (k : ℝ) * Real.exp (-(d : ℝ) * μ * ε ^ 2 / 4) := by
  let t := ε / 2
  let upper := (1 + ε) * (d : ℝ) * μ
  let lower := (1 - ε) * (d : ℝ) * μ
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : |t| ≤ 1 := by rw [abs_of_pos ht]; dsimp [t]; linarith
  have hHerm (seed : Fin d → Ω) := sampledMatrixSum_hermitian X (fun o => (hX o).1) seed
  have hPos (a : ℝ) (seed : Fin d → Ω) :
      0 ≤ exponentialTrace (a • sampledMatrixSum X seed) :=
    (mmw_exp_positive_trace k _ hk ((hHerm seed).smul_real a)).2.1.le
  have hUpper :
      seedChance (fun seed : Fin d → Ω => ¬ sampledMatrixSum X seed ≤ upper • (1 : FinMatrix k)) ≤
        (k : ℝ) * Real.exp (-(d : ℝ) * μ * ε ^ 2 / 4) := by
    have hEvent (seed : Fin d → Ω) (hBad : ¬ sampledMatrixSum X seed ≤ upper • (1 : FinMatrix k)) :
        Real.exp (t * upper) ≤ exponentialTrace (t • sampledMatrixSum X seed) := by
      apply exponentialTrace_ge _ ((hHerm seed).smul_real t)
      intro h
      apply hBad
      rw [Matrix.le_iff] at h ⊢
      apply psd_of_pos_smul _ ht
      simpa only [smul_sub, smul_smul] using h
    refine (seedChance_mono hEvent).trans
      ((seedChance_ge _ (hPos t) _ (Real.exp_pos _)).trans ?_)
    refine (div_le_div_of_nonneg_right (finite_matrix_mgf hk X hX μ hμ hMean t ht₁ d)
      (Real.exp_nonneg _)).trans_eq ?_
    rw [mul_div_assoc, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
    congr 2
    dsimp [t, upper]
    ring
  have hLower :
      seedChance (fun seed : Fin d → Ω => ¬ lower • (1 : FinMatrix k) ≤ sampledMatrixSum X seed) ≤
        (k : ℝ) * Real.exp (-(d : ℝ) * μ * ε ^ 2 / 4) := by
    have hEvent (seed : Fin d → Ω) (hBad : ¬ lower • (1 : FinMatrix k) ≤ sampledMatrixSum X seed) :
        Real.exp (-t * lower) ≤ exponentialTrace (-t • sampledMatrixSum X seed) := by
      apply exponentialTrace_ge _ ((hHerm seed).smul_real (-t))
      intro h
      apply hBad
      rw [Matrix.le_iff] at h ⊢
      apply psd_of_pos_smul _ ht
      rw [show t • (sampledMatrixSum X seed - lower • (1 : FinMatrix k)) =
          (-t * lower) • (1 : FinMatrix k) - (-t) • sampledMatrixSum X seed by module]
      exact h
    refine (seedChance_mono hEvent).trans
      ((seedChance_ge _ (hPos (-t)) _ (Real.exp_pos _)).trans ?_)
    refine (div_le_div_of_nonneg_right (finite_matrix_mgf hk X hX μ hμ hMean (-t) (by rwa [abs_neg]) d)
      (Real.exp_nonneg _)).trans_eq ?_
    rw [mul_div_assoc, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
    congr 2
    dsimp [t, lower]
    ring
  exact (seedChance_or _ _).trans ((add_le_add hLower hUpper).trans_eq (by ring))

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
