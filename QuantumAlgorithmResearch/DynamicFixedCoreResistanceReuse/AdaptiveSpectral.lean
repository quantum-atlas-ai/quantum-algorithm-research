module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.SpectralSampling
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.LayeredSeedRun
import Mathlib.Tactic.LinearCombination

/-!

# Conditional trace concentration with deterministic variance envelopes
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset Matrix NormedSpace
open Qatlib.Concepts.MatrixWeights.WeightsCore
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

@[expose] public section

variable {k : ℕ} {Ω S : Type}

/-- The scalar second-order exponential inequality lifts to a Hermitian
matrix when the tilt times the operator norm is at most one. -/
theorem matrix_exp_second_order (hk : 0 < k) (X : FinMatrix k) (hX : X.IsHermitian)
    (t : ℝ) (ht : |t| * ‖X‖ ≤ 1) :
    exp (t • X) ≤ 1 + t • X + t ^ 2 • X ^ 2 := by
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let H : HermitianMat (Fin k) ℂ := ⟨X, hX⟩
  have hSpectral (i : Fin k) : |t * H.H.eigenvalues i| ≤ 1 := by
    change |t * hX.eigenvalues i| ≤ 1
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (by
      simpa only [Real.norm_eq_abs] using!
        spectrum.norm_le_norm_of_mem (hX.eigenvalues_mem_spectrum_real i)) (abs_nonneg t)).trans ht
  have hc : H.cfc (fun x => Real.exp (t * x)) ≤ H.cfc (fun x => 1 + t * x + t ^ 2 * x ^ 2) := by
    rw [← sub_nonneg, ← HermitianMat.cfc_sub_apply, HermitianMat.cfc_nonneg_iff]
    intro i
    have he := Real.abs_exp_sub_one_sub_id_le (hSpectral i)
    have hh := (le_abs_self _).trans he
    rw [mul_pow] at hh
    linarith only [hh]
  have he : H.cfc (fun x => Real.exp (t * x)) = (t • H).exp := by
    rw [HermitianMat.exp, ← HermitianMat.cfc_const_mul_id (r := t), ← HermitianMat.cfc_comp_apply]
  have hr : H.cfc (fun x => 1 + t * x + t ^ 2 * x ^ 2) = 1 + t • H + t ^ 2 • H ^ 2 := by
    rw [HermitianMat.cfc_add_apply, HermitianMat.cfc_add_apply, HermitianMat.cfc_const,
      HermitianMat.cfc_const_mul_id, HermitianMat.cfc_const_mul, HermitianMat.cfc_pow, one_smul]
  rw [he, hr] at hc
  rw [Matrix.le_iff]
  simpa only [HermitianMat.le_iff, HermitianMat.mat_sub, HermitianMat.mat_add, HermitianMat.mat_smul,
    HermitianMat.mat_pow, HermitianMat.mat_one, mmw_hermitian_exp_mat] using! hc

variable [Fintype Ω] [Nonempty Ω]

/-- The conditional trace step uses the second moment cap alone. The
increments may depend on a previous state fixed for the current draw. -/
theorem adaptive_matrix_mgf_step (hk : 0 < k) (A : FinMatrix k) (hA : A.IsHermitian)
    (Y : Ω → FinMatrix k) (hY : ∀ o, (Y o).IsHermitian)
    (v : ℝ) (hZero : ∑ o, Y o = 0)
    (hVar : (∑ o, Y o ^ 2) ≤ ((Fintype.card Ω : ℝ) * v) • (1 : FinMatrix k))
    (t : ℝ) (ht : ∀ o, |t| * ‖Y o‖ ≤ 1) :
    seedMean (fun o => exponentialTrace (A + t • Y o)) ≤
      Real.exp (t ^ 2 * v) * exponentialTrace A := by
  let W := exp A
  have hW := mmw_exp_positive_trace k A hk hA
  have hEach (o : Ω) : exponentialTrace (A + t • Y o) ≤ exponentialTrace A +
      t * (Matrix.trace (W * Y o)).re + t ^ 2 * (Matrix.trace (W * Y o ^ 2)).re := by
    have hTilt : (t • Y o).IsHermitian := (hY o).smul_real t
    have hGT := matrix_mw_golden_thompson_trace_potential k A (t • Y o) hA hTilt
    have hMono := mmw_trace_mul_mono k W _ _ hW.1 (matrix_exp_second_order hk (Y o) (hY o) t (ht o))
    exact hGT.trans (by simpa only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul,
      exponentialTrace, W] using hMono)
  have hFirst : seedMean (fun o => (Matrix.trace (W * Y o)).re) = 0 := by
    unfold seedMean
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hZero, Matrix.mul_zero, Matrix.trace_zero,
      Complex.zero_re, zero_div]
  have hCard : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hSecond : seedMean (fun o => (Matrix.trace (W * Y o ^ 2)).re) ≤ v * exponentialTrace A := by
    unfold seedMean
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
    apply (div_le_iff₀ hCard).mpr
    have hm := mmw_trace_mul_mono k W _ _ hW.1 hVar
    simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Complex.smul_re, smul_eq_mul] at hm
    exact hm.trans_eq (by unfold exponentialTrace W; ring)
  calc
    _ ≤ seedMean (fun o => exponentialTrace A + t * (Matrix.trace (W * Y o)).re +
        t ^ 2 * (Matrix.trace (W * Y o ^ 2)).re) := seedMean_mono hEach
    _ = exponentialTrace A + t ^ 2 * seedMean (fun o => (Matrix.trace (W * Y o ^ 2)).re) := by
      rw [seedMean_add, seedMean_add, seedMean_const, seedMean_mul, seedMean_mul, hFirst, mul_zero, add_zero]
    _ ≤ (1 + t ^ 2 * v) * exponentialTrace A := by
      have hh := mul_le_mul_of_nonneg_left hSecond (sq_nonneg t)
      linear_combination hh
    _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [add_comm]; exact Real.add_one_le_exp _) hW.2.1.le

/-- Accumulate the matrix increments along the actual sequence of states.
The current tape coordinate is consumed after all prior updates. -/
noncomputable def adaptiveMatrixSum (step : ℕ → S → Ω → S) (initial : S)
    (increment : ℕ → S → Ω → FinMatrix k) : (d : ℕ) → (Fin d → Ω) → FinMatrix k
  | 0, _ => 0
  | d + 1, seed =>
    let prior := fun i : Fin d => seed i.castSucc
    adaptiveMatrixSum step initial increment d prior +
      increment d (runSeedLayers step initial d prior) (seed (Fin.last d))

omit [Fintype Ω] [Nonempty Ω] in
/-- The accumulated error remains Hermitian along every seed history. -/
theorem adaptiveMatrixSum_hermitian (step : ℕ → S → Ω → S) (initial : S)
    (increment : ℕ → S → Ω → FinMatrix k) (hHerm : ∀ i s o, (increment i s o).IsHermitian)
    (d : ℕ) (seed : Fin d → Ω) :
    (adaptiveMatrixSum step initial increment d seed).IsHermitian := by
  induction d with
  | zero => exact Matrix.isHermitian_zero
  | succ d ih => exact (ih _).add (hHerm _ _ _)

set_option maxHeartbeats 600000 in
/-- Iterate the conditional trace inequality on a finite tape of adaptive
steps. The envelope is a bound on every conditional second moment. -/
theorem adaptive_matrix_mgf (hk : 0 < k) (step : ℕ → S → Ω → S) (initial : S)
    (inc : ℕ → S → Ω → FinMatrix k) (hHerm : ∀ i s o, (inc i s o).IsHermitian)
    (v : ℕ → ℝ) (hZero : ∀ i s, ∑ o, inc i s o = 0)
    (hVar : ∀ i s, (∑ o, inc i s o ^ 2) ≤ ((Fintype.card Ω : ℝ) * v i) • (1 : FinMatrix k))
    (t : ℝ) (ht : ∀ i s o, |t| * ‖inc i s o‖ ≤ 1) (d : ℕ) :
    seedMean (fun seed : Fin d → Ω => exponentialTrace (t • adaptiveMatrixSum step initial inc d seed)) ≤
      (k : ℝ) * Real.exp (t ^ 2 * ∑ i ∈ range d, v i) := by
  induction d with
  | zero => simp [adaptiveMatrixSum, exponentialTrace, seedMean_const]
  | succ d ih =>
    let e : ((Fin d → Ω) × Ω) ≃ (Fin (d + 1) → Ω) :=
      (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => Ω))
    rw [← seedMean_equiv e, seedMean_prod
      (fun prior last => exponentialTrace (t • adaptiveMatrixSum step initial inc (d + 1) (e (prior, last))))]
    calc
      _ ≤ seedMean (fun prior : Fin d → Ω =>
          Real.exp (t ^ 2 * v d) * exponentialTrace (t • adaptiveMatrixSum step initial inc d prior)) := by
        refine seedMean_mono fun prior => ?_
        change seedMean (fun last => exponentialTrace (t •
          adaptiveMatrixSum step initial inc (d + 1) (Fin.snoc prior last))) ≤ _
        simp only [adaptiveMatrixSum, Fin.snoc_castSucc, Fin.snoc_last, smul_add]
        exact adaptive_matrix_mgf_step hk _
          ((adaptiveMatrixSum_hermitian step initial inc hHerm d prior).smul_real t)
          _ (hHerm d _) _ (hZero d _) (hVar d _) t (ht d _)
      _ = _ := seedMean_mul _ _
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)).trans_eq ?_
        rw [sum_range_succ, mul_add, Real.exp_add]
        ring

/-- A two-sided spectral tail for adjacent, state-dependent transitions
under deterministic conditional variance envelopes. -/
theorem adaptive_matrix_spectral_failure (hk : 0 < k) (step : ℕ → S → Ω → S) (initial : S)
    (inc : ℕ → S → Ω → FinMatrix k) (hHerm : ∀ i s o, (inc i s o).IsHermitian)
    (v : ℕ → ℝ) (hZero : ∀ i s, ∑ o, inc i s o = 0)
    (hVar : ∀ i s, (∑ o, inc i s o ^ 2) ≤ ((Fintype.card Ω : ℝ) * v i) • (1 : FinMatrix k))
    (t ε : ℝ) (ht : 0 < t) (hTilt : ∀ i s o, |t| * ‖inc i s o‖ ≤ 1) (d : ℕ) :
    let errors := adaptiveMatrixSum step initial inc d
    seedChance (fun seed : Fin d → Ω => ¬ (-ε) • (1 : FinMatrix k) ≤ errors seed ∨
      ¬ errors seed ≤ ε • (1 : FinMatrix k)) ≤
      2 * (k : ℝ) * Real.exp (t ^ 2 * (∑ i ∈ range d, v i) - t * ε) := by
  let err := adaptiveMatrixSum step initial inc d
  have hPos (a : ℝ) (seed : Fin d → Ω) : 0 ≤ exponentialTrace (a • err seed) :=
    (mmw_exp_positive_trace k _ hk ((adaptiveMatrixSum_hermitian step initial inc hHerm d seed).smul_real a)).2.1.le
  have hExp (a : ℝ) (ha : |a| = |t|) :
      seedChance (fun seed : Fin d → Ω => ¬ a • err seed ≤ (t * ε) • (1 : FinMatrix k)) ≤
        (k : ℝ) * Real.exp (t ^ 2 * (∑ i ∈ range d, v i) - t * ε) := by
    have hEvent (seed : Fin d → Ω) (hBad : ¬ a • err seed ≤ (t * ε) • (1 : FinMatrix k)) :
        Real.exp (t * ε) ≤ exponentialTrace (a • err seed) :=
      exponentialTrace_ge _ ((adaptiveMatrixSum_hermitian step initial inc hHerm d seed).smul_real a) _ hBad
    refine (seedChance_mono hEvent).trans ((seedChance_ge _ (hPos a) _ (Real.exp_pos _)).trans ?_)
    have hm := adaptive_matrix_mgf hk step initial inc hHerm v hZero hVar a
      (fun i s o => by rw [ha]; exact hTilt i s o) d
    have hsq : a ^ 2 = t ^ 2 := by rw [← sq_abs a, ha, sq_abs]
    refine (div_le_div_of_nonneg_right hm (Real.exp_nonneg _)).trans_eq ?_
    rw [hsq, mul_div_assoc, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, sub_eq_add_neg]
  have hl (seed : Fin d → Ω) (hNot : ¬ (-ε) • (1 : FinMatrix k) ≤ err seed) :
      ¬ (-t) • err seed ≤ (t * ε) • (1 : FinMatrix k) := by
    intro hh
    apply hNot
    rw [Matrix.le_iff] at hh ⊢
    apply psd_of_pos_smul _ ht
    rw [show t • (err seed - (-ε) • (1 : FinMatrix k)) = (t * ε) • (1 : FinMatrix k) - (-t) • err seed by module]
    exact hh
  have hu (seed : Fin d → Ω) (hNot : ¬ err seed ≤ ε • (1 : FinMatrix k)) :
      ¬ t • err seed ≤ (t * ε) • (1 : FinMatrix k) := by
    intro hh
    apply hNot
    rw [Matrix.le_iff] at hh ⊢
    apply psd_of_pos_smul _ ht
    simpa only [smul_sub, smul_smul] using hh
  refine (seedChance_or _ _).trans ((add_le_add ((seedChance_mono hl).trans (hExp (-t) (abs_neg _)))
    ((seedChance_mono hu).trans (hExp t rfl))).trans_eq ?_)
  ring

/-- The conditional drift is computed from the next states of the actual
program on all values of its next finite tape coordinate. -/
noncomputable def matrixDrift (step : ℕ → S → Ω → S) (observable : S → FinMatrix k)
    (i : ℕ) (s : S) : FinMatrix k :=
  (1 / (Fintype.card Ω : ℝ)) • (∑ o, (observable (step i s o) - observable s))

/-- Center the transition by its conditional drift. -/
noncomputable def centeredTransition (step : ℕ → S → Ω → S) (observable : S → FinMatrix k)
    (i : ℕ) (s : S) (o : Ω) : FinMatrix k :=
  observable (step i s o) - observable s - matrixDrift step observable i s

/-- The centered difference has zero conditional mean at every history.
This is a consequence of its definition in terms of the transition. -/
theorem centeredTransition_sum (step : ℕ → S → Ω → S) (observable : S → FinMatrix k) (i : ℕ) (s : S) :
    ∑ o, centeredTransition step observable i s o = 0 := by
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  simp only [centeredTransition, sum_sub_distrib (f := fun o => observable (step i s o) - observable s),
    sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, matrixDrift, smul_smul, mul_one_div_cancel hN,
    one_smul, sub_self]

/-- The predictable drift is accumulated along the same history as the
observed differences. -/
noncomputable def accumulatedDrift (step : ℕ → S → Ω → S) (observable : S → FinMatrix k)
    (initial : S) : (d : ℕ) → (Fin d → Ω) → FinMatrix k
  | 0, _ => 0
  | d + 1, seed =>
    let prior := fun j : Fin d => seed j.castSucc
    accumulatedDrift step observable initial d prior +
      matrixDrift step observable d (runSeedLayers step initial d prior)

omit [Nonempty Ω] in
/-- The drift-corrected matrix increment sum is the measured endpoint
change, minus the predictable drift of the realized path. -/
theorem centeredTransition_telescope (step : ℕ → S → Ω → S) (observable : S → FinMatrix k)
    (initial : S) (d : ℕ) (seed : Fin d → Ω) :
    adaptiveMatrixSum step initial (centeredTransition step observable) d seed =
      observable (runSeedLayers step initial d seed) - observable initial -
        accumulatedDrift step observable initial d seed := by
  induction d with
  | zero => simp [adaptiveMatrixSum, accumulatedDrift, runSeedLayers]
  | succ d ih =>
    simp only [adaptiveMatrixSum, accumulatedDrift, runSeedLayers, centeredTransition, ih]
    abel

/-- Conditional spectral concentration for the measured endpoint change
with its computed drift removed. The size and variance envelopes refer
to the actual centered transitions. -/
theorem realized_matrix_spectral_failure (hk : 0 < k) (step : ℕ → S → Ω → S) (initial : S)
    (observable : S → FinMatrix k) (hHerm : ∀ s, (observable s).IsHermitian) (v : ℕ → ℝ)
    (hVar : ∀ i s, (∑ o, centeredTransition step observable i s o ^ 2) ≤
      ((Fintype.card Ω : ℝ) * v i) • (1 : FinMatrix k))
    (t ε : ℝ) (ht : 0 < t)
    (hTilt : ∀ i s o, |t| * ‖centeredTransition step observable i s o‖ ≤ 1) (d : ℕ) :
    let err (seed : Fin d → Ω) := observable (runSeedLayers step initial d seed) - observable initial -
      accumulatedDrift step observable initial d seed
    seedChance (fun seed : Fin d → Ω => ¬ (-ε) • (1 : FinMatrix k) ≤ err seed ∨
      ¬ err seed ≤ ε • (1 : FinMatrix k)) ≤
      2 * (k : ℝ) * Real.exp (t ^ 2 * (∑ i ∈ range d, v i) - t * ε) := by
  have hD (i : ℕ) (s : S) : (matrixDrift step observable i s).IsHermitian :=
    (show (∑ o : Ω, (observable (step i s o) - observable s)).IsHermitian from
      isSelfAdjoint_sum _ fun o _ => (hHerm (step i s o)).sub (hHerm s)).smul_real _
  have hC (i : ℕ) (s : S) (o : Ω) : (centeredTransition step observable i s o).IsHermitian :=
    ((hHerm (step i s o)).sub (hHerm s)).sub (hD i s)
  have h := adaptive_matrix_spectral_failure hk step initial (centeredTransition step observable) hC v
    (centeredTransition_sum step observable) hVar t ε ht hTilt d
  simpa only [centeredTransition_telescope] using h

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
