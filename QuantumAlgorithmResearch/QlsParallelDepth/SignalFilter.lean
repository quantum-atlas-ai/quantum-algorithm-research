module

public import QuantumAlgorithmResearch.QlsParallelDepth.ScheduledFilter
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Tactic.Linarith

/-!

The Fourier tail bounds the operator error on the signal register before its
normalized postselection.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.SignalFilter

open SegmentProgram ScheduledFilter

/-- Signed evaluation of a scalar phase. -/
noncomputable def phasePower (z : ℂ) (k : ℤ) : ℂ :=
  (if k < 0 then star z else z) ^ k.natAbs

/-- The retained polynomial evaluated on one phase. -/
noncomputable def response (h : ℝ) (u J : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc (-((u * J : ℕ) : ℤ)) ((u * J : ℕ) : ℤ),
    (coefficient h u J k : ℂ) * phasePower z k

private theorem boxBound (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (u J : ℕ) (hu : 0 < u) (k : ℤ) :
    (0 ≤ coefficient h u J k ∧ coefficient h u J k ≤ FourierMass.boxWeight h k) ∧
    (u * J ≤ k.natAbs →
      coefficient h u J k ≤ FourierMass.boxWeight h k * (1 / 4 : ℝ) ^ J) := by
  have hbase : 0 ≤ FourierMass.boxWeight h k := by
    unfold FourierMass.boxWeight
    exact div_nonneg (sq_nonneg _) hh.le
  have heq : FourierMass.boxWeight h (k.natAbs : ℤ) = FourierMass.boxWeight h k := by
    cases k with
    | ofNat n => rfl
    | negSucc n => exact (FourierMass.boxWeight_neg h hh hh1 ((n + 1 : ℕ) : ℤ)).symm
  obtain ⟨h0, hdecay⟩ := FilterLcu.windowedCoeff_bounds u J k.natAbs hu
    (fun j => FourierMass.boxWeight h j) (by simpa only [heq] using hbase)
  change 0 ≤ coefficient h u J k at h0
  change coefficient h u J k ≤ _ at hdecay
  rw [heq] at hdecay
  refine ⟨⟨h0, hdecay.trans ?_⟩, fun hk => ?_⟩
  · simpa using mul_le_mul_of_nonneg_left
      (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)) hbase
  · have hJ : J ≤ k.natAbs / u := (Nat.le_div_iff_mul_le hu).2 (by rwa [Nat.mul_comm])
    simpa only [min_eq_left hJ] using hdecay

private theorem termNorm (h : ℝ) (u J : ℕ) (z : ℂ) (hz : ‖z‖ = 1) (k : ℤ)
    (hk : 0 ≤ coefficient h u J k) :
    ‖(coefficient h u J k : ℂ) * phasePower z k‖ = coefficient h u J k := by
  unfold phasePower
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk, norm_pow]
  split <;> simp [hz]

/-- The retained polynomial is contractive at each unit-modulus phase. -/
theorem response_norm_le_one (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (u J : ℕ)
    (hu : 0 < u) (z : ℂ) (hz : ‖z‖ = 1) : ‖response h u J z‖ ≤ 1 := by
  unfold response
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans
    (FourierMass.boxWeight_sum_le_one h hh hh1 _))
  rw [termNorm h u J z hz k (boxBound h hh hh1 u J hu k).1.1]
  exact (boxBound h hh hh1 u J hu k).1.2

/-- Truncation of the infinite series is uniformly bounded by its coefficient tail. -/
theorem response_tail (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (u J : ℕ)
    (hu : 0 < u) (z f : ℂ) (hz : ‖z‖ = 1)
    (hf : HasSum (fun k : ℤ => (coefficient h u J k : ℂ) * phasePower z k) f) :
    ‖response h u J z - f‖ ≤ (1 / 4 : ℝ) ^ J := by
  classical
  let s := Finset.Icc (-((u * J : ℕ) : ℤ)) ((u * J : ℕ) : ℤ)
  let d : ℝ := (1 / 4 : ℝ) ^ J
  have htail : HasSum (fun k : {k : ℤ // k ∉ s} =>
      (coefficient h u J k.val : ℂ) * phasePower z k.val) (f - response h u J z) := by
    apply (s.hasSum_compl_iff (f := fun k : ℤ =>
      (coefficient h u J k : ℂ) * phasePower z k)).mpr
    simpa only [response, s, sub_add_cancel] using hf
  have hb := FourierMass.boxWeight_hasSum h hh hh1
  have hbt : HasSum (fun k : {k : ℤ // k ∉ s} => FourierMass.boxWeight h k.val)
      (1 - ∑ k ∈ s, FourierMass.boxWeight h k) := by
    apply s.hasSum_compl_iff.mpr
    simpa only [sub_add_cancel] using hb
  rw [norm_sub_rev]
  refine (htail.norm_le_of_bounded (hbt.mul_right d) fun k => ?_).trans ?_
  · rw [termNorm h u J z hz k.val (boxBound h hh hh1 u J hu k.val).1.1]
    apply (boxBound h hh hh1 u J hu k.val).2
    have hk := k.property
    simp only [s, Finset.mem_Icc] at hk
    omega
  · have hn : 0 ≤ ∑ k ∈ s, FourierMass.boxWeight h k := Finset.sum_nonneg fun k _ => by
      unfold FourierMass.boxWeight
      exact div_nonneg (sq_nonneg _) hh.le
    exact mul_le_of_le_one_left (by positivity) (by linarith)

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

private theorem mulPowIntertwine {m : ℕ} (V : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (B : Matrix (Fin (2 ^ m)) K ℂ) (z : K → ℂ) (hv : V * B = B * diagonal z) (n : ℕ) :
    V ^ n * B = B * diagonal (fun i => z i ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hv, Matrix.mul_assoc,
      Matrix.diagonal_mul_diagonal]
    simp only [pow_succ']

/-- Resolve the scheduled block on the invariant walk modes used by the signal. -/
theorem selectSuccess_on_modes {m : ℕ} (V : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (B : Matrix (Fin (2 ^ m)) K ℂ) (z : K → ℂ) (h : ℝ) (u J : ℕ) (hd : 0 < u * m)
    (hV : V * B = B * diagonal z)
    (hVstar : Vᴴ * B = B * diagonal (fun i => star (z i))) :
    selectSuccess V h u m J * B = B * diagonal (fun i => response h u J (z i)) := by
  rw [selectSuccess_eq_polynomial _ _ _ _ _ hd, Matrix.sum_mul]
  calc
    _ = ∑ k ∈ Finset.Icc (-((u * J : ℕ) : ℤ)) ((u * J : ℕ) : ℤ),
        B * diagonal (fun i => (coefficient h u J k : ℂ) * phasePower (z i) k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.smul_mul]
      unfold phasePower
      split
      · rw [mulPowIntertwine _ _ _ hVstar, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
        rfl
      · rw [mulPowIntertwine _ _ _ hV, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
        rfl
    _ = _ := by
      rw [← Matrix.mul_sum]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst j
        simp [response, Matrix.sum_apply]
      · simp [hij, Matrix.sum_apply]

/-- Compress the actual success event to the input/output register. -/
noncomputable def compressedSuccess {m : ℕ} (V : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (E : Matrix (Fin (2 ^ m)) I ℂ) (h : ℝ) (u J : ℕ) : Matrix I I ℂ :=
  Eᴴ * selectSuccess V h u m J * E

/-- Compression by a contraction preserves the uniform error on active modes. -/
theorem compressed_diagonal_error (E : Matrix K I ℂ) (f g : K → ℂ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hE : ‖E‖ ≤ 1) (hfg : ∀ i, ‖f i - g i‖ ≤ δ) :
    ‖Eᴴ * diagonal f * E - Eᴴ * diagonal g * E‖ ≤ δ := by
  have hdiag : ‖diagonal f - diagonal g‖ ≤ δ := by
    rw [Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hδ).2 hfg
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  calc
    _ ≤ ‖Eᴴ * (diagonal f - diagonal g)‖ * ‖E‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖Eᴴ‖ * ‖diagonal f - diagonal g‖ * ‖E‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ δ := by
      rw [Matrix.l2_opNorm_conjTranspose]
      calc
        _ ≤ 1 * δ * 1 := by gcongr
        _ = _ := by simp

/-- Compress the actual schedule and bound its error by the retained Fourier tail. -/
theorem compressed_filter {m : ℕ} (V : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (B : Matrix (Fin (2 ^ m)) K ℂ) (E : Matrix K I ℂ) (z f : K → ℂ)
    (h : ℝ) (u J : ℕ) (hu : 0 < u) (hm : 0 < m) (hh : 0 < h) (hh1 : h ≤ 1)
    (hB : Bᴴ * B = 1) (hE : ‖E‖ ≤ 1)
    (hV : V * B = B * diagonal z) (hVstar : Vᴴ * B = B * diagonal (fun i => star (z i)))
    (hz : ∀ i, ‖z i‖ = 1)
    (hf : ∀ i, HasSum (fun k : ℤ => (coefficient h u J k : ℂ) * phasePower (z i) k) (f i)) :
    let C := compressedSuccess V (B * E) h u J
    ‖C‖ ≤ 1 ∧ ‖C - Eᴴ * diagonal f * E‖ ≤ (1 / 4 : ℝ) ^ J := by
  have hC : compressedSuccess V (B * E) h u J =
      Eᴴ * diagonal (fun i => response h u J (z i)) * E := by
    unfold compressedSuccess
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc _ _ (B * E), ← Matrix.mul_assoc (selectSuccess V h u m J) B E,
      selectSuccess_on_modes V B z h u J (Nat.mul_pos hu hm) hV hVstar]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ B, hB, Matrix.one_mul]
  dsimp only
  rw [hC]
  refine ⟨?_, compressed_diagonal_error E _ _ (by positivity) hE fun i =>
    response_tail h hh hh1 u J hu _ _ (hz i) (hf i)⟩
  have hzero : Eᴴ * diagonal (0 : K → ℂ) * E = 0 := by simp
  simpa only [hzero, sub_zero] using
    compressed_diagonal_error E (fun i => response h u J (z i)) 0 (by norm_num : (0 : ℝ) ≤ 1) hE
      (fun i => by simpa only [Pi.zero_apply, sub_zero] using response_norm_le_one h hh hh1 u J hu _ (hz i))

end QuantumAlgorithmResearch.QlsParallelDepth.SignalFilter
