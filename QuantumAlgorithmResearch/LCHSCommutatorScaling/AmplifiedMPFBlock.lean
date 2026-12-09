import QuantumAlgorithmResearch.LCHSCommutatorScaling.PauliCommutatorProfile
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointWord
import Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.ReferenceError.RefTraceError

/-! # Actual amplified multiproduct blocks and weighted outer LCU error bounds

Formalizes `mpf-route.tex` Section 1 (Proposition 1.1) and Section 3 (Theorem 3.1):
- exact Gram identity `Cᴴ * C = 1 + (4/9) (V₁ - V₂)ᴴ (V₁ - V₂)` for the raw fourth-order
  multiproduct combination `C = (4/3) V₂ - (1/3) V₁`;
- contraction power telescoping `‖D^r - U^r‖ ≤ r ‖D - U‖` without geometric stability factors,
  including empty registers;
- sixfold oblivious-amplification single-branch bound `‖D_i^r - U_i^r‖ ≤ 6 r ‖C_i - U_i‖`;
- weighted outer LCU error bound
  `‖∑ v_i D_i^r - ∑ v_i U_i^r‖ ≤ 6 C_m T^{p+1} Λ / r^p + 6 r α_Q R_m`;
- output-state normalization stability `τ - e ≤ ‖toEuclidean_fromVec (W *ᵥ ψ)‖`.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The raw fourth-order multiproduct combination `C = (4/3) V₂ - (1/3) V₁` (Proposition 1.1). -/
def rawFourthOrderMPFMatrix (V₁ V₂ : Matrix I I ℂ) : Matrix I I ℂ :=
  ((4 / 3 : ℝ) : ℂ) • V₂ - ((1 / 3 : ℝ) : ℂ) • V₁

/-- Proposition 1.1: for unitaries `V₁, V₂`, the raw fourth-order MPF combination satisfies
`Cᴴ * C = 1 + (4/9) • ((V₁ - V₂)ᴴ * (V₁ - V₂))`. -/
theorem raw_fourth_order_mpf_gram_identity (V₁ V₂ : Matrix I I ℂ)
    (hV₁ : V₁ ∈ Matrix.unitaryGroup I ℂ) (hV₂ : V₂ ∈ Matrix.unitaryGroup I ℂ) :
    let C := rawFourthOrderMPFMatrix V₁ V₂
    Cᴴ * C = (1 : Matrix I I ℂ) +
      ((4 / 9 : ℝ) : ℂ) • ((V₁ - V₂)ᴴ * (V₁ - V₂)) := by
  have h1 : V₁ᴴ * V₁ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hV₁)
  have h2 : V₂ᴴ * V₂ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hV₂)
  dsimp only
  unfold rawFourthOrderMPFMatrix
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
    smul_sub, h1, h2]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Any contraction `‖D‖ ≤ 1` satisfies `‖D ^ r‖ ≤ 1` for all `r : ℕ`, including on empty registers. -/
theorem norm_pow_le_one_of_norm_le_one (D : Matrix I I ℂ) (r : ℕ) (hD : ‖D‖ ≤ 1) :
    ‖D ^ r‖ ≤ 1 := by
  induction r with
  | zero =>
    rw [pow_zero]
    exact l2_norm_one_le
  | succ r ih =>
    rw [pow_succ]
    calc
      ‖D ^ r * D‖ ≤ ‖D ^ r‖ * ‖D‖ := norm_mul_le (D ^ r) D
      _ ≤ 1 * 1 := mul_le_mul ih hD (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1

/-- Contraction power telescoping: if `‖D‖ ≤ 1` and `‖U‖ ≤ 1`, then
`‖D ^ r - U ^ r‖ ≤ r * ‖D - U‖` without any geometric growth factor `A_m^r` (Theorem 3.1). -/
theorem contraction_pow_sub_pow_norm_le (D U : Matrix I I ℂ) (r : ℕ)
    (hD : ‖D‖ ≤ 1) (hU : ‖U‖ ≤ 1) :
    ‖D ^ r - U ^ r‖ ≤ (r : ℝ) * ‖D - U‖ := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    have hsplit : D ^ (r + 1) - U ^ (r + 1) =
        D ^ r * (D - U) + (D ^ r - U ^ r) * U := by
      rw [pow_succ, pow_succ, mul_sub, sub_mul, sub_add_sub_cancel]
    have hDr : ‖D ^ r‖ ≤ 1 := norm_pow_le_one_of_norm_le_one D r hD
    rw [hsplit, Nat.cast_add, Nat.cast_one]
    calc
      ‖D ^ r * (D - U) + (D ^ r - U ^ r) * U‖
          ≤ ‖D ^ r * (D - U)‖ + ‖(D ^ r - U ^ r) * U‖ := norm_add_le _ _
      _ ≤ ‖D ^ r‖ * ‖D - U‖ + ‖D ^ r - U ^ r‖ * ‖U‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1 * ‖D - U‖ + ((r : ℝ) * ‖D - U‖) * 1 :=
          add_le_add
            (mul_le_mul_of_nonneg_right hDr (norm_nonneg _))
            (mul_le_mul ih hU (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg r) (norm_nonneg _)))
      _ = ((r : ℝ) + 1) * ‖D - U‖ := by ring

/-- Single-branch amplified MPF error: when each successful amplified block `D` is a
contraction satisfying `‖D - U‖ ≤ 6 * ‖C - U‖`, its `r`-fold product obeys
`‖D ^ r - U ^ r‖ ≤ 6 * r * ‖C - U‖` (Theorem 3.1). -/
theorem amplified_mpf_single_branch_error (C D U : Matrix I I ℂ) (r : ℕ)
    (hD : ‖D‖ ≤ 1) (hU : ‖U‖ ≤ 1) (hamp : ‖D - U‖ ≤ 6 * ‖C - U‖) :
    ‖D ^ r - U ^ r‖ ≤ 6 * (r : ℝ) * ‖C - U‖ := by
  calc
    ‖D ^ r - U ^ r‖ ≤ (r : ℝ) * ‖D - U‖ := contraction_pow_sub_pow_norm_le D U r hD hU
    _ ≤ (r : ℝ) * (6 * ‖C - U‖) := mul_le_mul_of_nonneg_left hamp (Nat.cast_nonneg r)
    _ = 6 * (r : ℝ) * ‖C - U‖ := by ring

/-- Theorem 3.1: weighted outer LCU error bound for fresh-signal amplified MPF blocks.
With `α_Q = ∑ ‖v_i‖` and weighted commutator profile `Λ = ∑ ‖v_i‖ Φ_i`,
`‖∑ v_i D_i^r - ∑ v_i U_i^r‖ ≤ 6 C_m T^{p+1} Λ / r^p + 6 r α_Q R_m`. -/
theorem amplified_mpf_weighted_outer_error
    {J : Type} [Fintype J]
    (v : J → ℂ) (C D U : J → Matrix I I ℂ) (Φ : J → ℝ)
    (T Cm Rm : ℝ) (r p : ℕ) (hr : 0 < r)
    (hD_contr : ∀ i, ‖D i‖ ≤ 1)
    (hU_contr : ∀ i, ‖U i‖ ≤ 1)
    (hD_amp : ∀ i, ‖D i - U i‖ ≤ 6 * ‖C i - U i‖)
    (hC_raw : ∀ i, ‖C i - U i‖ ≤ Cm * (T / (r : ℝ)) ^ (p + 1) * Φ i + Rm) :
    let αQ := ∑ i, ‖v i‖
    let Λ := ∑ i, ‖v i‖ * Φ i
    ‖∑ i, v i • (D i) ^ r - ∑ i, v i • (U i) ^ r‖ ≤
      6 * Cm * T ^ (p + 1) * Λ / (r : ℝ) ^ p + 6 * (r : ℝ) * αQ * Rm := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  have hr_pow : (r : ℝ) * (T / (r : ℝ)) ^ (p + 1) = T ^ (p + 1) / (r : ℝ) ^ p := by
    rw [div_pow, pow_succ]
    field_simp [hr_ne]
    ring
  dsimp only
  rw [← Finset.sum_sub_distrib]
  have hsmul : (∑ i : J, (v i • (D i) ^ r - v i • (U i) ^ r)) =
      ∑ i : J, v i • ((D i) ^ r - (U i) ^ r) := by
    apply Finset.sum_congr rfl
    intro i _
    exact (smul_sub (v i) ((D i) ^ r) ((U i) ^ r)).symm
  rw [hsmul]
  calc
    ‖∑ i : J, v i • ((D i) ^ r - (U i) ^ r)‖
        ≤ ∑ i : J, ‖v i • ((D i) ^ r - (U i) ^ r)‖ := norm_sum_le _ _
    _ = ∑ i : J, ‖v i‖ * ‖(D i) ^ r - (U i) ^ r‖ := by
        apply Finset.sum_congr rfl
        intro i _
        exact norm_smul (v i) ((D i) ^ r - (U i) ^ r)
    _ ≤ ∑ i : J, ‖v i‖ *
        (6 * (r : ℝ) * (Cm * (T / (r : ℝ)) ^ (p + 1) * Φ i + Rm)) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg (v i))
        calc
          ‖(D i) ^ r - (U i) ^ r‖ ≤ 6 * (r : ℝ) * ‖C i - U i‖ :=
            amplified_mpf_single_branch_error (C i) (D i) (U i) r
              (hD_contr i) (hU_contr i) (hD_amp i)
          _ ≤ 6 * (r : ℝ) * (Cm * (T / (r : ℝ)) ^ (p + 1) * Φ i + Rm) :=
            mul_le_mul_of_nonneg_left (hC_raw i) (by positivity)
    _ = ∑ i : J, (6 * Cm * (T ^ (p + 1) / (r : ℝ) ^ p) * (‖v i‖ * Φ i) +
          6 * (r : ℝ) * Rm * ‖v i‖) := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          ‖v i‖ * (6 * (r : ℝ) * (Cm * (T / (r : ℝ)) ^ (p + 1) * Φ i + Rm))
              = 6 * Cm * ((r : ℝ) * (T / (r : ℝ)) ^ (p + 1)) * (‖v i‖ * Φ i) +
                  6 * (r : ℝ) * Rm * ‖v i‖ := by ring
          _ = 6 * Cm * (T ^ (p + 1) / (r : ℝ) ^ p) * (‖v i‖ * Φ i) +
                6 * (r : ℝ) * Rm * ‖v i‖ := by rw [hr_pow]
    _ = 6 * Cm * T ^ (p + 1) * (∑ i : J, ‖v i‖ * Φ i) / (r : ℝ) ^ p +
          6 * (r : ℝ) * (∑ i : J, ‖v i‖) * Rm := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring

/-- Output-state normalization stability: if `‖ψ‖ ≤ 1`, `τ ≤ ‖K ψ‖`, and `‖W - K‖ ≤ e`,
then `τ - e ≤ ‖W ψ‖` (`mpf-route.tex` Section 3). -/
theorem amplified_mpf_output_norm_lower
    (W K : Matrix I I ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState I) (τ e : ℝ)
    (hψ : ‖toEuclidean_fromVec ψ‖ ≤ 1)
    (hτ : τ ≤ ‖toEuclidean_fromVec (K *ᵥ ψ)‖)
    (herr : ‖W - K‖ ≤ e) :
    τ - e ≤ ‖toEuclidean_fromVec (W *ᵥ ψ)‖ := by
  have hdiff_vec : K *ᵥ ψ = W *ᵥ ψ + (K - W) *ᵥ ψ := by
    rw [← Matrix.add_mulVec, add_sub_cancel]
  have hwrap : toEuclidean_fromVec (W *ᵥ ψ + (K - W) *ᵥ ψ) =
      toEuclidean_fromVec (W *ᵥ ψ) + toEuclidean_fromVec ((K - W) *ᵥ ψ) := rfl
  have htri : ‖toEuclidean_fromVec (K *ᵥ ψ)‖ ≤
      ‖toEuclidean_fromVec (W *ᵥ ψ)‖ + ‖toEuclidean_fromVec ((K - W) *ᵥ ψ)‖ := by
    rw [hdiff_vec, hwrap]
    exact norm_add_le _ _
  have hKW : ‖K - W‖ ≤ e := by
    rwa [norm_sub_rev]
  have hact : ‖toEuclidean_fromVec ((K - W) *ᵥ ψ)‖ ≤ e := by
    have hv := l2_norm_mulVec_fromVec_le (K - W) ψ
    have he_nonneg : 0 ≤ e := (norm_nonneg (W - K)).trans herr
    calc
      ‖toEuclidean_fromVec ((K - W) *ᵥ ψ)‖ ≤ ‖K - W‖ * ‖toEuclidean_fromVec ψ‖ := hv
      _ ≤ e * 1 := mul_le_mul hKW hψ (norm_nonneg _) he_nonneg
      _ = e := mul_one e
  linarith

/-- End-to-end four-channel LCHS + amplified-MPF operator-norm error decomposition and
output-state normalization certificate (`mpf-route.tex` Section 3, Theorem 3.1;
`continuous_optimal_kernels.tex` Theorem 16.6):
combines (1) continuous kernel truncation error `ε_trunc`, (2) finite quadrature discretization
error `ε_quad`, (3) fresh-signal OAA-amplified MPF leading commutator error
`6 C_m T^{p+1} Λ / r^p`, and (4) high-order MPF tail error `6 r α_Q R_m`, together with
the resulting output-state norm floor `τ - ε_total ≤ ‖W_impl ψ‖`. -/
theorem four_channel_lchs_mpf_error_and_norm_certificate
    {J : Type} [Fintype J]
    (v : J → ℂ) (C D U : J → Matrix I I ℂ) (Φ : J → ℝ)
    (K_trunc K_ideal : Matrix I I ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState I)
    (T Cm Rm ε_trunc ε_quad τ : ℝ) (r p : ℕ) (hr : 0 < r)
    (hD_contr : ∀ i, ‖D i‖ ≤ 1)
    (hU_contr : ∀ i, ‖U i‖ ≤ 1)
    (hD_amp : ∀ i, ‖D i - U i‖ ≤ 6 * ‖C i - U i‖)
    (hC_raw : ∀ i, ‖C i - U i‖ ≤ Cm * (T / (r : ℝ)) ^ (p + 1) * Φ i + Rm)
    (htrunc : ‖K_trunc - K_ideal‖ ≤ ε_trunc)
    (hquad : ‖(∑ i, v i • (U i) ^ r) - K_trunc‖ ≤ ε_quad)
    (hψ : ‖toEuclidean_fromVec ψ‖ ≤ 1)
    (hτ : τ ≤ ‖toEuclidean_fromVec (K_ideal *ᵥ ψ)‖) :
    let αQ := ∑ i, ‖v i‖
    let Λ := ∑ i, ‖v i‖ * Φ i
    let W_impl := ∑ i, v i • (D i) ^ r
    let ε_total := ε_trunc + ε_quad +
      6 * Cm * T ^ (p + 1) * Λ / (r : ℝ) ^ p + 6 * (r : ℝ) * αQ * Rm
    ‖W_impl - K_ideal‖ ≤ ε_total ∧
    τ - ε_total ≤ ‖toEuclidean_fromVec (W_impl *ᵥ ψ)‖ := by
  have hinner := amplified_mpf_weighted_outer_error v C D U Φ T Cm Rm r p hr
    hD_contr hU_contr hD_amp hC_raw
  dsimp only at hinner ⊢
  have hsplit : (∑ i, v i • (D i) ^ r) - K_ideal =
      ((∑ i, v i • (D i) ^ r) - (∑ i, v i • (U i) ^ r)) +
      ((∑ i, v i • (U i) ^ r) - K_trunc) + (K_trunc - K_ideal) := by
    rw [sub_add_sub_cancel, sub_add_sub_cancel]
  have herr : ‖(∑ i, v i • (D i) ^ r) - K_ideal‖ ≤
      ε_trunc + ε_quad +
        6 * Cm * T ^ (p + 1) * (∑ i, ‖v i‖ * Φ i) / (r : ℝ) ^ p +
        6 * (r : ℝ) * (∑ i, ‖v i‖) * Rm := by
    rw [hsplit]
    have htri1 := norm_add_le
      (((∑ i, v i • (D i) ^ r) - (∑ i, v i • (U i) ^ r)) +
        ((∑ i, v i • (U i) ^ r) - K_trunc))
      (K_trunc - K_ideal)
    have htri2 := norm_add_le
      ((∑ i, v i • (D i) ^ r) - (∑ i, v i • (U i) ^ r))
      ((∑ i, v i • (U i) ^ r) - K_trunc)
    linarith
  exact ⟨herr, amplified_mpf_output_norm_lower (∑ i, v i • (D i) ^ r) K_ideal ψ τ _ hψ hτ herr⟩

/-- Sharp normalized output-state perturbation bound (`mpf-route.tex` Section 3 &
`continuous_optimal_kernels.tex` Section 16.7):
if `‖ψ‖ ≤ 1`, `0 < τ`, `e < τ`, `τ ≤ ‖K ψ‖`, and `‖W - K‖ ≤ e`, then both
`u = W ψ` and `v = K ψ` are strictly nonzero and their normalized states satisfy
`‖u / ‖u‖ - v / ‖v‖‖ ≤ 2 e / τ`. -/
theorem normalized_output_state_error_bound
    (W K : Matrix I I ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState I) (τ e : ℝ)
    (hψ : ‖toEuclidean_fromVec ψ‖ ≤ 1)
    (hτ_pos : 0 < τ)
    (he_lt : e < τ)
    (hτ : τ ≤ ‖toEuclidean_fromVec (K *ᵥ ψ)‖)
    (herr : ‖W - K‖ ≤ e) :
    let u := toEuclidean_fromVec (W *ᵥ ψ)
    let v := toEuclidean_fromVec (K *ᵥ ψ)
    0 < ‖u‖ ∧
    0 < ‖v‖ ∧
    ‖(‖u‖⁻¹ : ℝ) • u - (‖v‖⁻¹ : ℝ) • v‖ ≤ 2 * e / τ := by
  let u := toEuclidean_fromVec (W *ᵥ ψ)
  let v := toEuclidean_fromVec (K *ᵥ ψ)
  have hu_ge : τ - e ≤ ‖u‖ :=
    amplified_mpf_output_norm_lower W K ψ τ e hψ hτ herr
  have hu_pos : 0 < ‖u‖ := by linarith
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le hτ_pos hτ
  have huv_vec : (W - K) *ᵥ ψ + K *ᵥ ψ = W *ᵥ ψ := by
    rw [← Matrix.add_mulVec, sub_add_cancel]
  have hwrap : toEuclidean_fromVec ((W - K) *ᵥ ψ + K *ᵥ ψ) =
      toEuclidean_fromVec ((W - K) *ᵥ ψ) + toEuclidean_fromVec (K *ᵥ ψ) := rfl
  have huv_eq : u - v = toEuclidean_fromVec ((W - K) *ᵥ ψ) := by
    dsimp [u, v]
    rw [← huv_vec, hwrap, add_sub_cancel_right]
  have huv_le : ‖u - v‖ ≤ e := by
    rw [huv_eq]
    have hv_act := l2_norm_mulVec_fromVec_le (W - K) ψ
    have he_nonneg : 0 ≤ e := (norm_nonneg (W - K)).trans herr
    calc
      ‖toEuclidean_fromVec ((W - K) *ᵥ ψ)‖
          ≤ ‖W - K‖ * ‖toEuclidean_fromVec ψ‖ := hv_act
      _ ≤ e * 1 := mul_le_mul herr hψ (norm_nonneg _) he_nonneg
      _ = e := mul_one e
  have hdecomp : (‖u‖⁻¹ : ℝ) • u - (‖v‖⁻¹ : ℝ) • v =
      (‖v‖⁻¹ : ℝ) • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹ : ℝ) • u := by
    rw [smul_sub, sub_smul]
    abel
  have htri : ‖(‖u‖⁻¹ : ℝ) • u - (‖v‖⁻¹ : ℝ) • v‖ ≤
      ‖(‖v‖⁻¹ : ℝ) • (u - v)‖ + ‖(‖u‖⁻¹ - ‖v‖⁻¹ : ℝ) • u‖ := by
    rw [hdecomp]
    exact norm_add_le _ _
  have hterm1 : ‖(‖v‖⁻¹ : ℝ) • (u - v)‖ = ‖v‖⁻¹ * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos)]
  have hterm2 : ‖(‖u‖⁻¹ - ‖v‖⁻¹ : ℝ) • u‖ = ‖v‖⁻¹ * |‖v‖ - ‖u‖| := by
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : |‖u‖⁻¹ - ‖v‖⁻¹| * ‖u‖ = |((‖u‖⁻¹ - ‖v‖⁻¹) * ‖u‖)| := by
      rw [abs_mul, abs_of_pos hu_pos]
    have h2 : (‖u‖⁻¹ - ‖v‖⁻¹) * ‖u‖ = (‖v‖ - ‖u‖) * ‖v‖⁻¹ := by
      field_simp [hu_pos.ne', hv_pos.ne']
    rw [h1, h2, abs_mul, abs_of_pos (inv_pos.mpr hv_pos), mul_comm]
  have habs_le : |‖v‖ - ‖u‖| ≤ ‖u - v‖ := by
    rw [norm_sub_rev u v]
    exact abs_norm_sub_norm_le v u
  have h_bound : ‖(‖u‖⁻¹ : ℝ) • u - (‖v‖⁻¹ : ℝ) • v‖ ≤ ‖v‖⁻¹ * (2 * e) := by
    calc
      ‖(‖u‖⁻¹ : ℝ) • u - (‖v‖⁻¹ : ℝ) • v‖
          ≤ ‖v‖⁻¹ * ‖u - v‖ + ‖v‖⁻¹ * |‖v‖ - ‖u‖| := by
            linarith [htri, hterm1, hterm2]
      _ ≤ ‖v‖⁻¹ * ‖u - v‖ + ‖v‖⁻¹ * ‖u - v‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left habs_le (inv_nonneg.mpr hv_pos.le))
      _ = ‖v‖⁻¹ * (2 * ‖u - v‖) := by ring
      _ ≤ ‖v‖⁻¹ * (2 * e) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hv_pos.le)
  have h_v_mul : ‖v‖ * ‖(‖u‖⁻¹ : ℝ) • u - (‖v‖⁻¹ : ℝ) • v‖ ≤ 2 * e := by
    calc
      ‖v‖ * ‖(‖u‖⁻¹ : ℝ) • u - (‖v‖⁻¹ : ℝ) • v‖
          ≤ ‖v‖ * (‖v‖⁻¹ * (2 * e)) :=
            mul_le_mul_of_nonneg_left h_bound hv_pos.le
      _ = (‖v‖ * ‖v‖⁻¹) * (2 * e) := by ring
      _ = 1 * (2 * e) := by rw [mul_inv_cancel₀ hv_pos.ne']
      _ = 2 * e := one_mul (2 * e)
  refine ⟨hu_pos, hv_pos, ?_⟩
  rw [le_div_iff₀ hτ_pos]
  calc
    ‖(‖u‖⁻¹ : ℝ) • u - (‖v‖⁻¹ : ℝ) • v‖ * τ
        ≤ ‖(‖u‖⁻¹ : ℝ) • u - (‖v‖⁻¹ : ℝ) • v‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_left hτ (norm_nonneg _)
    _ = ‖v‖ * ‖(‖u‖⁻¹ : ℝ) • u - (‖v‖⁻¹ : ℝ) • v‖ := mul_comm _ _
    _ ≤ 2 * e := h_v_mul

/-- Dissipation-envelope normalized output-state error certificate (`mpf-route.tex` Section 3 &
`continuous_optimal_kernels.tex` Section 16.8):
if `‖ψ‖ ≤ 1`, `0 < τ`, `e < τ`, `1 - D_diss ≤ τ^2`, `τ ≤ ‖K ψ‖`, `‖W - K‖ ≤ e`,
and `2 e ≤ ε_norm τ`, then for `u = W ψ` and `v = K ψ`:
1. `0 < ‖u‖` and `0 < ‖v‖`;
2. `1 - D_diss ≤ ‖v‖^2` (dissipation-envelope survival lower bound);
3. `‖u / ‖u‖ - v / ‖v‖‖ ≤ ε_norm` (target normalized-state precision guarantee). -/
theorem dissipation_envelope_normalized_error_certificate
    (W K : Matrix I I ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState I) (τ e D_diss ε_norm : ℝ)
    (hψ : ‖toEuclidean_fromVec ψ‖ ≤ 1)
    (hτ_pos : 0 < τ)
    (he_lt : e < τ)
    (hdiss : 1 - D_diss ≤ τ ^ 2)
    (hτ : τ ≤ ‖toEuclidean_fromVec (K *ᵥ ψ)‖)
    (herr : ‖W - K‖ ≤ e)
    (hε_budget : 2 * e ≤ ε_norm * τ) :
    let u := toEuclidean_fromVec (W *ᵥ ψ)
    let v := toEuclidean_fromVec (K *ᵥ ψ)
    0 < ‖u‖ ∧
    0 < ‖v‖ ∧
    1 - D_diss ≤ ‖v‖ ^ 2 ∧
    ‖(‖u‖⁻¹ : ℝ) • u - (‖v‖⁻¹ : ℝ) • v‖ ≤ ε_norm := by
  have hnorm := normalized_output_state_error_bound W K ψ τ e hψ hτ_pos he_lt hτ herr
  dsimp only at hnorm ⊢
  obtain ⟨hu_pos, hv_pos, hpert⟩ := hnorm
  have hv_sq : 1 - D_diss ≤ ‖toEuclidean_fromVec (K *ᵥ ψ)‖ ^ 2 :=
    hdiss.trans (pow_le_pow_left₀ hτ_pos.le hτ 2)
  have hdiv : 2 * e / τ ≤ ε_norm := (div_le_iff₀ hτ_pos).mpr hε_budget
  exact ⟨hu_pos, hv_pos, hv_sq, hpert.trans hdiv⟩

/-- Convex four-channel budget allocation and normalized output-state certificate
(`mpf-route.tex` Section 3 & `continuous_optimal_kernels.tex` Section 16.9):
given four error channels `(ε_trunc, ε_quad, ε_comm, ε_tail)` bounded by budget shares
`(η_trunc, η_quad, η_comm, η_tail)` of `ε_norm * τ / 2` with `η_trunc + η_quad + η_comm + η_tail ≤ 1`
and `ε_norm < 2`:
1. `ε_trunc + ε_quad + ε_comm + ε_tail ≤ ε_norm * τ / 2`;
2. both `u = W ψ` and `v = K ψ` are strictly nonzero (`0 < ‖u‖` and `0 < ‖v‖`);
3. `‖u / ‖u‖ - v / ‖v‖‖ ≤ ε_norm`. -/
theorem four_channel_convex_budget_normalized_certificate
    (W K : Matrix I I ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState I)
    (τ ε_norm ε_trunc ε_quad ε_comm ε_tail η_trunc η_quad η_comm η_tail : ℝ)
    (hψ : ‖toEuclidean_fromVec ψ‖ ≤ 1)
    (hτ_pos : 0 < τ) (hε_pos : 0 < ε_norm) (hε_lt : ε_norm < 2)
    (hη_sum : η_trunc + η_quad + η_comm + η_tail ≤ 1)
    (htrunc : ε_trunc ≤ η_trunc * (ε_norm * τ / 2))
    (hquad : ε_quad ≤ η_quad * (ε_norm * τ / 2))
    (hcomm : ε_comm ≤ η_comm * (ε_norm * τ / 2))
    (htail : ε_tail ≤ η_tail * (ε_norm * τ / 2))
    (hτ : τ ≤ ‖toEuclidean_fromVec (K *ᵥ ψ)‖)
    (herr : ‖W - K‖ ≤ ε_trunc + ε_quad + ε_comm + ε_tail) :
    let u := toEuclidean_fromVec (W *ᵥ ψ)
    let v := toEuclidean_fromVec (K *ᵥ ψ)
    let e_sum := ε_trunc + ε_quad + ε_comm + ε_tail
    e_sum ≤ ε_norm * τ / 2 ∧
    0 < ‖u‖ ∧
    0 < ‖v‖ ∧
    ‖(‖u‖⁻¹ : ℝ) • u - (‖v‖⁻¹ : ℝ) • v‖ ≤ ε_norm := by
  let e_sum := ε_trunc + ε_quad + ε_comm + ε_tail
  have he_sum : e_sum ≤ ε_norm * τ / 2 := by
    calc
      e_sum ≤ η_trunc * (ε_norm * τ / 2) + η_quad * (ε_norm * τ / 2) +
          η_comm * (ε_norm * τ / 2) + η_tail * (ε_norm * τ / 2) := by
            dsimp [e_sum]
            linarith
      _ = (η_trunc + η_quad + η_comm + η_tail) * (ε_norm * τ / 2) := by ring
      _ ≤ 1 * (ε_norm * τ / 2) :=
          mul_le_mul_of_nonneg_right hη_sum (by positivity)
      _ = ε_norm * τ / 2 := one_mul _
  have he_lt_τ : e_sum < τ := by
    have h1 : ε_norm * τ < 2 * τ := mul_lt_mul_of_pos_right hε_lt hτ_pos
    linarith
  have hnorm := normalized_output_state_error_bound W K ψ τ e_sum
    hψ hτ_pos he_lt_τ hτ herr
  dsimp only at hnorm ⊢
  obtain ⟨hu_pos, hv_pos, hpert⟩ := hnorm
  have hdiv : 2 * e_sum / τ ≤ ε_norm := by
    rw [div_le_iff₀ hτ_pos]
    linarith
  exact ⟨he_sum, hu_pos, hv_pos, hpert.trans hdiv⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling
