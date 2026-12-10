module

public import QuantumAlgorithmResearch.Concepts.DissipativeDynamics.DarkObservationRank
public import QuantumAlgorithmResearch.Concepts.DissipativeDynamics.DarkLyapunovMetric
public import QuantumAlgorithmResearch.Concepts.DissipativeDynamics.DarkSpace
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Strict consumers of the finite dark kernel and Euclidean decay equivalence -/

public section

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.LCHSNormalizedPrepDarkKernel

open Matrix QuantumAlgorithmResearch.LCHSNormalizedPreparation
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- The literal finite test is equivalent to decay of the actual matrix
exponential on the Euclidean space, with a free uniform prefactor. -/
theorem finiteKernel_iff_expDecay {n : Type*} [Fintype n] [DecidableEq n]
    (H L : Matrix n n ℂ) (hH : H.IsHermitian) (hL : L.PosSemidef) :
    (∀ v : n → ℂ,
      (∀ k < Fintype.card n, L *ᵥ (H ^ k *ᵥ v) = 0) → v = 0) ↔
    (∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
      ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
        (NormedSpace.exp (t • (Complex.I • H - L)))‖ ≤
        C * Real.exp (-c * t)) := by
  change _ ↔ DissipativeExponentialDecay H L
  rw [exponentiallyStable_iff_darkSpace_eq_bot H L hH hL, (darkSpace H L).eq_bot_iff]
  simp only [mem_darkSpace_iff]

/-- The actual Euclidean evolution can be tested with the shorter
observation horizon given by the dimension of the loss kernel. -/
theorem lossKernelRank_iff_expDecay {n : Type*} [Fintype n] [DecidableEq n]
    (H L : Matrix n n ℂ) (hH : H.IsHermitian) (hL : L.PosSemidef) :
    DissipativeExponentialDecay H L ↔ (∀ v : n → ℂ,
      (∀ k < 1 + Module.finrank ℂ (LinearMap.ker L.mulVecLin),
        L *ᵥ (H ^ k *ᵥ v) = 0) → v = 0) := by
  rw [exponentiallyStable_iff_loss_kernel_rank H L hH hL,
    (truncatedDarkSpace H L _).eq_bot_iff]
  simp only [mem_truncatedDarkSpace]

/-- The critical Hamiltonian exchanges the two coordinates. -/
@[expose] def criticalH : Matrix (Fin 2) (Fin 2) ℂ := fun i j => if i = j then 0 else 1

/-- The critical loss leaves one coordinate instantaneously undamped. -/
@[expose] def criticalL : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 2]

private theorem criticalH_hermitian : criticalH.IsHermitian := by
  change criticalH.conjTranspose = criticalH
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [criticalH, Matrix.conjTranspose_apply]

private theorem criticalL_psd : criticalL.PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> norm_num

private theorem critical_kernel (v : Fin 2 → ℂ)
    (h : ∀ k < Fintype.card (Fin 2), criticalL *ᵥ (criticalH ^ k *ᵥ v) = 0) : v = 0 := by
  have hz := h 0 (by decide : 0 < Fintype.card (Fin 2))
  have ho := h 1 (by decide : 1 < Fintype.card (Fin 2))
  have hv1 : (2 : ℂ) * v 1 = 0 := by
    simpa [pow_zero, criticalL, Matrix.mulVec_diagonal] using congrFun hz (1 : Fin 2)
  have hv0 : (2 : ℂ) * v 0 = 0 := by
    simpa [pow_one, criticalH, criticalL, Matrix.mulVec_diagonal, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ] using congrFun ho (1 : Fin 2)
  funext i
  fin_cases i
  · exact (mul_eq_zero.mp hv0).resolve_left (by norm_num)
  · exact (mul_eq_zero.mp hv1).resolve_left (by norm_num)

/-- The coupled critical system with singular loss has full-space exponential decay. -/
theorem critical_expDecay : DissipativeExponentialDecay criticalH criticalL :=
  (finiteKernel_iff_expDecay criticalH criticalL criticalH_hermitian criticalL_psd).mp critical_kernel

/-- Turning off the coupling at the same loss leaves a persistent mode and
prevents full-space exponential decay. -/
theorem uncoupled_no_expDecay :
    ¬ DissipativeExponentialDecay (0 : Matrix (Fin 2) (Fin 2) ℂ) criticalL := by
  intro hd
  have hk := (finiteKernel_iff_expDecay (0 : Matrix (Fin 2) (Fin 2) ℂ)
    criticalL Matrix.isHermitian_zero criticalL_psd).mpr hd
  have hv := hk ![(1 : ℂ), 0] (by
    intro k _
    cases k with
    | zero =>
      rw [pow_zero, Matrix.one_mulVec]
      ext i
      fin_cases i <;> norm_num [criticalL, Matrix.mulVec_diagonal]
    | succ k => simp [zero_pow (Nat.succ_ne_zero k)])
  have h := congrFun hv (0 : Fin 2)
  norm_num at h

private theorem critical_skew_adjoint :
    (Complex.I • criticalH)ᴴ = -(Complex.I • criticalH) := by
  rw [Matrix.conjTranspose_smul, criticalH_hermitian.eq]
  simp only [Complex.star_def, Complex.conj_I, neg_smul]

/-- Both critical directions have exponential decay, yet a shared quadratic
metric cannot certify a positive average of their two rates. The nonzero
vector used to obstruct the certificate is in the actual loss kernel. -/
theorem opposite_critical_directions :
    DissipativeExponentialDecay criticalH criticalL ∧
    DissipativeExponentialDecay (-criticalH) criticalL ∧
    ∀ (P : Matrix (Fin 2) (Fin 2) ℂ) (c₁ c₂ : ℝ), P.PosDef →
      let A₁ := Complex.I • criticalH - criticalL
      let A₂ := Complex.I • (-criticalH) - criticalL
      (-(A₁ᴴ * P + P * A₁) - ((2 * c₁ : ℝ) : ℂ) • P).PosSemidef →
      (-(A₂ᴴ * P + P * A₂) - ((2 * c₂ : ℝ) : ℂ) • P).PosSemidef →
      c₁ + c₂ ≤ 0 := by
  have hstatic := (exponentiallyStable_iff_darkSpace_eq_bot criticalH criticalL
    criticalH_hermitian criticalL_psd).mp critical_expDecay
  refine ⟨critical_expDecay, ?_, ?_⟩
  · apply (exponentiallyStable_iff_darkSpace_eq_bot (-criticalH) criticalL
      criticalH_hermitian.neg criticalL_psd).mpr
    rwa [darkSpace_neg_hamiltonian]
  · intro P c₁ c₂ hp
    dsimp only
    intro hg₁ hg₂
    let v : Fin 2 → ℂ := ![1, 0]
    have hv : v ≠ 0 := by
      intro h
      have h₀ := congrFun h (0 : Fin 2)
      norm_num [v] at h₀
    have hLv : criticalL *ᵥ v = 0 := by
      ext i
      fin_cases i <;> norm_num [criticalL, v, Matrix.mulVec_diagonal]
    exact common_metric_rate_sum_nonpos (Complex.I • criticalH) criticalL P
      critical_skew_adjoint criticalL_psd.isHermitian.eq hp v hv hLv c₁ c₂ hg₁
      (by simpa only [smul_neg] using hg₂)

end QuantumAlgorithmResearchTests.LCHSNormalizedPrepDarkKernel
