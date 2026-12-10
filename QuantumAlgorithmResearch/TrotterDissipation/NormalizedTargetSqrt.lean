module

public import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetReadout
public import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.OrderedSpectralPerturbation
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
import Qatlib.Concepts.MixedFidelity.FidelityMetric.MixedFidelity
import Qatlib.Concepts.SketchSpectral.EvenSvtCore.EvenSVTFrobeniusCoreSamp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Square-root accuracy of successful readout

A successful output is the row Gram matrix of a postselected amplitude
matrix. The amplitude norm supplies the square-root mass scale.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.MixedFidelity.FidelityMetric
open Qatlib.Concepts.ReferenceError.DensityToRaw
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SketchSpectral.EvenSvtCore
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator MatrixOrder

/-- The norm of the amplitude matrix is the square root of its row-Gram mass. -/
private theorem frobenius_eq_sqrt_gram_trace {O I : Type} [Fintype O] [Fintype I]
    [DecidableEq I] (F : Matrix O I ℂ) :
    spectralFrobenius F = Real.sqrt (Matrix.trace (F * Fᴴ)).re := by
  have h := spectralFrobenius_sq_trace F
  rw [Matrix.trace_mul_comm Fᴴ F] at h
  rw [← h, Real.sqrt_sq (spectralFrobenius_nonneg F)]

/-- A real rescaling of the amplitude matrix squares in its row Gram matrix. -/
private theorem gram_real_scale {O I : Type} [Fintype I]
    (F : Matrix O I ℂ) (c : ℝ) :
    ((c : ℂ) • F) * ((c : ℂ) • F)ᴴ = ((c ^ 2 : ℝ) : ℂ) • (F * Fᴴ) := by
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, pow_two]

/-- Vectorized matrix amplitudes have their row Gram matrix as the reduced output. -/
private theorem gram_from_amplitudes {O I : Type} [Fintype I]
    (F : Matrix O I ℂ) :
    Matrix.traceRight (outerProduct (fun z : O × I => F z.1 z.2)) = F * Fᴴ := by
  ext i j
  simp [Matrix.traceRight, outerProduct_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- The Euclidean inner product of two amplitude arrays is their trace overlap. -/
private theorem amplitude_inner {O I : Type} [Fintype O] [Fintype I] (F G : Matrix O I ℂ) :
    Qatlib.Foundations.PureStateMath.Inner (fun z : O × I => F z.1 z.2)
        (fun z : O × I => G z.1 z.2) = Matrix.trace (Fᴴ * G) := by
  simp only [Qatlib.Foundations.PureStateMath.Inner, dotProduct, Pi.star_apply,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- An amplitude matrix with row-Gram trace one gives a normalized purification. -/
private theorem amplitude_normalized {O I : Type} [Fintype O] [Fintype I] [DecidableEq I]
    (F : Matrix O I ℂ) (hF : (Matrix.trace (F * Fᴴ)).re = 1) :
    Normalized (fun z : O × I => F z.1 z.2) := by
  change (∑ z : O × I, ‖F z.1 z.2‖ ^ 2) = 1
  rw [Fintype.sum_prod_type]
  have h := spectralFrobenius_sq_trace F
  rw [Matrix.trace_mul_comm Fᴴ F, hF, spectralFrobenius_sq] at h
  simpa only [Complex.normSq_eq_norm_sq] using h

/-- The normalized row Gram matrices of two amplitude matrices differ in half
trace norm by at most their Frobenius distance divided by the square root of
the second Gram mass. Both masses must be positive. -/
public theorem normalized_gram_distance_of_frobenius {O I : Type}
    [Fintype O] [Fintype I] [DecidableEq O] [DecidableEq I] (F G : Matrix O I ℂ)
    (hp : 0 < (Matrix.trace (F * Fᴴ)).re) (hq : 0 < (Matrix.trace (G * Gᴴ)).re) :
    Matrix.traceNorm (normalizedPositiveBranch (F * Fᴴ) -
      normalizedPositiveBranch (G * Gᴴ)) / 2 ≤
      spectralFrobenius (F - G) / Real.sqrt (Matrix.trace (G * Gᴴ)).re := by
  let p := (Matrix.trace (F * Fᴴ)).re
  let q := (Matrix.trace (G * Gᴴ)).re
  let s := Real.sqrt p
  let t := Real.sqrt q
  let w := (Matrix.trace (Fᴴ * G)).re
  let d := spectralFrobenius (F - G)
  let F1 := ((s⁻¹ : ℝ) : ℂ) • F
  let G1 := ((t⁻¹ : ℝ) : ℂ) • G
  let u : QState (O × I) := fun z => F1 z.1 z.2
  let v : QState (O × I) := fun z => G1 z.1 z.2
  have hs : 0 < s := Real.sqrt_pos.mpr hp
  have ht : 0 < t := Real.sqrt_pos.mpr hq
  have hs2 : s ^ 2 = p := Real.sq_sqrt hp.le
  have ht2 : t ^ 2 = q := Real.sq_sqrt hq.le
  have hF1 : F1 * F1ᴴ = ((p⁻¹ : ℝ) : ℂ) • (F * Fᴴ) := by
    change (((s⁻¹ : ℝ) : ℂ) • F) * (((s⁻¹ : ℝ) : ℂ) • F)ᴴ = ((p⁻¹ : ℝ) : ℂ) • (F * Fᴴ)
    rw [gram_real_scale, inv_pow, hs2]
  have hG1 : G1 * G1ᴴ = ((q⁻¹ : ℝ) : ℂ) • (G * Gᴴ) := by
    change (((t⁻¹ : ℝ) : ℂ) • G) * (((t⁻¹ : ℝ) : ℂ) • G)ᴴ = ((q⁻¹ : ℝ) : ℂ) • (G * Gᴴ)
    rw [gram_real_scale, inv_pow, ht2]
  have hF1trace : (Matrix.trace (F1 * F1ᴴ)).re = 1 := by
    rw [hF1, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact inv_mul_cancel₀ hp.ne'
  have hG1trace : (Matrix.trace (G1 * G1ᴴ)).re = 1 := by
    rw [hG1, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact inv_mul_cancel₀ hq.ne'
  have hu : Normalized u := amplitude_normalized F1 hF1trace
  have hv : Normalized v := amplitude_normalized G1 hG1trace
  have hreduceU : Matrix.traceRight (outerProduct u) = normalizedPositiveBranch (F * Fᴴ) := by
    change Matrix.traceRight (outerProduct (fun z : O × I => F1 z.1 z.2)) = _
    rw [gram_from_amplitudes, hF1, normalizedPositiveBranch, ite_eq_left hp, Complex.ofReal_inv]
  have hreduceV : Matrix.traceRight (outerProduct v) = normalizedPositiveBranch (G * Gᴴ) := by
    change Matrix.traceRight (outerProduct (fun z : O × I => G1 z.1 z.2)) = _
    rw [gram_from_amplitudes, hG1, normalizedPositiveBranch, ite_eq_left hq, Complex.ofReal_inv]
  have hoverlap : (Qatlib.Foundations.PureStateMath.Inner u v).re = w / (s * t) := by
    change (Qatlib.Foundations.PureStateMath.Inner
      (fun z : O × I => F1 z.1 z.2) (fun z : O × I => G1 z.1 z.2)).re = _
    rw [amplitude_inner]
    dsimp only [F1, G1]
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change (s⁻¹ * t⁻¹) * w = w / (s * t)
    field_simp [hs.ne', ht.ne'] <;> ring
  have hd : d ^ 2 = s ^ 2 + t ^ 2 - 2 * w := by
    change spectralFrobenius (F - G) ^ 2 = _
    rw [spectralFrobenius_sq_sub, frobenius_eq_sqrt_gram_trace F, frobenius_eq_sqrt_gram_trace G] <;> rfl
  have hgeom : 1 - (w / (s * t)) ^ 2 ≤ (d / t) ^ 2 := by
    calc
      _ ≤ 1 - (w / (s * t)) ^ 2 + (s ^ 2 - w) ^ 2 / (s ^ 2 * t ^ 2) :=
        le_add_of_nonneg_right (by positivity)
      _ = _ := by
        rw [div_pow d t 2, hd]
        field_simp [hs.ne', ht.ne']
        <;> ring
  have hroot : Real.sqrt (1 - (w / (s * t)) ^ 2) ≤ d / t :=
    Real.sqrt_le_iff.mpr ⟨div_nonneg (spectralFrobenius_nonneg _) ht.le, hgeom⟩
  have hpure := pure_trace_distance_le_re_inner u v hu hv
  rw [hoverlap] at hpure
  have hHermitian : (outerProduct u - outerProduct v).IsHermitian :=
    (outerProduct_isHermitian u).sub (outerProduct_isHermitian v)
  have hreduce := traceRight_hermitian_trace_contraction (outerProduct u - outerProduct v) hHermitian
  rw [Matrix.traceRight_sub, hreduceU, hreduceV] at hreduce
  exact (div_le_div_of_nonneg_right hreduce (by norm_num)).trans (hpure.trans hroot)

/-- The difference of success amplitudes controls the difference of the square
roots of the two unnormalized masses, including the zero-mass cases. -/
public theorem sqrt_gram_mass_gap {O I : Type} [Fintype O] [Fintype I] [DecidableEq I]
    (F G : Matrix O I ℂ) :
    |Real.sqrt (Matrix.trace (F * Fᴴ)).re - Real.sqrt (Matrix.trace (G * Gᴴ)).re|
      ≤ spectralFrobenius (F - G) := by
  rw [← frobenius_eq_sqrt_gram_trace F, ← frobenius_eq_sqrt_gram_trace G]
  have hF : spectralFrobenius F ≤ spectralFrobenius (F - G) + spectralFrobenius G := by
    conv_lhs => rw [show F = F - G + G by abel]
    exact frobenius_add_bound (F - G) G
  have hG : spectralFrobenius G ≤ spectralFrobenius (F - G) + spectralFrobenius F := by
    have h := frobenius_add_bound (G - F) F
    rw [sub_add_cancel, show G - F = -(F - G) by abel, frobenius_neg_eq] at h
    exact h
  exact abs_le.mpr ⟨by linarith only [hG], by linarith only [hF]⟩

/-- Coordinate compression does not increase the workspace error. -/
private theorem readout_corner_gap {m n : ℕ}
    (U V : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) (a : Fin m) :
    ‖readoutKraus U a a - readoutKraus V a a‖ ≤ ‖U - V‖ := by
  have hCorner (W : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
      readoutKraus W a a = compress (encodingFiber a) W (encodingFiber a) := by
    ext i j
    exact (compress_encodingFiber_eq a W i j).symm
  rw [hCorner U, hCorner V]
  exact compress_sub_norm_le (encodingFiber_isIsometry a) (encodingFiber_isIsometry a) U V

/-- A bound on the actual selected corner alone controls success and
conditioned precision at the square-root mass scale, including the
quadratic leakage bound for a zero ideal mass. -/
public theorem common_readout_sqrt_precision_of_corner_gap {r m n : ℕ}
    (U V : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ) (a : Fin m)
    (X Y : Matrix (Fin r × Fin n) (Fin r × Fin n) ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hX1 : Matrix.trace X = 1) (hY1 : Matrix.trace Y = 1)
    (η ξ : ℝ) (hprep : Matrix.traceNorm (X - Y) ≤ η)
    (hgate : ‖readoutKraus U a a - readoutKraus V a a‖ ≤ ξ) :
    let A := ChannelAmplification ((readoutInstrument U hU a).branch a) r X
    let B := ChannelAmplification ((readoutInstrument V hV a).branch a) r Y
    let p := (Matrix.trace A).re
    let q := (Matrix.trace B).re
    (max 0 (Real.sqrt (max 0 (q - η / 2)) - ξ)) ^ 2 ≤ p ∧
      (q = 0 → B = 0 ∧ normalizedPositiveBranch B = 0 ∧
        p ≤ (Real.sqrt (η / 2) + ξ) ^ 2) ∧
      (ξ < Real.sqrt (q - η / 2) →
        0 < p ∧ Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) / 2 ≤
          ξ / Real.sqrt (q - η / 2) + η / (2 * q)) := by
  intro A B p q
  let S := (readoutInstrument V hV a).branch a
  let B0 := ChannelAmplification S r X
  let q0 := (Matrix.trace B0).re
  let K := TensorGate (1 : Operator r) (readoutKraus U a a)
  let K0 := TensorGate (1 : Operator r) (readoutKraus V a a)
  let C := CFC.sqrt X
  let F := K * C
  let G := K0 * C
  have hCstar : Cᴴ = C := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).1
  have hCgram : C * Cᴴ = X := by
    rw [hCstar]
    exact CFC.sqrt_mul_sqrt_self X hX.nonneg
  have hCnorm : spectralFrobenius C = 1 := by
    rw [frobenius_eq_sqrt_gram_trace, hCgram, hX1, Complex.one_re, Real.sqrt_one]
  have hGram (M : Matrix (Fin r × Fin n) (Fin r × Fin n) ℂ) :
      M * X * Mᴴ = (M * C) * (M * C)ᴴ := by
    rw [Matrix.conjTranspose_mul, ← hCgram]
    simp only [Matrix.mul_assoc]
  have hAgram : A = F * Fᴴ := by
    change ChannelAmplification (conjBranch (readoutKraus U a a)) r X = _
    rw [channelAmplification_conjBranch]
    exact hGram K
  have hB0gram : B0 = G * Gᴴ := by
    change ChannelAmplification (conjBranch (readoutKraus V a a)) r X = _
    rw [channelAmplification_conjBranch]
    exact hGram K0
  have hGapK : ‖K - K0‖ ≤ ξ := by
    change ‖TensorGate (1 : Operator r) (readoutKraus U a a) -
      TensorGate (1 : Operator r) (readoutKraus V a a)‖ ≤ ξ
    rw [tensorGate_sub_right, l2_norm_tensorGate]
    exact (mul_le_mul_of_nonneg_right l2_norm_one_le (norm_nonneg _)).trans
      (by rw [one_mul]; exact hgate)
  have hFrob : spectralFrobenius (F - G) ≤ ξ := by
    change spectralFrobenius (K * C - K0 * C) ≤ ξ
    rw [← sub_mul]
    have h := (frobenius_operator_product_bounds (K - K0) C).1
    rw [hCnorm, mul_one] at h
    exact h.trans hGapK
  have hS : CompletelyPositive S := (readoutInstrument V hV a).cp a
  have hSni : TraceNonIncreasing S := (readoutInstrument V hV a).tni a
  have htr : (Matrix.trace X).re = (Matrix.trace Y).re := by rw [hX1, hY1]
  have hprepJoint : Matrix.traceNorm (B0 - B) + |q0 - q| ≤ η :=
    (amplification_preparation_budget S hS hSni X Y hX hY htr).trans hprep
  have htraceLe : |q0 - q| ≤ Matrix.traceNorm (B0 - B) := by
    change |(Matrix.trace B0).re - (Matrix.trace B).re| ≤ _
    rw [← Complex.sub_re, ← Matrix.trace_sub]
    exact (Complex.abs_re_le_norm _).trans (Matrix.abs_trace_le_traceNorm _)
  have hmassPrep : |q0 - q| ≤ η / 2 := by linarith only [hprepJoint, htraceLe]
  have hB0 : B0.PosSemidef := hS r X hX
  have hB : B.PosSemidef := hS r Y hY
  have hA : A.PosSemidef := (readoutInstrument U hU a).cp a r X hX
  have hp0 : 0 ≤ p := (RCLike.nonneg_iff.mp hA.trace_nonneg).1
  have hq0 : 0 ≤ q0 := (RCLike.nonneg_iff.mp hB0.trace_nonneg).1
  have hqBound : q - η / 2 ≤ q0 := by linarith only [(abs_le.mp hmassPrep).1]
  have hRootBound : Real.sqrt (max 0 (q - η / 2)) ≤ Real.sqrt q0 :=
    Real.sqrt_le_sqrt (max_le hq0 hqBound)
  have hAmpGap : |Real.sqrt p - Real.sqrt q0| ≤ ξ := by
    have h := (sqrt_gram_mass_gap F G).trans hFrob
    rw [← hAgram, ← hB0gram] at h
    exact h
  have hRad : Real.sqrt q0 - ξ ≤ Real.sqrt p := by linarith only [(abs_le.mp hAmpGap).1]
  have hFloor : max 0 (Real.sqrt (max 0 (q - η / 2)) - ξ) ≤ Real.sqrt p :=
    max_le (Real.sqrt_nonneg _) ((sub_le_sub_right hRootBound _).trans hRad)
  have hSquare := pow_le_pow_left₀ (le_max_left 0 _) hFloor 2
  rw [Real.sq_sqrt hp0] at hSquare
  refine ⟨hSquare, ?_, ?_⟩
  · intro hz
    have him : (Matrix.trace B).im = 0 := (RCLike.nonneg_iff.mp hB.trace_nonneg).2
    have hBzero : B = 0 := hB.trace_eq_zero_iff.mp (Complex.ext hz him)
    have hq0Upper : q0 ≤ η / 2 := by linarith only [(abs_le.mp hmassPrep).2, hz]
    have hpRoot : Real.sqrt p ≤ Real.sqrt q0 + ξ := by
      linarith only [(abs_le.mp hAmpGap).2]
    have hRootUpper : Real.sqrt p ≤ Real.sqrt (η / 2) + ξ :=
      hpRoot.trans (by simpa only [add_comm ξ] using add_le_add_right (Real.sqrt_le_sqrt hq0Upper) ξ)
    have hUpper := pow_le_pow_left₀ (Real.sqrt_nonneg p) hRootUpper 2
    rw [Real.sq_sqrt hp0] at hUpper
    exact ⟨hBzero, by simp [normalizedPositiveBranch, hBzero], hUpper⟩
  · intro hgap
    have hξ : 0 ≤ ξ := (norm_nonneg (readoutKraus U a a - readoutKraus V a a)).trans hgate
    have hη : 0 ≤ η := (Matrix.traceNorm_nonneg _).trans hprep
    have hGapPos : 0 < Real.sqrt (q - η / 2) := hξ.trans_lt hgap
    have hq : 0 < q := by linarith only [Real.sqrt_pos.mp hGapPos, hη]
    have hsqrt_q0 : Real.sqrt (q - η / 2) ≤ Real.sqrt q0 := Real.sqrt_le_sqrt hqBound
    have hq0' : 0 < q0 := Real.sqrt_pos.mp (hGapPos.trans_le hsqrt_q0)
    have hp : 0 < p := Real.sqrt_pos.mp
      ((sub_pos.mpr (hgap.trans_le hsqrt_q0)).trans_le hRad)
    have hf : 0 < (Matrix.trace (F * Fᴴ)).re := by rw [← hAgram]; exact hp
    have hg : 0 < (Matrix.trace (G * Gᴴ)).re := by rw [← hB0gram]; exact hq0'
    have hImplementation := normalized_gram_distance_of_frobenius F G hf hg
    rw [← hAgram, ← hB0gram] at hImplementation
    have hFirst : Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B0) / 2 ≤
        ξ / Real.sqrt (q - η / 2) :=
      hImplementation.trans ((div_le_div_of_nonneg_right hFrob (Real.sqrt_nonneg _)).trans
        (div_le_div_of_nonneg_left hξ hGapPos hsqrt_q0))
    have hPreNorm := normalized_positive_branch_distance (Fin r × Fin n) B0 B hB0 hB hq0' hq
    change Matrix.traceNorm (normalizedPositiveBranch B0 - normalizedPositiveBranch B) ≤
      (Matrix.traceNorm (B0 - B) + |q0 - q|) / max q0 q at hPreNorm
    have hPreSmall := hPreNorm.trans (div_le_div_of_nonneg_right hprepJoint
      ((le_of_lt hq).trans (le_max_right q0 q)))
    have hSecond : Matrix.traceNorm (normalizedPositiveBranch B0 - normalizedPositiveBranch B) / 2 ≤
        η / (2 * q) := by
      calc
        _ ≤ (η / max q0 q) / 2 := by linarith only [hPreSmall]
        _ ≤ (η / q) / 2 := by
          have h := div_le_div_of_nonneg_left hη hq (le_max_right q0 q)
          linarith only [h]
        _ = _ := by ring
    refine ⟨hp, ?_⟩
    let D0 := normalizedPositiveBranch A - normalizedPositiveBranch B0
    let D1 := normalizedPositiveBranch B0 - normalizedPositiveBranch B
    have hsplit : normalizedPositiveBranch A - normalizedPositiveBranch B = D0 + D1 := by
      dsimp only [D0, D1]
      abel
    rw [hsplit]
    have htri := Matrix.traceNorm_add_le D0 D1
    change Matrix.traceNorm D0 / 2 ≤ _ at hFirst
    change Matrix.traceNorm D1 / 2 ≤ _ at hSecond
    linarith only [htri, hFirst, hSecond]

/-- The workspace-error version also supplies the linear raw leakage
bound for a zero ideal mass. -/
public theorem common_readout_sqrt_precision {r m n : ℕ}
    (U V : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ) (a : Fin m)
    (X Y : Matrix (Fin r × Fin n) (Fin r × Fin n) ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (hX1 : Matrix.trace X = 1) (hY1 : Matrix.trace Y = 1)
    (η ξ : ℝ) (hprep : Matrix.traceNorm (X - Y) ≤ η) (hgate : ‖U - V‖ ≤ ξ) :
    let A := ChannelAmplification ((readoutInstrument U hU a).branch a) r X
    let B := ChannelAmplification ((readoutInstrument V hV a).branch a) r Y
    let p := (Matrix.trace A).re
    let q := (Matrix.trace B).re
    (max 0 (Real.sqrt (max 0 (q - η / 2)) - ξ)) ^ 2 ≤ p ∧
      (q = 0 → B = 0 ∧ normalizedPositiveBranch B = 0 ∧
        p ≤ η / 2 + ξ ∧ p ≤ (Real.sqrt (η / 2) + ξ) ^ 2) ∧
      (ξ < Real.sqrt (q - η / 2) →
        0 < p ∧ Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) / 2 ≤
          ξ / Real.sqrt (q - η / 2) + η / (2 * q)) := by
  intro A B p q
  have h := common_readout_sqrt_precision_of_corner_gap U V hU hV a X Y
    hX hY hX1 hY1 η ξ hprep ((readout_corner_gap U V a).trans hgate)
  have hLinear := (common_readout_target_precision U V hU hV a a X Y
    hX hY hX1 hY1 η ξ hprep hgate).2.2.2.1
  refine ⟨h.1, ?_, h.2.2⟩
  intro hz
  obtain ⟨hB0, hSentinel, hLeak⟩ := h.2.1 hz
  exact ⟨hB0, hSentinel, (hLinear hz).2.2, hLeak⟩

end QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
