module

public import QuantumAlgorithmResearch.LCHSCommutatorScaling.ExactGramModel
public import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGram
public import Mathlib.Analysis.Matrix.Spectrum
public import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Algebra
public import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
public import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGramDefs
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ReferenceError.RefTraceError

/-!
# Exact norms of the anticommuting propagator

A Hermitian eigenvector of the Gram component and its image under the original
involution supply both signs of the component's scalar-square radius. One of
these vectors attains the upper Gram bound. The inverse is the actual matrix
inverse, identified using the existing two-sided polynomial inverse.
-/

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open Matrix WithLp
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem flip_gram_eigenvector (T P : Matrix I I ℂ) (v : Qatlib.Foundations.PureStateMath.QState I) (z : ℂ)
    (hTP : T * P = -(P * T)) (hv : T *ᵥ v = z • v) :
    T *ᵥ (P *ᵥ v) = (-z) • (P *ᵥ v) := by
  calc
    T *ᵥ (P *ᵥ v) = (T * P) *ᵥ v := Matrix.mulVec_mulVec v T P
    _ = (-(P * T)) *ᵥ v := by rw [hTP]
    _ = -(P *ᵥ (T *ᵥ v)) := by
      rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec]
    _ = -(z • (P *ᵥ v)) := by rw [hv, Matrix.mulVec_smul]
    _ = (-z) • (P *ᵥ v) := (neg_smul z (P *ᵥ v)).symm

private theorem involution_mulVec_ne_zero (P : Matrix I I ℂ) (hP : P * P = 1)
    (v : Qatlib.Foundations.PureStateMath.QState I) (hv : v ≠ 0) : P *ᵥ v ≠ 0 := by
  intro hz
  apply hv
  calc
    v = P *ᵥ (P *ᵥ v) := by rw [Matrix.mulVec_mulVec, hP, Matrix.one_mulVec]
    _ = 0 := by rw [hz, Matrix.mulVec_zero]

/-- Scalar square and an anticommuting involution supply the positive square-root
eigenvalue without any statement about its multiplicity. -/
private theorem exists_positive_gram_eigenvector [Nonempty I]
    (T P : Matrix I I ℂ) (ρ : ℝ)
    (hT : T.IsHermitian) (hP : P * P = 1)
    (hTT : T * T = (((ρ ^ 2 : ℝ) : ℂ)) • (1 : Matrix I I ℂ))
    (hTP : T * P = -(P * T)) :
    ∃ v : Qatlib.Foundations.PureStateMath.QState I, v ≠ 0 ∧ T *ᵥ v = (ρ : ℂ) • v := by
  classical
  let i : I := Classical.choice (inferInstance : Nonempty I)
  let v : Qatlib.Foundations.PureStateMath.QState I := ⇑(hT.eigenvectorBasis i)
  let eig : ℝ := hT.eigenvalues i
  have hv : v ≠ 0 :=
    (ofLp_eq_zero 2).ne.2 (hT.eigenvectorBasis.orthonormal.ne_zero i)
  have hTv : T *ᵥ v = (eig : ℂ) • v := by
    simpa only [v, eig, RCLike.real_smul_eq_coe_smul (K := ℂ)] using!
      hT.mulVec_eigenvectorBasis i
  have hscalar : (((ρ ^ 2 : ℝ) : ℂ)) • v = (eig : ℂ) ^ 2 • v := by
    calc
      _ = (T * T) *ᵥ v := by
        rw [hTT, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = T *ᵥ (T *ᵥ v) := (Matrix.mulVec_mulVec v T T).symm
      _ = (eig : ℂ) • ((eig : ℂ) • v) := by rw [hTv, Matrix.mulVec_smul, hTv]
      _ = (eig : ℂ) ^ 2 • v := by rw [smul_smul, pow_two]
  have heigsq : eig ^ 2 = ρ ^ 2 := by
    have he := smul_left_injective ℂ hv hscalar
    exact_mod_cast he.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heigsq with heig | heig
  · exact ⟨v, hv, by simpa only [heig] using hTv⟩
  · refine ⟨P *ᵥ v, involution_mulVec_ne_zero P hP v hv, ?_⟩
    have hf := flip_gram_eigenvector T P v (eig : ℂ) hTP hTv
    simpa only [heig, Complex.ofReal_neg, neg_neg] using hf

/-- The existing sharp upper radius is attained on a nonempty finite register. -/
theorem exact_gram_operator_norm [Nonempty I]
    (P Q : Matrix I I ℂ) (c h d : ℝ)
    (hPh : P.IsHermitian) (hQh : Q.IsHermitian)
    (hP : P * P = 1) (hQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (hcs : c ^ 2 + h ^ 2 - d ^ 2 = 1) :
    ‖Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q d h c 1‖ = Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d := by
  let F := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q d h c 1
  let T := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramComponent P Q c h
  let ρ := Real.sqrt (1 + d ^ 2)
  let R := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d
  have hρsq : ρ ^ 2 = 1 + d ^ 2 :=
    Real.sq_sqrt (show 0 ≤ 1 + d ^ 2 by positivity)
  have hT : T.IsHermitian := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharp_gram_component_hermitian P Q c h hPh hQh hPQ
  have hTT : T * T = (((ρ ^ 2 : ℝ) : ℂ)) • (1 : Matrix I I ℂ) := by
    change Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramComponent P Q c h * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramComponent P Q c h = _
    rw [Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharp_gram_component_square P Q c h d hP hQ hPQ hcs, hρsq]
  have hTP : T * P = -(P * T) :=
    Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharp_gram_component_anticommute P Q c h hP hQ hPQ
  obtain ⟨v, hv, hTv⟩ := exists_positive_gram_eigenvector T P ρ hT hP hTT hTP
  have hgram : Fᴴ * F = (((1 + 2 * d ^ 2 : ℝ) : ℂ)) • (1 : Matrix I I ℂ) +
      (((2 * d : ℝ) : ℂ)) • T :=
    Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharp_gram_identity P Q c h d hPh hQh hP hQ hPQ hcs
  have hextreme : ∃ w : Qatlib.Foundations.PureStateMath.QState I, w ≠ 0 ∧
      (Fᴴ * F) *ᵥ w = (((R ^ 2 : ℝ) : ℂ)) • w := by
    by_cases hd : 0 ≤ d
    · refine ⟨v, hv, ?_⟩
      rw [hgram, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, hTv, smul_smul, ← add_smul]
      apply congrArg (fun z : ℂ => z • v)
      have hr : 1 + 2 * d ^ 2 + (2 * d) * ρ = R ^ 2 := by
        dsimp only [R, Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius]
        rw [abs_of_nonneg hd]
        change 1 + 2 * d ^ 2 + (2 * d) * ρ = (ρ + d) ^ 2
        nlinarith [hρsq]
      exact_mod_cast hr
    · let w := P *ᵥ v
      have hw : w ≠ 0 := involution_mulVec_ne_zero P hP v hv
      have hTw : T *ᵥ w = (-(ρ : ℂ)) • w :=
        flip_gram_eigenvector T P v (ρ : ℂ) hTP hTv
      refine ⟨w, hw, ?_⟩
      rw [hgram, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, hTw, smul_smul, ← add_smul]
      apply congrArg (fun z : ℂ => z • w)
      have hr : 1 + 2 * d ^ 2 + (2 * d) * (-ρ) = R ^ 2 := by
        dsimp only [R, Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius]
        rw [abs_of_neg (lt_of_not_ge hd)]
        change 1 + 2 * d ^ 2 + (2 * d) * (-ρ) = (ρ + -d) ^ 2
        nlinarith [hρsq]
      exact_mod_cast hr
  obtain ⟨w, hw, hGw⟩ := hextreme
  have hwE : toEuclidean_fromVec w ≠ 0 := by
    intro hz
    exact hw ((toLp_eq_zero 2).mp hz)
  have hnpos : 0 < ‖toEuclidean_fromVec w‖ := norm_pos_iff.mpr hwE
  have hbound := l2_norm_mulVec_fromVec_le (Fᴴ * F) w
  rw [hGw] at hbound
  have hwrap : toEuclidean_fromVec ((((R ^ 2 : ℝ) : ℂ)) • w) =
      (((R ^ 2 : ℝ) : ℂ)) • toEuclidean_fromVec w := rfl
  rw [hwrap, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg R)] at hbound
  have hlower : R ^ 2 ≤ ‖Fᴴ * F‖ := le_of_mul_le_mul_right hbound hnpos
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at hlower
  have hR : 0 ≤ R :=
    add_nonneg (Real.sqrt_nonneg (1 + d ^ 2)) (abs_nonneg d)
  apply le_antisymm (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharp_gram_operator_norm P Q c h d hPh hQh hP hQ hPQ hcs)
  change R ≤ ‖F‖
  nlinarith [norm_nonneg F]

/-- Exact norms of the actual generic polynomial and its actual matrix inverse. -/
theorem exact_gram_generic_norms [Nonempty I]
    (P Q : Matrix I I ℂ) (c h d : ℝ)
    (hPh : P.IsHermitian) (hQh : Q.IsHermitian)
    (hP : P * P = 1) (hQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (hcs : c ^ 2 + h ^ 2 - d ^ 2 = 1) :
    let F := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q d h c 1
    let R := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d
    ‖F‖ = R ∧ ‖F⁻¹‖ = R := by
  dsimp only
  refine ⟨exact_gram_operator_norm P Q c h d hPh hQh hP hQ hPQ hcs, ?_⟩
  have hi := (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep_inverse P Q d h c 1 hP hQ hPQ (by nlinarith [hcs])).1
  rw [Matrix.inv_eq_left_inv hi]
  have hnegative : c ^ 2 + (-h) ^ 2 - (-d) ^ 2 = 1 := by nlinarith [hcs]
  have hn := exact_gram_operator_norm P Q c (-h) (-d) hPh hQh hP hQ hPQ hnegative
  rw [Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep_neg_coefficients] at hn
  simpa only [Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius, neg_sq, abs_neg] using hn

/-- The original physical trigonometric parameters attain the same exact radius
for both the forward operator and its actual inverse, at every real time. -/
theorem exact_gram_physical_norms [Nonempty I]
    (P Q : Matrix I I ℂ) (a ω ν t : ℝ)
    (hPh : P.IsHermitian) (hQh : Q.IsHermitian)
    (hP : P * P = 1) (hQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (_ha : 0 < a) (_haω : a < ω) (hν : 0 < ν) (hsq : ν ^ 2 = ω ^ 2 - a ^ 2) :
    let F := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν)
    let R := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius (a * (Real.sin (ν * t) / ν))
    ‖F‖ = R ∧ ‖F⁻¹‖ = R := by
  let c := Real.cos (ν * t)
  let s := Real.sin (ν * t) / ν
  have hcurve : c ^ 2 + (ω * s) ^ 2 - (a * s) ^ 2 = 1 := by
    calc
      _ = Real.cos (ν * t) ^ 2 + (ω ^ 2 - a ^ 2) *
          (Real.sin (ν * t) / ν) ^ 2 := by dsimp [c, s]; ring
      _ = Real.cos (ν * t) ^ 2 + Real.sin (ν * t) ^ 2 := by
        rw [← hsq, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hν.ne')]
      _ = 1 := by nlinarith [Real.sin_sq_add_cos_sq (ν * t)]
  have hn := exact_gram_generic_norms P Q c (ω * s) (a * s)
    hPh hQh hP hQ hPQ hcurve
  dsimp only at hn
  rw [Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep_physical_coefficients] at hn
  exact hn

/-- Complete generic and original physical exact operator-norm specification. -/
theorem exact_gram_bounds : ExactGramSpecification := by
  constructor
  · intro I _ _ _ P Q c h d hPh hQh hP hQ hPQ hcs
    exact exact_gram_generic_norms P Q c h d hPh hQh hP hQ hPQ hcs
  · intro I _ _ _ P Q a ω ν t hPh hQh hP hQ hPQ ha haω hν hsq
    exact exact_gram_physical_norms P Q a ω ν t hPh hQh hP hQ hPQ ha haω hν hsq

end QuantumAlgorithmResearch.LCHSCommutatorScaling
