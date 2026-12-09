import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurEnergyContraction
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurIdealIsometry
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! candidate. Bilinear material-energy error of the same
actual Vhat and the independently defined original physical idealState.
All state norms are Euclidean. Material bounds come from the original
rational certificate; no correct-ideal, isometry, or mask promise is input.
No global original-Gram identification or new native-word claim is made.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurEnergyError
open Matrix
open ShiftedSchurEnergyContraction ShiftedSchurMaterialSandwich
open scoped Classical Matrix.Norms.L2Operator
set_option autoImplicit false

noncomputable def epsilon (t : ℕ) : ℝ := Real.sqrt 1487/128/(2:ℝ)^t

private theorem inner_bound {I : Type} [Fintype I] [DecidableEq I] (x y : Qatlib.Foundations.PureStateMath.QState I) :
    ‖Qatlib.Foundations.PureStateMath.Inner x y‖≤‖toEuclidean_fromVec x‖*‖toEuclidean_fromVec y‖ := by
  rw [←inner_euclidean_fromVec]
  exact _root_.norm_inner_le_norm (𝕜:=ℂ) _ _

private theorem inner_sub_right' {I : Type} [Fintype I] [DecidableEq I]
    (x y z : Qatlib.Foundations.PureStateMath.QState I) : Qatlib.Foundations.PureStateMath.Inner x (y-z)=Qatlib.Foundations.PureStateMath.Inner x y-Qatlib.Foundations.PureStateMath.Inner x z := by
  simp only [←inner_euclidean_fromVec]
  change inner ℂ (toEuclidean_fromVec x) (toEuclidean_fromVec y-toEuclidean_fromVec z)=_
  exact _root_.inner_sub_right _ _ _

private theorem diagonal_bound {I : Type} [Fintype I] [DecidableEq I]
    (d : I→ℂ) (c : ℝ) (hc : 0≤c) (hd : ∀ i, ‖d i‖≤c) (x : Qatlib.Foundations.PureStateMath.QState I) :
    ‖toEuclidean_fromVec (Matrix.diagonal d*ᵥx)‖≤c*‖toEuclidean_fromVec x‖ := by
  have hop : ‖Matrix.diagonal d‖≤c := by
    rw [Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg hc]
    exact hd
  exact (l2_norm_mulVec_fromVec_le _ _).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg _))

private theorem pairing_difference {I : Type} [Fintype I] [DecidableEq I]
    (D : Matrix I I ℂ) (u v x y : Qatlib.Foundations.PureStateMath.QState I) :
    Qatlib.Foundations.PureStateMath.Inner u (D*ᵥv)-Qatlib.Foundations.PureStateMath.Inner x (D*ᵥy)=
      Qatlib.Foundations.PureStateMath.Inner (u-x) (D*ᵥv)+Qatlib.Foundations.PureStateMath.Inner x (D*ᵥ(v-y)) := by
  rw [Matrix.mulVec_sub]
  simp only [←inner_euclidean_fromVec]
  change inner ℂ (toEuclidean_fromVec u) (toEuclidean_fromVec (D*ᵥv))-
    inner ℂ (toEuclidean_fromVec x) (toEuclidean_fromVec (D*ᵥy))=
    inner ℂ (toEuclidean_fromVec u-toEuclidean_fromVec x) (toEuclidean_fromVec (D*ᵥv))+
      inner ℂ (toEuclidean_fromVec x)
        (toEuclidean_fromVec (D*ᵥv)-toEuclidean_fromVec (D*ᵥy))
  rw [_root_.inner_sub_left,_root_.inner_sub_right]
  ring

private theorem two_column_bound {I : Type} [Fintype I] [DecidableEq I]
    (D : Matrix I I ℂ) (u v x y : Qatlib.Foundations.PureStateMath.QState I) (a b eps : ℝ)
    (ha : 0≤a) (hb : 0≤b)
    (hD : ∀ z, ‖toEuclidean_fromVec (D*ᵥz)‖≤‖toEuclidean_fromVec z‖)
    (hv : ‖toEuclidean_fromVec v‖=b) (hx : ‖toEuclidean_fromVec x‖=a)
    (he1 : ‖toEuclidean_fromVec (u-x)‖≤eps*a)
    (he2 : ‖toEuclidean_fromVec (v-y)‖≤eps*b) :
    ‖Qatlib.Foundations.PureStateMath.Inner u (D*ᵥv)-Qatlib.Foundations.PureStateMath.Inner x (D*ᵥy)‖≤2*eps*a*b := by
  rw [pairing_difference]
  have h1 := (inner_bound (u-x) (D*ᵥv)).trans
    (mul_le_mul_of_nonneg_left (hD v) (norm_nonneg _))
  rw [hv] at h1
  have h1' := h1.trans (mul_le_mul_of_nonneg_right he1 hb)
  have h2 := (inner_bound x (D*ᵥ(v-y))).trans
    (mul_le_mul_of_nonneg_left (hD (v-y)) (norm_nonneg _))
  rw [hx] at h2
  have h2' := h2.trans (mul_le_mul_of_nonneg_left he2 ha)
  exact (norm_add_le _ _).trans (by nlinarith only [h1',h2'])

private theorem actual_mask_bound (n t J q : ℕ) (ell a b sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma)
    (hH : 2*sigma/ell≤(H:ℚ)) (x : Qatlib.Foundations.PureStateMath.QState (Reg (ShiftedSchurCellColumn.width n t))) :
    ‖toEuclidean_fromVec (diagonalMask n t J q a b sigma H*ᵥx)‖≤
      ‖toEuclidean_fromVec x‖ := by
  have hsigma : (0:ℝ)<(sigma:ℝ) := by exact_mod_cast hell.trans_le (ha.1.trans ha.2)
  have hratio : (0:ℝ)≤(ell:ℝ)/(sigma:ℝ) :=
    div_nonneg (by exact_mod_cast hell.le) hsigma.le
  have hpoint : ∀ z, ‖((rbar H*maskValue n t J q a b sigma H z:ℝ):ℂ)‖≤1 := by
    intro z
    have hd := ShiftedSchurMaterialMean.scaled_value_bounds n J q ell a b sigma H hell ha hb hH
      (ShiftedSchurMaterialFrame.selected
        (ShiftedSchurMaterialFrame.actualInputs n (2*t+2*n+12)
          (2*t+8) (2*t+8) ((2*t+8)-1)) z)
    change 0≤rbar H*maskValue n t J q a b sigma H z ∧
      rbar H*maskValue n t J q a b sigma H z≤1-(ell:ℝ)/(sigma:ℝ) at hd
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd.1]
    linarith only [hd.2,hratio]
  have h := diagonal_bound
    (fun z => ((rbar H*maskValue n t J q a b sigma H z:ℝ):ℂ)) 1 (by norm_num) hpoint x
  simpa only [diagonalMask,one_mul] using h

private theorem rounding_mask_bound (n t J q : ℕ) (ell a b sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma)
    (hH : 2*sigma/ell≤(H:ℚ)) (x : Qatlib.Foundations.PureStateMath.QState (Reg (ShiftedSchurCellColumn.width n t))) :
    ‖toEuclidean_fromVec
      ((Matrix.diagonal (fun z => (exactMaskValue n t J a b sigma z:ℂ))-
        diagonalMask n t J q a b sigma H)*ᵥx)‖≤
      (1/(2:ℝ)^q)*‖toEuclidean_fromVec x‖ := by
  have he : Matrix.diagonal (fun z => (exactMaskValue n t J a b sigma z:ℂ))-
      diagonalMask n t J q a b sigma H = Matrix.diagonal (fun z =>
        ((exactMaskValue n t J a b sigma z-rbar H*maskValue n t J q a b sigma H z:ℝ):ℂ)) := by
    ext i j
    by_cases h : i=j
    · subst j; simp [diagonalMask]
    · simp [diagonalMask,h]
  rw [he]
  apply diagonal_bound _ _ (by positivity)
  intro z
  have hd := scalar_rounding_bounds n J q ell a b sigma H hell ha hb hH
    (ShiftedSchurMaterialFrame.selected
      (ShiftedSchurMaterialFrame.actualInputs n (2*t+2*n+12)
        (2*t+8) (2*t+8) ((2*t+8)-1)) z)
  change 0≤exactMaskValue n t J a b sigma z-rbar H*maskValue n t J q a b sigma H z ∧
    exactMaskValue n t J a b sigma z-rbar H*maskValue n t J q a b sigma H z≤1/(2:ℝ)^q at hd
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd.1]
  exact hd.2

noncomputable def idealPair (n t J : ℕ) (a b sigma : ℚ)
    (alpha beta : Qatlib.Foundations.PureStateMath.QState (ShiftedSchurCoherentMagnitude.ValidLabel n)) : ℂ :=
  Qatlib.Foundations.PureStateMath.Inner (ShiftedSchurCellColumn.idealState n t alpha)
    (Matrix.diagonal (fun z => (exactMaskValue n t J a b sigma z:ℂ))*ᵥ
      ShiftedSchurCellColumn.idealState n t beta)

private theorem sandwich_pair {O I : Type} [Fintype O] [DecidableEq O]
    [Fintype I] [DecidableEq I] (U : Matrix O I ℂ) (D : Matrix O O ℂ)
    (alpha beta : Qatlib.Foundations.PureStateMath.QState I) :
    Qatlib.Foundations.PureStateMath.Inner alpha ((Uᴴ*D*U)*ᵥbeta)=Qatlib.Foundations.PureStateMath.Inner (U*ᵥalpha) (D*ᵥ(U*ᵥbeta)) := by
  simp only [Qatlib.Foundations.PureStateMath.Inner,Matrix.star_mulVec,Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul,Matrix.mul_assoc]

/-- Perturbation of the actual native column against the independently
defined physical ideal column, through the SAME rounded material mask. -/
theorem column_energy_error (n t J q : ℕ) (ell a b sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma)
    (hH : 2*sigma/ell≤(H:ℚ))
    (alpha beta : Qatlib.Foundations.PureStateMath.QState (ShiftedSchurCoherentMagnitude.ValidLabel n)) :
    ‖Qatlib.Foundations.PureStateMath.Inner alpha (energy n t J q a b sigma H*ᵥbeta)-
      Qatlib.Foundations.PureStateMath.Inner (ShiftedSchurCellColumn.idealState n t alpha)
        (diagonalMask n t J q a b sigma H*ᵥShiftedSchurCellColumn.idealState n t beta)‖≤
      2*epsilon t*‖toEuclidean_fromVec alpha‖*‖toEuclidean_fromVec beta‖ := by
  unfold energy
  rw [sandwich_pair]
  exact two_column_bound _ _ _ _ _ _ _ _ (norm_nonneg _) (norm_nonneg _)
    (actual_mask_bound n t J q ell a b sigma H hell ha hb hH)
    (Vhat_norm n t beta) (ShiftedSchurIdealIsometry.idealState_norm n t alpha)
    (Vhat_error n t alpha) (Vhat_error n t beta)

/-- Actual paid-word energy versus the original explicit ideal column with
the exact material mask. Error is bilinear, with no label count or eps².
Literal cell/material interpretation additionally uses 1≤J≤n elsewhere. -/
theorem energy_error (n t J q : ℕ) (ell a b sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma)
    (hH : 2*sigma/ell≤(H:ℚ))
    (alpha beta : Qatlib.Foundations.PureStateMath.QState (ShiftedSchurCoherentMagnitude.ValidLabel n)) :
    ‖Qatlib.Foundations.PureStateMath.Inner alpha (energy n t J q a b sigma H*ᵥbeta)-idealPair n t J a b sigma alpha beta‖≤
      (2*epsilon t+1/(2:ℝ)^q)*‖toEuclidean_fromVec alpha‖*‖toEuclidean_fromVec beta‖ := by
  let x := ShiftedSchurCellColumn.idealState n t alpha
  let y := ShiftedSchurCellColumn.idealState n t beta
  let D := Matrix.diagonal (fun z => (exactMaskValue n t J a b sigma z:ℂ))
  let Dh := diagonalMask n t J q a b sigma H
  have hr : ‖Qatlib.Foundations.PureStateMath.Inner x (D*ᵥy)-Qatlib.Foundations.PureStateMath.Inner x (Dh*ᵥy)‖≤
      (1/(2:ℝ)^q)*‖toEuclidean_fromVec alpha‖*‖toEuclidean_fromVec beta‖ := by
    rw [←inner_sub_right',←Matrix.sub_mulVec]
    have h := (inner_bound x ((D-Dh)*ᵥy)).trans
      (mul_le_mul_of_nonneg_left
        (rounding_mask_bound n t J q ell a b sigma H hell ha hb hH y) (norm_nonneg _))
    dsimp only [x,y] at h
    rw [ShiftedSchurIdealIsometry.idealState_norm n t alpha,
      ShiftedSchurIdealIsometry.idealState_norm n t beta] at h
    nlinarith only [h]
  have hc := column_energy_error n t J q ell a b sigma H hell ha hb hH alpha beta
  have htri := norm_sub_le_norm_sub_add_norm_sub (Qatlib.Foundations.PureStateMath.Inner alpha (energy n t J q a b sigma H*ᵥbeta))
    (Qatlib.Foundations.PureStateMath.Inner x (Dh*ᵥy)) (Qatlib.Foundations.PureStateMath.Inner x (D*ᵥy))
  have hr' : ‖Qatlib.Foundations.PureStateMath.Inner x (Dh*ᵥy)-Qatlib.Foundations.PureStateMath.Inner x (D*ᵥy)‖≤
      (1/(2:ℝ)^q)*‖toEuclidean_fromVec alpha‖*‖toEuclidean_fromVec beta‖ := by
    rw [norm_sub_rev]
    exact hr
  change ‖Qatlib.Foundations.PureStateMath.Inner alpha (energy n t J q a b sigma H*ᵥbeta)-Qatlib.Foundations.PureStateMath.Inner x (D*ᵥy)‖≤_
  nlinarith only [htri,hc,hr']

/-- A concrete absolute-precision recipe retains slack without increasing
the column-search precision: use material precision p+2 and column t=p. -/
theorem energy_precision (n p J : ℕ) (ell a b sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ))
    (alpha beta : Qatlib.Foundations.PureStateMath.QState (ShiftedSchurCoherentMagnitude.ValidLabel n)) :
    ‖Qatlib.Foundations.PureStateMath.Inner alpha (energy n p J (p+2) a b sigma H*ᵥbeta)-
      idealPair n p J a b sigma alpha beta‖ ≤
      ((7/8:ℝ)/(2:ℝ)^p)*‖toEuclidean_fromVec alpha‖*‖toEuclidean_fromVec beta‖ := by
  have hs : Real.sqrt (1487:ℝ) ≤ 40 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1487)]
  have hc : 2*epsilon p+1/(2:ℝ)^(p+2) ≤ (7/8:ℝ)/(2:ℝ)^p := by
    calc
      _ = (Real.sqrt 1487/64+1/4)/(2:ℝ)^p := by
        unfold epsilon
        rw [pow_add]
        norm_num
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  exact (energy_error n p J (p+2) ell a b sigma H hell ha hb hH alpha beta).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) (norm_nonneg _))

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurEnergyError
