import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurOriginalEnergy
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurEnergyError
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! bounded actual energy norm consumer. G retains BOTH reference
normalizers. The joint block axes (k,v) are swapped before applying labels.
No Schur inverse, Neumann program, or supplied-correct-matrix premise. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurEnergyNorm
open Qatlib Matrix
open ShiftedSchurCoherentMagnitude (ValidLabel)
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurWeightSearch.program ShiftedSchurWeightPair.program
  ShiftedSchurBracketStep.program q1CosWordProgram booleanSignedExprProgram
  ShiftedSchurCellColumn.idealState ShiftedSchurOriginalEnergy.G

noncomputable def jointB (n J : ℕ) (a b sigma : ℚ) : Matrix (ValidLabel n) (ValidLabel n) ℂ :=
  let e := (Equiv.prodComm (Fin (2^n)) (ShiftedSchurOriginalEnergy.Transverse n)).trans
    (ShiftedSchurOriginalEnergy.labels n)
  Matrix.reindex e e (Matrix.blockDiagonal (fun v =>
    (1 : Matrix (Fin (2^n)) (Fin (2^n)) ℂ)-(sigma : ℂ)⁻¹ • ShiftedSchurOriginalEnergy.G n J a b v))

theorem joint_entry (n J : ℕ) (a b sigma : ℚ)
    (v v' : ShiftedSchurOriginalEnergy.Transverse n) (k k' : Fin (2^n)) :
    jointB n J a b sigma (ShiftedSchurOriginalEnergy.labels n (v,k))
      (ShiftedSchurOriginalEnergy.labels n (v',k')) =
      if v=v' then (1-(sigma : ℂ)⁻¹ • ShiftedSchurOriginalEnergy.G n J a b v) k k' else 0 := by
  change Matrix.blockDiagonal (fun w =>
    (1 : Matrix (Fin (2^n)) (Fin (2^n)) ℂ)-(sigma : ℂ)⁻¹ • ShiftedSchurOriginalEnergy.G n J a b w)
      (k,v) (k',v') = _
  exact Matrix.blockDiagonal_apply' _ _ _ _ _

private theorem joint_action (n J : ℕ) (a b sigma : ℚ) (beta : Qatlib.Foundations.PureStateMath.QState (ValidLabel n))
    (v : ShiftedSchurOriginalEnergy.Transverse n) (k : Fin (2^n)) :
    (jointB n J a b sigma *ᵥ beta) (ShiftedSchurOriginalEnergy.labels n (v,k)) =
      ((1-(sigma : ℂ)⁻¹ • ShiftedSchurOriginalEnergy.G n J a b v) *ᵥ
        ShiftedSchurOriginalEnergy.slice n beta v) k := by
  simp only [Matrix.mulVec,dotProduct]
  rw [←Equiv.sum_comp (ShiftedSchurOriginalEnergy.labels n),Fintype.sum_prod_type]
  simp_rw [joint_entry]
  rw [Finset.sum_eq_single v]
  · apply Finset.sum_congr rfl
    intro k' _
    change (if v=v then (1-(sigma : ℂ)⁻¹ • ShiftedSchurOriginalEnergy.G n J a b v) k k'
      else 0)*beta (ShiftedSchurOriginalEnergy.labels n (v,k')) =
      (1-(sigma : ℂ)⁻¹ • ShiftedSchurOriginalEnergy.G n J a b v) k k'*
        beta (ShiftedSchurOriginalEnergy.labels n (v,k'))
    rw [if_pos rfl]
  · intro v' _ hv'
    simp only [if_neg (Ne.symm hv'),zero_mul,Finset.sum_const_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private theorem joint_inner (n J : ℕ) (a b sigma : ℚ) (alpha beta : Qatlib.Foundations.PureStateMath.QState (ValidLabel n)) :
    Qatlib.Foundations.PureStateMath.Inner alpha (jointB n J a b sigma *ᵥ beta) =
      ∑ v : ShiftedSchurOriginalEnergy.Transverse n,
        Qatlib.Foundations.PureStateMath.Inner (ShiftedSchurOriginalEnergy.slice n alpha v)
          ((1-(sigma : ℂ)⁻¹ • ShiftedSchurOriginalEnergy.G n J a b v) *ᵥ
            ShiftedSchurOriginalEnergy.slice n beta v) := by
  rw [inner_apply,←Equiv.sum_comp (ShiftedSchurOriginalEnergy.labels n),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  rw [inner_apply]
  apply Finset.sum_congr rfl
  intro k _
  simpa only [ShiftedSchurOriginalEnergy.slice] using
    congrArg (fun z : ℂ => (starRingEnd ℂ) (alpha (ShiftedSchurOriginalEnergy.labels n (v,k)))*z)
      (joint_action n J a b sigma beta v k)

/-- Existing idealPair is precisely the normalized original Schur block
matrix on the original full valid-label space. -/
theorem ideal_pair (n t J : ℕ) (hJ : 1 ≤ J) (hJn : J ≤ n)
    (ell a b sigma : ℚ) (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma)
    (alpha beta : Qatlib.Foundations.PureStateMath.QState (ValidLabel n)) :
    ShiftedSchurEnergyError.idealPair n t J a b sigma alpha beta =
      Qatlib.Foundations.PureStateMath.Inner alpha (jointB n J a b sigma *ᵥ beta) := by
  have h := ShiftedSchurOriginalEnergy.original_energy_inner n t J hJ hJn
    ell a b sigma hell ha hb alpha beta
  change ShiftedSchurEnergyError.idealPair n t J a b sigma alpha beta = _ at h
  exact h.trans (joint_inner n J a b sigma alpha beta).symm

attribute [local irreducible] jointB ShiftedSchurEnergyContraction.energy

/-- Actual finite native energy versus the original normalized Schur joint
matrix, in the Euclidean L2 operator norm. No label-count factor appears. -/
theorem energy_norm (n t J q : ℕ) (hJ : 1 ≤ J) (hJn : J ≤ n)
    (ell a b sigma : ℚ) (H : ℕ) (hell : 0 < ell)
    (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma) (hH : 2*sigma/ell ≤ (H:ℚ)) :
    ‖ShiftedSchurEnergyContraction.energy n t J q a b sigma H-jointB n J a b sigma‖ ≤
      2*ShiftedSchurEnergyError.epsilon t+1/(2:ℝ)^q := by
  let D := ShiftedSchurEnergyContraction.energy n t J q a b sigma H-jointB n J a b sigma
  let delta := 2*ShiftedSchurEnergyError.epsilon t+1/(2:ℝ)^q
  have hdelta : 0 ≤ delta := by dsimp [delta,ShiftedSchurEnergyError.epsilon]; positivity
  change ‖D‖ ≤ delta
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le hdelta
  intro x y hx hy
  let alpha : Qatlib.Foundations.PureStateMath.QState (ValidLabel n) := toVec_fromEuclidean y
  let beta : Qatlib.Foundations.PureStateMath.QState (ValidLabel n) := toVec_fromEuclidean x
  have he := ShiftedSchurEnergyError.energy_error n t J q ell a b sigma H hell ha hb hH alpha beta
  rw [ideal_pair n t J hJ hJn ell a b sigma hell ha hb] at he
  have hd : Qatlib.Foundations.PureStateMath.Inner alpha (D *ᵥ beta) =
      Qatlib.Foundations.PureStateMath.Inner alpha (ShiftedSchurEnergyContraction.energy n t J q a b sigma H *ᵥ beta)-
        Qatlib.Foundations.PureStateMath.Inner alpha (jointB n J a b sigma *ᵥ beta) := by
    simp only [D,Matrix.sub_mulVec,Qatlib.Foundations.PureStateMath.Inner,dotProduct_sub]
  have he' : ‖Qatlib.Foundations.PureStateMath.Inner alpha (D *ᵥ beta)‖ ≤ delta := by
    rw [hd]
    simpa only [alpha,beta,delta,toEuclidean_fromVec_toVec_fromEuclidean,hx,hy,mul_one] using he
  have hc : (Matrix.toEuclideanCLM (𝕜:=ℂ) D) x=toEuclidean_fromVec (D *ᵥ beta) := by
    simpa only [beta,toEuclidean_fromVec_toVec_fromEuclidean,ApplyGate] using
      toEuclideanCLM_applyGate D beta
  have hn : ‖inner ℂ y ((Matrix.toEuclideanCLM (𝕜:=ℂ) D) x)‖ ≤ delta := by
    rw [hc,←show toEuclidean_fromVec alpha=y from toEuclidean_fromVec_toVec_fromEuclidean y,
      inner_euclidean_fromVec]
    exact he'
  calc
    (inner ℂ ((Matrix.toEuclideanCLM (𝕜:=ℂ) D) x) y).re ≤
        ‖inner ℂ ((Matrix.toEuclideanCLM (𝕜:=ℂ) D) x) y‖ := Complex.re_le_norm _
    _ = ‖inner ℂ y ((Matrix.toEuclideanCLM (𝕜:=ℂ) D) x)‖ := _root_.norm_inner_symm _ _
    _ ≤ delta := hn

theorem energy_precision (n p J : ℕ) (hJ : 1 ≤ J) (hJn : J ≤ n)
    (ell a b sigma : ℚ) (H : ℕ) (hell : 0 < ell)
    (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma) (hH : 2*sigma/ell ≤ (H:ℚ)) :
    ‖ShiftedSchurEnergyContraction.energy n p J (p+2) a b sigma H-jointB n J a b sigma‖ ≤
      (7/8:ℝ)/(2:ℝ)^p := by
  have hs : Real.sqrt (1487:ℝ) ≤ 40 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1487)]
  have hc : 2*ShiftedSchurEnergyError.epsilon p+1/(2:ℝ)^(p+2) ≤ (7/8:ℝ)/(2:ℝ)^p := by
    calc
      _ = (Real.sqrt 1487/64+1/4)/(2:ℝ)^p := by
        unfold ShiftedSchurEnergyError.epsilon
        rw [pow_add]; norm_num; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  exact (energy_norm n p J (p+2) hJ hJn ell a b sigma H hell ha hb hH).trans hc

open scoped MatrixOrder ComplexOrder Topology

attribute [local irreducible] ShiftedSchurMaterialSandwich.Vhat
  ShiftedSchurEnergyContraction.diagonalMask

theorem native_energy_norm (n t J q : ℕ) (_hJ : 1 ≤ J) (_hJn : J ≤ n)
    (ell a b sigma : ℚ) (H : ℕ) (hell : 0 < ell)
    (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma) (hH : 2*sigma/ell ≤ (H:ℚ)) :
    ‖ShiftedSchurEnergyContraction.energy n t J q a b sigma H‖ ≤
      1-(ell:ℝ)/(sigma:ℝ) := by
  let V : Matrix (Reg (ShiftedSchurCellColumn.width n t)) (ValidLabel n) ℂ :=
    ShiftedSchurMaterialSandwich.Vhat n t
  let M : Matrix (Reg (ShiftedSchurCellColumn.width n t))
      (Reg (ShiftedSchurCellColumn.width n t)) ℂ :=
    ShiftedSchurEnergyContraction.diagonalMask n t J q a b sigma H
  let rho : ℝ := 1-(ell:ℝ)/(sigma:ℝ)
  have hsigma : (0:ℝ) < (sigma:ℝ) := by exact_mod_cast hell.trans_le (ha.1.trans ha.2)
  have hls : (ell:ℝ) ≤ (sigma:ℝ) := by exact_mod_cast ha.1.trans ha.2
  have hrho : 0 ≤ rho := sub_nonneg.mpr ((div_le_iff₀ hsigma).mpr (by simpa only [one_mul] using hls))
  have hbound (x : Reg (ShiftedSchurCellColumn.width n t)) :
      0 ≤ ShiftedSchurEnergyContraction.rbar H *
        ShiftedSchurEnergyContraction.maskValue n t J q a b sigma H x ∧
      ShiftedSchurEnergyContraction.rbar H *
        ShiftedSchurEnergyContraction.maskValue n t J q a b sigma H x ≤ rho :=
    ShiftedSchurMaterialMean.scaled_value_bounds n J q ell a b sigma H hell ha hb hH _
  have hM : ‖M‖ ≤ rho := by
    dsimp only [M]
    rw [ShiftedSchurEnergyContraction.diagonalMask]
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hrho]
    intro x
    rw [Complex.norm_real, Real.norm_of_nonneg (hbound x).1]
    exact (hbound x).2
  have hV : ‖V‖ ≤ 1 :=
    Qatlib.Concepts.BlockEncoding.EncodingCore.isometry_norm_le (L := V)
      (ShiftedSchurEnergyContraction.Vhat_isometry n t)
  have hVH : ‖Vᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact hV
  rw [ShiftedSchurEnergyContraction.energy]
  change ‖Vᴴ * M * V‖ ≤ rho
  calc
    ‖Vᴴ * M * V‖ ≤ ‖Vᴴ * M‖ * ‖V‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Vᴴ‖ * ‖M‖) * ‖V‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * rho) * 1 :=
      mul_le_mul (mul_le_mul hVH hM (norm_nonneg _) zero_le_one) hV
        (norm_nonneg _) (mul_nonneg zero_le_one hrho)
    _ = rho := by ring

/-- The fixed joint target inherits the SAME contrast bound from all
actual native precisions. H is fixed throughout and does not occur in jointB. -/
theorem jointB_norm (n J : ℕ) (hJ : 1 ≤ J) (hJn : J ≤ n)
    (ell a b sigma : ℚ) (H : ℕ) (hell : 0 < ell)
    (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma) (hH : 2*sigma/ell ≤ (H:ℚ)) :
    ‖jointB n J a b sigma‖ ≤ 1-(ell:ℝ)/(sigma:ℝ) := by
  let rho : ℝ := 1-(ell:ℝ)/(sigma:ℝ)
  have hbound : ∀ p : ℕ, ‖jointB n J a b sigma‖ ≤ rho+(7/8:ℝ)/(2:ℝ)^p := by
    intro p
    let E := ShiftedSchurEnergyContraction.energy n p J (p+2) a b sigma H
    have he := energy_precision n p J hJ hJn ell a b sigma H hell ha hb hH
    have hn := native_energy_norm n p J (p+2) hJ hJn ell a b sigma H hell ha hb hH
    calc
      ‖jointB n J a b sigma‖ = ‖(jointB n J a b sigma-E)+E‖ := by rw [sub_add_cancel]
      _ ≤ ‖jointB n J a b sigma-E‖+‖E‖ := norm_add_le _ _
      _ ≤ (7/8:ℝ)/(2:ℝ)^p+rho := add_le_add (by rw [norm_sub_rev]; exact he) hn
      _ = rho+(7/8:ℝ)/(2:ℝ)^p := add_comm _ _
  have hgeom : Filter.Tendsto (fun p : ℕ => 1/(2:ℝ)^p) Filter.atTop (𝓝 (0:ℝ)) := by
    simpa only [_root_.one_div_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num))
  have hzero : Filter.Tendsto (fun p : ℕ => (7/8:ℝ)/(2:ℝ)^p) Filter.atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_one_div,mul_zero] using hgeom.const_mul (7/8:ℝ)
  have hlim : Filter.Tendsto (fun p : ℕ => rho+(7/8:ℝ)/(2:ℝ)^p) Filter.atTop (𝓝 rho) := by
    simpa only [add_zero] using Filter.Tendsto.add tendsto_const_nhds hzero
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall hbound)
end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurEnergyNorm
