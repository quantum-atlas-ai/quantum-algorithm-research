import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
/-!
# The sharp Euclidean norm of a rectangular shear

Norm attainment is derived from finite-dimensional compactness, never
supplied as a hypothesis.
The direct sum must be nonzero; either individual index set may be empty.
No state preparation or access to a maximizing vector is asserted.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section
open Matrix Metric
open scoped Matrix.Norms.L2Operator BigOperators

namespace QuantumAlgorithmResearch.DenseHistory

def g6ShearFactor (s : ℝ) : ℝ := (Real.sqrt (4+s^2)+s)/2

private theorem factor_pos (s : ℝ) (hs : 0 ≤ s) : 0 < g6ShearFactor s := by
  have hr : 0 < Real.sqrt (4+s^2) := Real.sqrt_pos.mpr (by positivity)
  dsimp only [g6ShearFactor]
  positivity

private theorem factor_relation (s : ℝ) :
    (g6ShearFactor s)^2-s*g6ShearFactor s=1 := by
  have hr := Real.sq_sqrt (show 0 ≤ 4+s^2 by positivity)
  dsimp only [g6ShearFactor]
  nlinarith

private theorem scalar_shear_bound (s : ℝ) (hs : 0 ≤ s) (a b : ℝ) :
    (a+s*b)^2+b^2 ≤ (g6ShearFactor s)^2*(a^2+b^2) := by
  let c := g6ShearFactor s
  have hc : 0 < c := factor_pos s hs
  have hrel : c^2-s*c-1=0 := by
    have h := factor_relation s
    change c^2-s*c=1 at h
    linarith
  have he : c*(c^2*(a^2+b^2)-((a+s*b)^2+b^2)) = s*(c*a-b)^2 := by
    calc
      _ = s*(c*a-b)^2+(c*a^2+(c+s)*b^2)*(c^2-s*c-1) := by ring
      _ = _ := by rw [hrel,mul_zero,add_zero]
  have hd : 0 ≤ c^2*(a^2+b^2)-((a+s*b)^2+b^2) :=
    (mul_nonneg_iff_of_pos_left hc).mp (by rw [he]; positivity)
  exact sub_nonneg.mp hd

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

private def pack (x : EuclideanSpace ℂ K) (y : EuclideanSpace ℂ I) :
    EuclideanSpace ℂ (K ⊕ I) := WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp)

private def shear (F : Matrix K I ℂ) : Matrix (K ⊕ I) (K ⊕ I) ℂ :=
  Matrix.fromBlocks 1 F 0 1

omit [DecidableEq I] [DecidableEq K] in
private theorem pack_norm_sq (x : EuclideanSpace ℂ K) (y : EuclideanSpace ℂ I) :
    ‖pack x y‖^2=‖x‖^2+‖y‖^2 := by
  simp [pack,EuclideanSpace.norm_sq_eq,Fintype.sum_sum_type]

private theorem shear_image_norm_sq (F : Matrix K I ℂ)
    (x : EuclideanSpace ℂ K) (y : EuclideanSpace ℂ I) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := K ⊕ I) (shear F) (pack x y)‖^2 =
      ‖x+F.toEuclideanLin y‖^2+‖y‖^2 := by
  simp [EuclideanSpace.norm_sq_eq,
    shear,pack,Matrix.fromBlocks_mulVec,Fintype.sum_sum_type,Matrix.toLpLin_apply]

omit [DecidableEq K] in
/-- The rectangular norm is attained on a unit vector when F is nonzero.
The assertion is proved here using the compact closed unit ball. -/
private theorem matrix_norm_attained (F : Matrix K I ℂ) (hF : F ≠ 0) :
    ∃ v : EuclideanSpace ℂ I, ‖v‖=1 ∧ ‖F.toEuclideanLin v‖=‖F‖ := by
  let L : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ K :=
    LinearMap.toContinuousLinearMap F.toEuclideanLin
  have hL : ‖L‖=‖F‖ := rfl
  have hLp : 0 < ‖L‖ := by rw [hL]; exact norm_pos_iff.mpr hF
  letI : ProperSpace (EuclideanSpace ℂ I) :=
    FiniteDimensional.proper ℂ (EuclideanSpace ℂ I)
  obtain ⟨v,hv,hmax⟩ := (isCompact_closedBall (0 : EuclideanSpace ℂ I) 1).exists_isMaxOn
    (nonempty_closedBall.mpr (show (0:ℝ) ≤ 1 by norm_num)) L.continuous.norm.continuousOn
  have hvle : ‖v‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hv
  have hmaxnorm : ‖L‖ ≤ ‖L v‖ := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
    intro z hz
    apply hmax
    simpa only [Metric.mem_closedBall,dist_zero_right,hz] using (le_refl (1:ℝ))
  have he : ‖L v‖=‖L‖ := by
    apply le_antisymm _ hmaxnorm
    calc
      ‖L v‖ ≤ ‖L‖*‖v‖ := L.le_opNorm v
      _ ≤ ‖L‖*1 := mul_le_mul_of_nonneg_left hvle (norm_nonneg _)
      _ = ‖L‖ := mul_one _
  have hvge : 1 ≤ ‖v‖ := by
    have hb := L.le_opNorm v
    rw [he] at hb
    nlinarith
  refine ⟨v,le_antisymm hvle hvge,?_⟩
  change ‖L v‖=‖F‖
  exact he.trans hL

private theorem shear_norm_le (F : Matrix K I ℂ) : ‖shear F‖ ≤ g6ShearFactor ‖F‖ := by
  have hc := factor_pos ‖F‖ (norm_nonneg _)
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ hc.le
  intro z
  let x : EuclideanSpace ℂ K := WithLp.toLp 2 (z.ofLp ∘ Sum.inl)
  let y : EuclideanSpace ℂ I := WithLp.toLp 2 (z.ofLp ∘ Sum.inr)
  have hz : z=pack x y := by
    ext j
    cases j <;> rfl
  rw [hz]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc.le (norm_nonneg _))).mp
  rw [shear_image_norm_sq,mul_pow,pack_norm_sq]
  have hFy : ‖F.toEuclideanLin y‖ ≤ ‖F‖*‖y‖ := Matrix.l2_opNorm_mulVec F y
  have hsum : ‖x+F.toEuclideanLin y‖ ≤ ‖x‖+‖F‖*‖y‖ :=
    (norm_add_le _ _).trans (add_le_add (le_refl _) hFy)
  have hsquare : ‖x+F.toEuclideanLin y‖^2 ≤ (‖x‖+‖F‖*‖y‖)^2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hsum
  exact (add_le_add hsquare (le_refl _)).trans
    (scalar_shear_bound ‖F‖ (norm_nonneg _) ‖x‖ ‖y‖)

/-- Exact Euclidean operator norm of the actual rectangular shear. Empty I or
empty K is allowed, but the whole direct sum must be nonzero. -/
theorem block_shear_norm [Nonempty (K ⊕ I)] (F : Matrix K I ℂ) :
    ‖Matrix.fromBlocks (1 : Matrix K K ℂ) F 0 (1 : Matrix I I ℂ)‖ =
      (Real.sqrt (4+‖F‖^2)+‖F‖)/2 := by
  change ‖shear F‖=g6ShearFactor ‖F‖
  by_cases hF : F=0
  · subst F
    have hid : shear (0 : Matrix K I ℂ) = 1 := by
      simp only [shear,Matrix.fromBlocks_one]
    rw [hid,norm_zero,Matrix.cstar_norm_def,map_one]
    change ‖ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (K ⊕ I))‖=g6ShearFactor 0
    rw [ContinuousLinearMap.norm_id]
    have hsqrt : Real.sqrt (4:ℝ)=2 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    norm_num [g6ShearFactor,hsqrt]
  · apply le_antisymm (shear_norm_le F)
    obtain ⟨v,hv,hFv⟩ := matrix_norm_attained F hF
    let s := ‖F‖
    let c := g6ShearFactor s
    have hs : 0 < s := norm_pos_iff.mpr hF
    have hc : 0 < c := factor_pos s hs.le
    have hrel : c^2-s*c=1 := factor_relation s
    have hsC : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    let u : EuclideanSpace ℂ K := (s:ℂ)⁻¹ • F.toEuclideanLin v
    have hu : ‖u‖=1 := by
      dsimp only [u]
      rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,hFv]
      exact inv_mul_cancel₀ hs.ne'
    have hFu : F.toEuclideanLin v=(s:ℂ) • u := by
      dsimp only [u]
      rw [smul_smul,mul_inv_cancel₀ hsC,one_smul]
    have hsum : u+F.toEuclideanLin ((c:ℂ) • v)=((c^2:ℝ):ℂ) • u := by
      calc
        _ = u+((c:ℂ)*(s:ℂ)) • u := by rw [map_smul,hFu,smul_smul]
        _ = ((1:ℂ)+(c:ℂ)*(s:ℂ)) • u := by rw [add_smul,one_smul]
        _ = ((c^2:ℝ):ℂ) • u := by
          congr 1
          exact_mod_cast (show (1:ℝ)+c*s=c^2 by nlinarith [hrel])
    let z := pack u ((c:ℂ) • v)
    have hzsq : ‖z‖^2=1+c^2 := by
      dsimp only [z]
      rw [pack_norm_sq,hu,norm_smul,hv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
      ring
    have houtSq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := K ⊕ I) (shear F) z‖^2=c^2*(1+c^2) := by
      dsimp only [z]
      rw [shear_image_norm_sq,hsum]
      simp only [norm_smul,hu,hv,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg c),abs_of_pos hc,mul_one]
      ring
    have hzpos : 0 < ‖z‖ := by
      have hn := norm_nonneg z
      nlinarith [sq_nonneg c,hzsq]
    have hout : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := K ⊕ I) (shear F) z‖=c*‖z‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hc.le (norm_nonneg _))).mp
      rw [houtSq,mul_pow,hzsq]
    have hb := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := K ⊕ I) (shear F)).le_opNorm z
    rw [hout,Matrix.l2_opNorm_toEuclideanCLM] at hb
    exact (mul_le_mul_iff_left₀ hzpos).mp hb

end QuantumAlgorithmResearch.DenseHistory
