module

public import Qatlib.Concepts.MixedFidelity.FidelityMetric.ChannelHelpers.PureTargetEntrywiseBound
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Secular certificates for the four-rail paid blend

The marked reference comparison has one positive outlier. Averaging
the weights of each payload sign increases the secular expression.
For the one-eighth blend, the weak-payload endpoint gives a sharp
uniform certificate for every nonnegative rail weight table.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget

open Matrix
open Qatlib.Concepts.MixedFidelity.FidelityMetric.PureTargetEntrywiseBound
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open scoped BigOperators ComplexOrder

private theorem secular_tangent (z w m : ℝ) (hz : 0 < z) (hw : 0 ≤ w) (hm : 0 ≤ m) :
    w / (z + w / 2) ≤ m / (z + m / 2) + (z / (z + m / 2) ^ 2) * (w - m) := by
  have hp : 0 < z + w / 2 := by linarith
  have hq : 0 < z + m / 2 := by linarith
  have he :
      (m / (z + m / 2) + (z / (z + m / 2) ^ 2) * (w - m)) - w / (z + w / 2) =
        z * (w - m) ^ 2 / (2 * (z + w / 2) * (z + m / 2) ^ 2) := by
    field_simp [hp.ne', hq.ne'] <;> ring
  apply sub_nonneg.mp
  rw [he]
  exact div_nonneg (mul_nonneg hz.le (sq_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) hp.le) (sq_nonneg _))

/-- At a positive outlier parameter, equalizing the four rail weights
maximizes a single payload's contribution to the secular expression. -/
public theorem four_rail_secular_average
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) (z : ℝ) (hz : 0 < z) :
    let W := ∑ i, w i
    (∑ i, w i / (z + w i / 2)) ≤ W / (z + W / 8) := by
  intro W
  let m := W / 4
  have hW : 0 ≤ W := Finset.sum_nonneg (fun i _ => hw i)
  have hm : 0 ≤ m := div_nonneg hW (by norm_num)
  have hden : z + m / 2 = z + W / 8 := by dsimp [m]; ring
  calc
    _ ≤ ∑ i : Fin 4, (m / (z + m / 2) + (z / (z + m / 2) ^ 2) * (w i - m)) :=
      Finset.sum_le_sum (fun i _ => secular_tangent z (w i) m hz (hw i) hm)
    _ = _ := by
      rw [hden]
      simp only [Fin.sum_univ_four, m, W]
      ring

/-- Every positive secular outlier of a marked four-rail payload
weight table obeys the sharp weak-endpoint weighted bound for the
one-eighth controller. The trace mass and the outlier stay separate. -/
public theorem four_rail_one_eighth_secular_bound
    (b : ℝ) (hb : 1 / 8 ≤ b) (hb' : b ≤ 1 / 4)
    (w v : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hweights : (∑ i, w i) + (∑ i, v i) = 1)
    (z : ℝ) (hz : 0 < z)
    (hsec : (1 - b) * (∑ i, w i / (z + w i / 2)) +
      b * (∑ i, v i / (z + v i / 2)) =
      b + (1 - 2 * b) * (∑ i, w i)) :
    let q := b + (1 - 2 * b) * (∑ i, w i)
    let p := (7 / 8 : ℝ) * q + 1 / 16
    let p₀ := (7 / 8 : ℝ) * b + 1 / 16
    z / (16 * p) ≤ (7 / 8 : ℝ) / (16 * p₀) := by
  intro q p p₀
  let x : ℝ := ∑ i, w i
  have hvsum : (∑ i, v i) = 1 - x := by
    have h : x + (∑ i, v i) = 1 := hweights
    linarith
  have hx : 0 ≤ x := Finset.sum_nonneg (fun i _ => hw i)
  have hx1 : x ≤ 1 := by
    have h : 0 ≤ (∑ i, v i) := Finset.sum_nonneg (fun i _ => hv i)
    linarith
  have hq : b ≤ q := by
    change b ≤ b + (1 - 2 * b) * x
    have h := mul_nonneg (show 0 ≤ 1 - 2 * b by linarith) hx
    linarith
  have hqpos : 0 < q := by linarith
  have hden₀ : 0 < z + x / 8 := by linarith
  have hden₁ : 0 < z + (1 - x) / 8 := by linarith
  have hvbound := four_rail_secular_average v hv z hz
  change (∑ i, v i / (z + v i / 2)) ≤ (∑ i, v i) / (z + (∑ i, v i) / 8) at hvbound
  rw [hvsum] at hvbound
  have hj : q ≤ (1 - b) * x / (z + x / 8) + b * (1 - x) / (z + (1 - x) / 8) := by
    change (1 - b) * (∑ i, w i / (z + w i / 2)) +
      b * (∑ i, v i / (z + v i / 2)) = q at hsec
    rw [← hsec, mul_div_assoc, mul_div_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (four_rail_secular_average w hw z hz)
      (by linarith)) (mul_le_mul_of_nonneg_left hvbound (by linarith))
  have hprod : q * (z + x / 8) * (z + (1 - x) / 8) ≤
      (1 - b) * x * (z + (1 - x) / 8) + b * (1 - x) * (z + x / 8) := by
    calc
      _ ≤ ((1 - b) * x / (z + x / 8) + b * (1 - x) / (z + (1 - x) / 8)) *
          (z + x / 8) * (z + (1 - x) / 8) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj hden₀.le) hden₁.le
      _ = _ := by field_simp [hden₀.ne', hden₁.ne'] <;> ring
  have hshape :
      q * (z + x / 8) * (z + (1 - x) / 8) -
        ((1 - b) * x * (z + (1 - x) / 8) + b * (1 - x) * (z + x / 8)) =
      (q * (64 * z ^ 2 - 56 * z) - x * (1 - x) * (8 - q)) / 64 := by
    dsimp [q, x]
    ring
  have hquad : 64 * z ^ 2 - 56 * z ≤ x * (1 - x) * (8 / q - 1) := by
    have hh := sub_nonpos.mpr hprod
    rw [hshape] at hh
    apply (mul_le_mul_iff_right₀ hqpos).mp
    have he : q * (x * (1 - x) * (8 / q - 1)) = x * (1 - x) * (8 - q) := by
      field_simp [hqpos.ne'] <;> ring
    rw [he]
    linarith only [hh]
  have hratio : 8 / q - 1 ≤ (63 : ℝ) := by
    have h : 8 / q ≤ (64 : ℝ) := (div_le_iff₀ hqpos).mpr (by linarith)
    linarith
  have hup : x * (1 - x) * (8 / q - 1) ≤ (63 : ℝ) * x := by
    calc
      _ ≤ x * (1 - x) * 63 :=
        mul_le_mul_of_nonneg_left hratio (mul_nonneg hx (sub_nonneg.mpr hx1))
      _ ≤ _ := by nlinarith only [sq_nonneg x]
  have hzbound : z ≤ 7 / 8 + (9 / 8 : ℝ) * x := by
    nlinarith only [hquad.trans hup, sq_nonneg (z - 7 / 8)]
  have hp₀ : 0 < p₀ := by dsimp [p₀]; linarith
  have hp : 0 < p := by dsimp [p]; linarith
  have hslope : (9 / 8 : ℝ) * p₀ ≤ (49 / 64 : ℝ) * (1 - 2 * b) := by
    dsimp [p₀]
    linarith only [hb']
  have hweighted : z * p₀ ≤ (7 / 8 : ℝ) * p := by
    calc
      _ ≤ (7 / 8 + (9 / 8 : ℝ) * x) * p₀ := mul_le_mul_of_nonneg_right hzbound hp₀.le
      _ = (7 / 8 : ℝ) * p₀ + x * ((9 / 8 : ℝ) * p₀) := by ring
      _ ≤ (7 / 8 : ℝ) * p₀ + x * ((49 / 64 : ℝ) * (1 - 2 * b)) :=
        by
          have h := mul_le_mul_of_nonneg_left hslope hx
          linarith only [h]
      _ = _ := by dsimp [p, p₀, q, x]; ring
  apply (div_le_div_iff₀ (mul_pos (by norm_num) hp) (mul_pos (by norm_num) hp₀)).mpr
  nlinarith only [hweighted]

/-- The uniform weak table has an explicit secular outlier at seven
eighths, the equality case of the one-eighth bound. -/
public theorem four_rail_uniform_weak_secular (b : ℝ) :
    (1 - b) * (∑ _ : Fin 4, (0 : ℝ) / ((7 / 8 : ℝ) + 0 / 2)) +
      b * (∑ _ : Fin 4, (1 / 4 : ℝ) / ((7 / 8 : ℝ) + (1 / 4 : ℝ) / 2)) = b := by
  norm_num [Fin.sum_univ_four] <;> ring

private theorem positive_rank_one_outlier {ι : Type*} [Fintype ι]
    (v x : ι → ℂ) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (z : ℝ) (hz : 0 < z) (hx : x ≠ 0)
    (heig : ∀ i, v i * (∑ j, star (v j) * x j) - (d i : ℂ) * x i = (z : ℂ) * x i) :
    (∑ i, Complex.normSq (v i) / (z + d i)) = 1 := by
  let c : ℂ := ∑ i, star (v i) * x i
  have hden (i : ι) : ((z + d i : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg hz (hd i)).ne'
  have hMul (i : ι) : x i * ((z + d i : ℝ) : ℂ) = v i * c := by
    have h : v i * c - (d i : ℂ) * x i = (z : ℂ) * x i := heig i
    push_cast
    linear_combination -h
  have hc : c ≠ 0 := by
    intro hc
    apply hx
    funext i
    have h := hMul i
    rw [hc, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (hden i)
  have hcoord (i : ι) : x i = v i * c / ((z + d i : ℝ) : ℂ) :=
    (eq_div_iff (hden i)).2 (hMul i)
  have hsum :
      c = ((↑(∑ i, Complex.normSq (v i) / (z + d i)) : ℂ)) * c := by
    calc
      _ = ∑ i, star (v i) * x i := rfl
      _ = ∑ i, ((↑(Complex.normSq (v i) / (z + d i)) : ℂ) * c) := by
        apply Finset.sum_congr rfl
        intro i _
        have hm : star (v i) * v i = (Complex.normSq (v i) : ℂ) := by
          rw [mul_comm]
          simpa only [starRingEnd_apply] using Complex.mul_conj (v i)
        rw [hcoord i, Complex.ofReal_div]
        calc
          _ = (star (v i) * v i) / ((z + d i : ℝ) : ℂ) * c := by ring
          _ = _ := by rw [hm]
      _ = _ := by rw [Complex.ofReal_sum, Finset.sum_mul]
  have hCancel : (1 : ℂ) = (↑(∑ i, Complex.normSq (v i) / (z + d i)) : ℂ) :=
    mul_right_cancel₀ hc (by simpa only [one_mul] using hsum)
  have hRe := congrArg Complex.re hCancel.symm
  simpa only [Complex.ofReal_re, Complex.one_re] using hRe

/-- The marked comparison restricts its positive eigenvector to the
target coordinates. A rank-one outer product on those coordinates is
compared with the diagonal returned state. -/
@[expose] public noncomputable def fourRailMarkedDifference
    (w v : Fin 4 → ℝ) (u f : Fin 4 → ℂ) :
    Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ :=
  Matrix.vecMulVec (Sum.elim u f) (star (Sum.elim u f)) -
    Matrix.diagonal (fun i => ((Sum.elim (fun j => w j / 2) (fun j => v j / 2) i : ℝ) : ℂ))

/-- A nonzero positive eigenvector of the actual marked block
difference supplies the secular certificate from its payload masses. -/
public theorem four_rail_marked_outlier_secular
    (b q : ℝ) (hq : 0 < q) (w v : Fin 4 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (u f : Fin 4 → ℂ)
    (hu : ∀ i, Complex.normSq (u i) = (1 - b) * w i / q)
    (hf : ∀ i, Complex.normSq (f i) = b * v i / q)
    (x : Fin 4 ⊕ Fin 4 → ℂ) (hx : x ≠ 0) (z : ℝ) (hz : 0 < z)
    (heig : fourRailMarkedDifference w v u f *ᵥ x = (z : ℂ) • x) :
    (1 - b) * (∑ i, w i / (z + w i / 2)) +
      b * (∑ i, v i / (z + v i / 2)) = q := by
  let ψ := Sum.elim u f
  let d : Fin 4 ⊕ Fin 4 → ℝ := Sum.elim (fun j => w j / 2) (fun j => v j / 2)
  have hd (i : Fin 4 ⊕ Fin 4) : 0 ≤ d i := by
    cases i with
    | inl j => exact div_nonneg (hw j) (by norm_num)
    | inr j => exact div_nonneg (hv j) (by norm_num)
  change (Matrix.vecMulVec ψ (star ψ) - Matrix.diagonal (fun i => (d i : ℂ))) *ᵥ x =
    (z : ℂ) • x at heig
  rw [Matrix.sub_mulVec] at heig
  have hrows (i : Fin 4 ⊕ Fin 4) :
      ψ i * (∑ j, star (ψ j) * x j) - (d i : ℂ) * x i = (z : ℂ) * x i := by
    have hrow : (Matrix.vecMulVec ψ (star ψ) *ᵥ x) i =
        ψ i * (∑ j, star (ψ j) * x j) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
        Finset.mul_sum, mul_assoc]
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, hrow]
      using congrFun heig i
  have h := positive_rank_one_outlier ψ x d hd z hz hx hrows
  simp only [Fintype.sum_sum_type, ψ, d, Sum.elim_inl, Sum.elim_inr, hu, hf] at h
  have h₀ (i : Fin 4) :
      ((1 - b) * w i / q) / (z + w i / 2) = ((1 - b) / q) * (w i / (z + w i / 2)) := by ring
  have h₁ (i : Fin 4) :
      (b * v i / q) / (z + v i / 2) = (b / q) * (v i / (z + v i / 2)) := by ring
  simp only [h₀, h₁, ← Finset.mul_sum] at h
  calc
    _ = q * (((1 - b) / q) * (∑ i, w i / (z + w i / 2)) +
          (b / q) * (∑ i, v i / (z + v i / 2))) := by
      simp only [mul_add, ← mul_assoc, mul_div_cancel₀ _ hq.ne']
    _ = q := by rw [h, mul_one]

/-- The full trace-zero difference of a pure target and a diagonal
return has a positive half trace norm certified by the rank-one secular
equation. A populated coordinate outside the target support certifies
that the two states differ. -/
public theorem half_trace_norm_pure_minus_diagonal_secular {I : Type}
    [Fintype I] [DecidableEq I] (ψ : I → ℂ) (d : I → ℝ)
    (hψ : Matrix.trace (outerProduct ψ) = 1)
    (hd : ∀ i, 0 ≤ d i) (hdt : (∑ i, d i) = 1)
    (i₀ : I) (ht : ψ i₀ = 0) (hret : 0 < d i₀) :
    let E := outerProduct ψ - Matrix.diagonal (fun i => (d i : ℂ))
    let z := E.traceNorm / 2
    0 < z ∧ (∑ i, Complex.normSq (ψ i) / (z + d i)) = 1 := by
  intro E z
  let D := Matrix.diagonal (fun i => (d i : ℂ))
  have hD : D.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr (fun i => RCLike.ofReal_nonneg.mpr (hd i))
  have hE : E.IsHermitian := (BornBridge.outerProduct_isHermitian ψ).sub hD.isHermitian
  have hDtrace : D.trace = 1 := by
    rw [show D = Matrix.diagonal (fun i => (d i : ℂ)) from rfl,
      Matrix.trace_diagonal, ← Complex.ofReal_sum, hdt, Complex.ofReal_one]
  have hTrace : E.trace = 0 := by
    change Matrix.trace (outerProduct ψ - D) = 0
    rw [Matrix.trace_sub, hψ, hDtrace, sub_self]
  have hNonzero : E ≠ 0 := by
    intro h0
    have h := congrArg (fun M : Matrix I I ℂ => M i₀ i₀) h0
    change (outerProduct ψ - D) i₀ i₀ = 0 at h
    have hdiag : D i₀ i₀ = (d i₀ : ℂ) := Matrix.diagonal_apply_eq _ _
    rw [Matrix.sub_apply, outerProduct_apply, ht, zero_mul, hdiag, zero_sub] at h
    exact hret.ne' (Complex.ofReal_eq_zero.mp (neg_eq_zero.mp h))
  rcases halfTraceNorm_eq_positive_eigenvalue_or_zero E hE hTrace
    (pureTarget_sub_positive_eigenvalue_unique ψ D hD hE) with hz | ⟨k, hk, heq⟩
  · exact (hNonzero ((Matrix.traceNorm_zero_iff E).mp (by linarith))).elim
  · let x : I → ℂ := ⇑(hE.eigenvectorBasis k)
    have hx : x ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hE.eigenvectorBasis.orthonormal.ne_zero k)
    have hzval : z = hE.eigenvalues k := heq
    have hz' : 0 < z := by rw [hzval]; exact hk
    have heig : E *ᵥ x = (z : ℂ) • x := by
      rw [hzval]
      exact hE.mulVec_eigenvectorBasis k
    change (outerProduct ψ - D) *ᵥ x = (z : ℂ) • x at heig
    rw [Matrix.sub_mulVec, outerProduct_mulVec] at heig
    have hrows (i : I) :
        ψ i * (∑ j, star (ψ j) * x j) - (d i : ℂ) * x i = (z : ℂ) * x i := by
      have hinner : Inner ψ x = ∑ j, star (ψ j) * x j := rfl
      calc
        _ = (Inner ψ x) * ψ i - (d i : ℂ) * x i := by rw [hinner, mul_comm (ψ i)]
        _ = _ := by
          simpa only [D, Matrix.mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            using congrFun heig i
    exact ⟨hz', positive_rank_one_outlier ψ x d hd z hz' hx hrows⟩

end QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
