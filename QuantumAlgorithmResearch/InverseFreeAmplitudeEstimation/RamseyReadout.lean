import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge

/-!
# Full-space Ramsey effects and their actual pure-state Born traces

The Y convention is opposite to the usual Pauli Y in the ordered frame.
The formula applies to arbitrary unnormalized inputs, including all leakage
outside the two known frame vectors. It performs no postselection.
-/

set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped ComplexOrder

noncomputable def ramseyCross {I : Type} (u v : Qatlib.Foundations.PureStateMath.QState I) : Matrix I I ℂ :=
  Matrix.vecMulVec u (star v)
noncomputable def ramseyX {I : Type} (ep em : Qatlib.Foundations.PureStateMath.QState I) : Matrix I I ℂ :=
  ramseyCross ep em + ramseyCross em ep
noncomputable def ramseyY {I : Type} (ep em : Qatlib.Foundations.PureStateMath.QState I) : Matrix I I ℂ :=
  Complex.I • ramseyCross ep em - Complex.I • ramseyCross em ep
noncomputable def ramseyEffect {I : Type} [DecidableEq I]
    (ep em : Qatlib.Foundations.PureStateMath.QState I) (axis outcome : Bool) : Matrix I I ℂ :=
  (1 / 2 : ℂ) • (1 + (if outcome then (1 : ℂ) else -1) •
    (if axis then ramseyY ep em else ramseyX ep em))
noncomputable def ramseyPhaseState {I : Type} (ep em : Qatlib.Foundations.PureStateMath.QState I) (t : ℝ) : Qatlib.Foundations.PureStateMath.QState I :=
  (((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp ((t : ℂ) * Complex.I)) • ep +
    (Real.sqrt 2 : ℂ)⁻¹ • em

private theorem trace_outer_eval
    {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (psi : Qatlib.Foundations.PureStateMath.QState I) :
    Matrix.trace (A * outerProduct psi) = Qatlib.Foundations.PureStateMath.Inner psi (A *ᵥ psi) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, outerProduct, Matrix.of_apply,
    Qatlib.Foundations.PureStateMath.Inner, dotProduct, Matrix.mulVec, Pi.star_apply, starRingEnd_apply]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem cross_mulVec
    {I : Type} [Fintype I] (u v psi : Qatlib.Foundations.PureStateMath.QState I) :
    ramseyCross u v *ᵥ psi = Qatlib.Foundations.PureStateMath.Inner v psi • u := by
  funext i
  change (∑ j, u i * star (v j) * psi j) = (∑ j, star (v j) * psi j) * u i
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem bare_inner_add
    {I : Type} [Fintype I] (x y z : Qatlib.Foundations.PureStateMath.QState I) :
    Qatlib.Foundations.PureStateMath.Inner x (y + z) = Qatlib.Foundations.PureStateMath.Inner x y + Qatlib.Foundations.PureStateMath.Inner x z := by
  simp [Qatlib.Foundations.PureStateMath.Inner, dotProduct, mul_add, Finset.sum_add_distrib]

private theorem bare_inner_sub
    {I : Type} [Fintype I] (x y z : Qatlib.Foundations.PureStateMath.QState I) :
    Qatlib.Foundations.PureStateMath.Inner x (y - z) = Qatlib.Foundations.PureStateMath.Inner x y - Qatlib.Foundations.PureStateMath.Inner x z := by
  simp [Qatlib.Foundations.PureStateMath.Inner, dotProduct, mul_sub, Finset.sum_sub_distrib]

private theorem bare_inner_smul
    {I : Type} [Fintype I] (x y : Qatlib.Foundations.PureStateMath.QState I) (z : ℂ) :
    Qatlib.Foundations.PureStateMath.Inner x (z • y) = z * Qatlib.Foundations.PureStateMath.Inner x y := by
  simp only [Qatlib.Foundations.PureStateMath.Inner, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem bare_inner_neg
    {I : Type} [Fintype I] (x y : Qatlib.Foundations.PureStateMath.QState I) : Qatlib.Foundations.PureStateMath.Inner x (-y) = -Qatlib.Foundations.PureStateMath.Inner x y := by
  simpa using bare_inner_smul x y (-1)

private theorem bare_inner_symm
    {I : Type} [Fintype I] [DecidableEq I] (x y : Qatlib.Foundations.PureStateMath.QState I) :
    Qatlib.Foundations.PureStateMath.Inner x y = star (Qatlib.Foundations.PureStateMath.Inner y x) := by
  rw [← inner_euclidean_fromVec, ← inner_euclidean_fromVec]
  exact (_root_.inner_conj_symm (𝕜 := ℂ) (toEuclidean_fromVec x) (toEuclidean_fromVec y)).symm

private theorem bare_inner_self_mass
    {I : Type} [Fintype I] [DecidableEq I] (psi : Qatlib.Foundations.PureStateMath.QState I) :
    (Qatlib.Foundations.PureStateMath.Inner psi psi).re = Qatlib.Foundations.PureStateMath.MeasureProb psi Finset.univ := by
  rw [inner_self, Complex.re_sum]
  simp [Qatlib.Foundations.PureStateMath.MeasureProb, BornProb, ← Complex.ofReal_pow]

/-- Actual trace formulas for both full-space binary effects, even with leakage. -/
theorem ramsey_effect_born_trace
    {I : Type} [Fintype I] [DecidableEq I] (ep em psi : Qatlib.Foundations.PureStateMath.QState I) (b : Bool) :
    (Matrix.trace (ramseyEffect ep em false b * outerProduct psi)).re =
      Qatlib.Foundations.PureStateMath.MeasureProb psi Finset.univ / 2 +
        (if b then (1 : ℝ) else -1) * (Qatlib.Foundations.PureStateMath.Inner ep psi * star (Qatlib.Foundations.PureStateMath.Inner em psi)).re ∧
    (Matrix.trace (ramseyEffect ep em true b * outerProduct psi)).re =
      Qatlib.Foundations.PureStateMath.MeasureProb psi Finset.univ / 2 +
        (if b then (1 : ℝ) else -1) * (Qatlib.Foundations.PureStateMath.Inner ep psi * star (Qatlib.Foundations.PureStateMath.Inner em psi)).im := by
  have hep := bare_inner_symm psi ep
  have hem := bare_inner_symm psi em
  have hmass := bare_inner_self_mass psi
  cases b <;> constructor <;>
    simp [trace_outer_eval, ramseyEffect, ramseyX, ramseyY, Matrix.smul_mulVec,
      Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec, bare_inner_neg,
      bare_inner_add, bare_inner_sub,
      bare_inner_smul, cross_mulVec, hep, hem, Complex.mul_re, Complex.mul_im,
      Complex.star_def, hmass] <;> ring

private theorem cross_mul
    {I : Type} [Fintype I] (u v w z : Qatlib.Foundations.PureStateMath.QState I) :
    ramseyCross u v * ramseyCross w z = Qatlib.Foundations.PureStateMath.Inner v w • ramseyCross u z := by
  simp only [ramseyCross, Matrix.vecMulVec_mul_vecMulVec, Qatlib.Foundations.PureStateMath.Inner, Matrix.vecMulVec_smul]

private theorem cross_self
    {I : Type} [Fintype I] [DecidableEq I] (v : Qatlib.Foundations.PureStateMath.QState I) :
    ramseyCross v v = outerProduct v := rfl

/-- Both effects are positive and sum to the full identity, including leakage. -/
theorem ramsey_effects_valid
    {I : Type} [Fintype I] [DecidableEq I] (ep em : Qatlib.Foundations.PureStateMath.QState I)
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0)
    (axis : Bool) :
    (∀ b : Bool, (ramseyEffect ep em axis b).PosSemidef) ∧
      (∑ b : Bool, ramseyEffect ep em axis b) = 1 := by
  have hmp : Qatlib.Foundations.PureStateMath.Inner em ep = 0 := by rw [bare_inner_symm, hpm, star_zero]
  have hP := isOrthogonalProjector_outerProduct hp
  have hQ := isOrthogonalProjector_outerProduct hm
  let P := outerProduct ep
  let Q := outerProduct em
  have hPP : P * P = P := hP.1
  have hQQ : Q * Q = Q := hQ.1
  have hPh : P.conjTranspose = P := hP.2
  have hQh : Q.conjTranspose = Q := hQ.2
  have hPQ : P * Q = 0 := by
    change outerProduct ep * outerProduct em = 0
    rw [← cross_self ep, ← cross_self em, cross_mul, hpm, zero_smul]
  have hQP : Q * P = 0 := by
    change outerProduct em * outerProduct ep = 0
    rw [← cross_self em, ← cross_self ep, cross_mul, hmp, zero_smul]
  have hS : (1 - P - Q).PosSemidef := by
    have hs : (1 - P - Q).conjTranspose = 1 - P - Q := by simp [hPh, hQh]
    have hi : (1 - P - Q) * (1 - P - Q) = 1 - P - Q := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, hPP, hQQ, hPQ, hQP]
      abel
    have h := Matrix.posSemidef_conjTranspose_mul_self (1 - P - Q)
    rw [hs, hi] at h
    exact h
  constructor
  · intro b
    let u := if axis then ep - (if b then Complex.I else -Complex.I) • em
      else ep + (if b then (1 : ℂ) else -1) • em
    have he : ramseyEffect ep em axis b =
        (1 / 2 : ℂ) • outerProduct u + (1 / 2 : ℂ) • (1 - P - Q) := by
      ext i j
      cases axis <;> cases b <;>
        simp [ramseyEffect, ramseyX, ramseyY, ramseyCross, P, Q, u, outerProduct,
          Matrix.vecMulVec, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sub, map_mul] <;>
        ring_nf <;> simp [Complex.I_sq]
    rw [he]
    exact ((outerProduct_posSemidef u).smul (by rw [Complex.nonneg_iff]; norm_num : (0 : ℂ) ≤ 1 / 2)).add
      (hS.smul (by rw [Complex.nonneg_iff]; norm_num : (0 : ℂ) ≤ 1 / 2))
  · ext i j
    cases axis <;> simp [ramseyEffect, Matrix.smul_apply, Matrix.add_apply] <;> ring

private theorem bare_inner_add_l
    {I : Type} [Fintype I] [DecidableEq I] (x y z : Qatlib.Foundations.PureStateMath.QState I) :
    Qatlib.Foundations.PureStateMath.Inner (x + y) z = Qatlib.Foundations.PureStateMath.Inner x z + Qatlib.Foundations.PureStateMath.Inner y z := by
  rw [bare_inner_symm, bare_inner_add, star_add, ← bare_inner_symm, ← bare_inner_symm]

private theorem bare_inner_smul_l
    {I : Type} [Fintype I] [DecidableEq I] (x y : Qatlib.Foundations.PureStateMath.QState I) (z : ℂ) :
    Qatlib.Foundations.PureStateMath.Inner (z • x) y = star z * Qatlib.Foundations.PureStateMath.Inner x y := by
  rw [bare_inner_symm, bare_inner_smul, star_mul, ← bare_inner_symm]
  ring

/-- The actual ideal pure-state Born traces have the chosen cosine/sine signs. -/
theorem ramsey_ideal_xy_born
    {I : Type} [Fintype I] [DecidableEq I] (ep em : Qatlib.Foundations.PureStateMath.QState I)
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0)
    (theta : ℝ) (q : ℕ) :
    let psi := ramseyPhaseState ep em ((q : ℝ) * theta)
    Qatlib.Foundations.PureStateMath.Normalized psi ∧ ∀ b : Bool,
      (Matrix.trace (ramseyEffect ep em false b * outerProduct psi)).re =
        (1 + (if b then (1 : ℝ) else -1) * Real.cos ((q : ℝ) * theta)) / 2 ∧
      (Matrix.trace (ramseyEffect ep em true b * outerProduct psi)).re =
        (1 + (if b then (1 : ℝ) else -1) * Real.sin ((q : ℝ) * theta)) / 2 := by
  dsimp only
  let t := (q : ℝ) * theta
  let c : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  let z := Complex.exp ((t : ℂ) * Complex.I)
  have hcstar : star c = c := by simp [c]
  have hc2 : c * c = (1 / 2 : ℂ) := by
    have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    dsimp only [c]
    rw [← mul_inv, ← pow_two, hs]
    norm_num
  have hz : star z * z = 1 := by
    change (starRingEnd ℂ) z * z = 1
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    simp [z, Complex.norm_exp_ofReal_mul_I]
  have hmp : Qatlib.Foundations.PureStateMath.Inner em ep = 0 := by rw [bare_inner_symm, hpm, star_zero]
  have hpp := inner_self_eq_one hp
  have hmm := inner_self_eq_one hm
  have hpe : Qatlib.Foundations.PureStateMath.Inner ep (ramseyPhaseState ep em t) = c * z := by
    simp [ramseyPhaseState, bare_inner_add, bare_inner_smul, hpp, hpm, c, z]
  have hme : Qatlib.Foundations.PureStateMath.Inner em (ramseyPhaseState ep em t) = c := by
    simp [ramseyPhaseState, bare_inner_add, bare_inner_smul, hmm, hmp, c]
  have hn : Qatlib.Foundations.PureStateMath.Normalized (ramseyPhaseState ep em t) := by
    rw [normalized_iff_inner_self]
    change Qatlib.Foundations.PureStateMath.Inner ((c * z) • ep + c • em) (ramseyPhaseState ep em t) = 1
    rw [bare_inner_add_l, bare_inner_smul_l, bare_inner_smul_l, hpe, hme,
      star_mul, hcstar]
    calc
      _ = (c * c) * (star z * z) + c * c := by ring
      _ = 1 := by rw [hc2, hz]; norm_num
  refine ⟨hn, ?_⟩
  intro b
  have hb := ramsey_effect_born_trace ep em (ramseyPhaseState ep em t) b
  have hprod : Qatlib.Foundations.PureStateMath.Inner ep (ramseyPhaseState ep em t) *
      star (Qatlib.Foundations.PureStateMath.Inner em (ramseyPhaseState ep em t)) = z / 2 := by
    rw [hpe, hme, hcstar]
    calc
      _ = c * c * z := by ring
      _ = z / 2 := by rw [hc2]; ring
  rw [hprod, measureProb_univ hn] at hb
  have hzr : z.re = Real.cos t := Complex.exp_ofReal_mul_I_re t
  have hzi : z.im = Real.sin t := Complex.exp_ofReal_mul_I_im t
  cases b <;> simpa [t, Complex.div_re, Complex.div_im, hzr, hzi, add_div, neg_div] using hb

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
