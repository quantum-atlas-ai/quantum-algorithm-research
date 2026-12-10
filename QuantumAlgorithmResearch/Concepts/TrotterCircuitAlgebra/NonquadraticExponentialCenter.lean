module

public import Qatlib.Concepts.TrotterFormula.GeneralOrder.TrotterCommutatorDuhamel

@[expose] public section
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace TrotterNonquadraticResearch
open Matrix Set MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator ContDiff Topology

private theorem norm_unit_sandwich_le {I : Type} [Fintype I] [DecidableEq I]
    (A B S : Matrix I I ℂ) (hA : ‖A‖ ≤ 1) (hS : ‖S‖ ≤ 1) : ‖A*(B*S)‖ ≤ ‖B‖ := by
  calc
    _ ≤ ‖A‖*(‖B‖*‖S‖) := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1*(‖B‖*1) := by gcongr
    _ = _ := by ring

/-- An actual-word comparison with its exponential leading center. The only
approximation input concerns the actual interaction-picture generator on
the signed time interval; all norm transport factors are unitary. -/
theorem word_exponential_center_comparison {I : Type} [Fintype I] [DecidableEq I]
    (xs : List (Matrix I I ℂ)) (H D : Matrix I I ℂ) (p : ℕ) (C t : ℝ)
    (hxs : ∀ X ∈ xs, Xᴴ = -X) (hH : Hᴴ = -H) (hD : Dᴴ = -D) (hC : 0 ≤ C)
    (happrox : ∀ u ∈ uIcc 0 t,
      ‖NormedSpace.exp ((-u) • H)*(pfLeftGenerator xs u-H)*NormedSpace.exp (u • H)-
        u^p • ((((p+1 : ℕ) : ℝ)) • D)‖ ≤ C*|u|^(p+1)) :
    ‖NormedSpace.exp ((-t) • H)*suzukiExponentialWord xs t-
      NormedSpace.exp ((t^(p+1)) • D)‖ ≤ C*|t|^(p+2)/((p+2 : ℕ) : ℝ) := by
  letI : NormedAlgebra ℚ (Matrix I I ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  let d : ℝ := ((p+1 : ℕ) : ℝ)
  let P := fun u : ℝ => NormedSpace.exp ((-u) • H)*suzukiExponentialWord xs u
  let G := fun u : ℝ =>
    NormedSpace.exp ((-u) • H)*(pfLeftGenerator xs u-H)*NormedSpace.exp (u • H)
  let E := fun u : ℝ => NormedSpace.exp ((-(u^(p+1))) • D)
  let F := fun u : ℝ => E u*P u
  have hHcancel (u : ℝ) :
      NormedSpace.exp (u • H)*NormedSpace.exp ((-u) • H)=1 := by
    rw [neg_smul, ← NormedSpace.exp_add_of_commute ((Commute.refl (u • H)).neg_right),
      add_neg_cancel, NormedSpace.exp_zero]
  have hP (u : ℝ) : HasDerivAt P (G u*P u) u := by
    have he : HasDerivAt (fun v : ℝ => NormedSpace.exp ((-v) • H))
        (-(NormedSpace.exp ((-u) • H)*H)) u := by
      simpa only [Function.comp_def, neg_one_smul] using!
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) H (-u)).scomp u (hasDerivAt_id u).neg
    have hd := he.mul (pf_word_hasDerivAt_left_generator xs u)
    have ha : -(NormedSpace.exp ((-u) • H)*H)*suzukiExponentialWord xs u+
        NormedSpace.exp ((-u) • H)*(pfLeftGenerator xs u*suzukiExponentialWord xs u) =
        G u*P u := by
      try dsimp only [G,P]
      rw [show (NormedSpace.exp ((-u) • H)*(pfLeftGenerator xs u-H)*
          NormedSpace.exp (u • H))*(NormedSpace.exp ((-u) • H)*suzukiExponentialWord xs u) =
          NormedSpace.exp ((-u) • H)*(pfLeftGenerator xs u-H)*
          (NormedSpace.exp (u • H)*NormedSpace.exp ((-u) • H))*suzukiExponentialWord xs u by
            simp only [mul_assoc]]
      rw [hHcancel]
      noncomm_ring
    rw [ha] at hd
    exact hd
  have hq (u : ℝ) : HasDerivAt (fun v : ℝ => -(v^(p+1))) (-(d*u^p)) u := by
    simpa only [Pi.neg_apply, d, Nat.add_sub_cancel] using! (hasDerivAt_pow (p+1) u).neg
  have hE (u : ℝ) : HasDerivAt E ((-(d*u^p)) • (E u*D)) u := by
    simpa only [E, Function.comp_def] using!
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) D (-(u^(p+1)))).scomp u (hq u)
  let f := fun u : ℝ => E u*((G u-u^p • (d • D))*P u)
  have hF (u : ℝ) : HasDerivAt F (f u) u := by
    have hd := (hE u).mul (hP u)
    have ha : ((-(d*u^p)) • (E u*D))*P u+E u*(G u*P u)=f u := by
      try dsimp only [f]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_smul,
        neg_smul, neg_mul]
      rw [mul_comm d (u^p)]
      simp only [mul_assoc]
      abel
    rw [ha] at hd
    exact hd
  have hEH : Continuous (fun u : ℝ => NormedSpace.exp ((-u) • H)) :=
    (trotter_exp_contDiff H).continuous.comp continuous_neg
  have hPc : Continuous P := hEH.mul (general_trotter_word_contDiff xs).continuous
  have hGc : Continuous G :=
    (hEH.mul ((pfLeftGenerator_contDiff xs).continuous.sub continuous_const)).mul
      (trotter_exp_contDiff H).continuous
  have hEc : Continuous E :=
    (trotter_exp_contDiff D).continuous.comp (continuous_id.pow (p+1)).neg
  have hf : Continuous f :=
    hEc.mul ((hGc.sub ((continuous_id.pow p).smul continuous_const)).mul hPc)
  have h0 : F 0 = 1 := by simp [F,E,P,suzukiExponentialWord]
  have hFTC : F t-1 = ∫ u in 0..t, f u := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF u)
      (hf.intervalIntegrable 0 t)
    rw [h0] at h
    exact h.symm
  have hnorm (u : ℝ) : ‖f u‖ ≤ ‖G u-u^p • (d • D)‖ := by
    have hnE : ‖E u‖ ≤ 1 :=
      l2_norm_unitary_le_one (general_trotter_exp_unitary D (-(u^(p+1))) hD)
    have hnP : ‖P u‖ ≤ 1 := l2_norm_unitary_le_one
      ((Matrix.unitaryGroup I ℂ).mul_mem
        (general_trotter_exp_unitary H (-u) hH) (pf_word_unitary xs u hxs))
    exact norm_unit_sandwich_le _ _ _ hnE hnP
  have hbound : ‖F t-1‖ ≤ C*|t|^(p+2)/((p+2 : ℕ) : ℝ) := by
    rw [hFTC]
    have h := pf_norm_integral_power_bound f t C (p+1) hC
      (fun u hu => (hnorm u).trans (happrox u hu))
    simpa only [Nat.add_assoc] using! h
  let K := NormedSpace.exp ((t^(p+1)) • D)
  have hcancel : K*E t = 1 := by
    try dsimp only [K,E]
    rw [neg_smul, ← NormedSpace.exp_add_of_commute
      ((Commute.refl ((t^(p+1)) • D)).neg_right), add_neg_cancel, NormedSpace.exp_zero]
  have he : P t-K = K*(F t-1) := by
    try dsimp only [F]
    rw [mul_sub, mul_one, ← mul_assoc, hcancel, one_mul]
  have hnK : ‖K‖ ≤ 1 :=
    l2_norm_unitary_le_one (general_trotter_exp_unitary D (t^(p+1)) hD)
  change ‖P t-K‖ ≤ _
  rw [he]
  calc
    _ ≤ ‖K‖*‖F t-1‖ := norm_mul_le _ _
    _ ≤ 1*‖F t-1‖ := mul_le_mul_of_nonneg_right hnK (norm_nonneg _)
    _ = ‖F t-1‖ := one_mul _
    _ ≤ _ := hbound

#print axioms word_exponential_center_comparison
end TrotterNonquadraticResearch
