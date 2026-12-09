import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseFinePrecision
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.HhlAlgorithms.Postselection

set_option autoImplicit false
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical BigOperators Matrix.Norms.L2Operator

-- Independent full expected type: q is fixed while the desired precision controls shots.
example {d : ℕ} (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (δ : ℝ)
    (hc : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖U-ζ•U0‖ ≤ δ)
    (q : ℕ) (hq : 0 < q) (prev tau eta : ℝ)
    (ht : 0 < tau) (hη : 0 < eta) (hη1 : eta < 1)
    (hw : (q:ℝ)*δ^2 ≤ 1/4) (hs : (q:ℝ)*tau ≤ Real.pi/8)
    (hprev : |prev-((B.conjTranspose*(U0.conjTranspose*U)*B) p p *
      star ((B.conjTranspose*(U0.conjTranspose*U)*B) m m)).arg| ≤ Real.pi/(8*(q:ℝ))) :
    let n := fiveFineShots q tau eta
    let z := (B.conjTranspose*(U0.conjTranspose*U)*B) p p *
      star ((B.conjTranspose*(U0.conjTranspose*U)*B) m m)
    (1-2*eta ≤ ∑ omega ∈ Finset.univ.filter (fun omega : FiveFineRecord n =>
      |fiveFineEstimate q prev omega-z.arg| ≤ tau), fiveFineMass B U U0 p m zero hpm q n omega) ∧
    (∀ r : FiveFreshCoins (fun _ : Fin (fiveFineSize n) => q),
      (freshDataQueries (fiveFineProgram B U0 p m zero q n r) : ℝ) ≤
        2*(q:ℝ)+4096*Real.log (2/eta)/((q:ℝ)*tau^2)) :=
  five_fine_precision_success_and_queries B U U0 hB hU hU0 p m zero hpm δ hc
    q hq prev tau eta ht hη hη1 hw hs hprev

-- Highest-power angle at the branch cut, with perturbations of either sign.
example (t : ℝ) (ht : |t| ≤ 1/8192) :
    |nearestPhaseLift (2*Real.pi) 256 (Real.pi/256) (ramseyAtan2 (-3/4) t)-Real.pi/256| ≤
      1/65536 := by
  apply five_final_lift_accuracy 256 (Real.pi/256) (Real.pi/256) (-3/4) t (3/4) (1/65536)
    (by norm_num) (by norm_num) (by nlinarith [Real.pi_gt_three]) (by norm_num)
  · simp only [sub_self, abs_zero]
    positivity
  · have hp : (256:ℝ)*(Real.pi/256) = Real.pi := by ring
    rw [hp, Real.cos_pi]
    norm_num
  · have hp : (256:ℝ)*(Real.pi/256) = Real.pi := by ring
    simpa only [hp, Real.sin_pi, mul_zero, sub_zero,
      show (256:ℝ)*(1/65536)/32 = 1/8192 by norm_num] using ht

private noncomputable def fineFlip : Operator 2 := !![0, 1; 1, 0]
private theorem fineFlip_unitary : fineFlip ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [fineFlip, Matrix.mul_apply, Fin.sum_univ_two]

-- Nonidentity known calibration; the X record is deterministic and Y remains genuinely random.
example : 2*(fiveBasisOutcomeLaw 1 fineFlip fineFlip (Matrix.unitaryGroup _ _).one_mem fineFlip_unitary
    fineFlip_unitary 0 1 0 (by decide) 8 true).prob true-1 = 0 := by
  rw [five_basis_outcome_mean]
  have h : fineFlip.conjTranspose*fineFlip = 1 := Matrix.mem_unitaryGroup_iff'.mp fineFlip_unitary
  simp [h, fivePhaseQuadrature]
example (tau : ℝ) (ht : 0 < tau) (ht1 : tau ≤ 1/100) :
    let n := fiveFineShots 8 tau (1/192)
    (95/96 ≤ ∑ omega ∈ Finset.univ.filter (fun omega : FiveFineRecord n =>
      |fiveFineEstimate 8 0 omega| ≤ tau), fiveFineMass 1 fineFlip fineFlip 0 1 0 (by decide) 8 n omega) ∧
    (∀ r : FiveFreshCoins (fun _ : Fin (fiveFineSize n) => 8),
      (freshDataQueries (fiveFineProgram 1 fineFlip 0 1 0 8 n r) : ℝ) ≤
        2*(8:ℝ)+4096*Real.log (2/(1/192))/((8:ℝ)*tau^2)) := by
  have hf : fineFlip.conjTranspose*fineFlip = 1 := Matrix.mem_unitaryGroup_iff'.mp fineFlip_unitary
  have h := five_fine_precision_success_and_queries 1 fineFlip fineFlip (Matrix.unitaryGroup _ _).one_mem
    fineFlip_unitary fineFlip_unitary 0 1 0 (by decide) 0 ⟨1, by simp, by simp⟩ 8 (by norm_num)
    0 tau (1/192) ht (by norm_num) (by norm_num) (by norm_num)
    (by nlinarith [Real.pi_gt_three]) (by simp [hf]; positivity)
  simpa only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hf,
    Matrix.one_apply_eq, star_one, mul_one, Complex.arg_one, sub_zero, Nat.cast_ofNat,
    show (1-2*(1/192):ℝ)=95/96 by norm_num] using h

example (q : ℕ) : (∑ omega : FiveFineRecord 0,
    fiveFineMass 1 fineFlip fineFlip 0 1 0 (by decide) q 0 omega) = 1 :=
  five_fine_mass_sum 1 fineFlip fineFlip (Matrix.unitaryGroup _ _).one_mem fineFlip_unitary fineFlip_unitary
    0 1 0 (by decide) q 0
example (n : ℕ) (r : FiveFreshCoins (fun _ : Fin (fiveFineSize n) => 0)) :
    freshDataQueries (fiveFineProgram 1 fineFlip 0 1 0 0 n r) = 0 := by
  rw [five_fine_queries]
  omega

example (q : ℕ) (tau eta : ℝ) (hq : 0 < q) (ht : 0 < tau)
    (hη : 0 < eta) (hη1 : eta < 1) :
    0 < fiveFineShots q tau eta ∧
    2*Real.sqrt (Real.log (2/eta)/(2*(fiveFineShots q tau eta : ℝ))) ≤ (q:ℝ)*tau/32 :=
  five_fine_shots_radius q tau eta hq ht hη hη1

#print axioms ramsey_atan2_coordinate_error
#print axioms ramsey_atan2_damped_error
#print axioms five_final_lift_accuracy
#print axioms five_fine_mass_product
#print axioms five_fine_mass_sum
#print axioms five_fine_queries
#print axioms five_fine_unitary
#print axioms five_fine_forward
#print axioms five_fine_coordinates_success
#print axioms five_fine_phase_success_and_queries
#print axioms five_fine_shots_radius
#print axioms five_fine_shots_cost
#print axioms five_fine_precision_success_and_queries
