import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseCombined
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.HhlAlgorithms.Postselection

/-! # Unconditional joint phase success for the executed two-stage experiment

The previous estimate is produced from the first part of the same record.
There is no good-previous-estimate premise. Bad records contribute nonnegative
mass and still pay the full finite schedule and fixed-depth fine budget.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- Same-record phase recovery, with both prior and fine failures included. -/
theorem five_combined_phase_success {d : ℕ} (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (delta : ℝ) (hd : delta ≤ 1/32)
    (hc : ∃ zeta : ℂ, ‖zeta‖ = 1 ∧ ‖U-zeta•U0‖ ≤ delta)
    (L : ℕ) (tau eta : ℝ) (ht : 0 < tau) (hη : 0 < eta) (hη2 : eta ≤ 1/2)
    (hw : (2 : ℝ)^L*delta^2 ≤ 1/4) (hs : (2 : ℝ)^L*tau ≤ Real.pi/8) :
    let n := fiveFineShots (2^L) tau eta
    let z := (B.conjTranspose*(U0.conjTranspose*U)*B) p p *
      star ((B.conjTranspose*(U0.conjTranspose*U)*B) m m)
    (23/24)*(1-2*eta) ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : FiveCombinedRecord L n => |fiveCombinedEstimate L omega-z.arg| ≤ tau),
      fiveCombinedMass B U U0 p m zero hpm L n omega := by
  let n := fiveFineShots (2^L) tau eta
  let z := (B.conjTranspose*(U0.conjTranspose*U)*B) p p *
    star ((B.conjTranspose*(U0.conjTranspose*U)*B) m m)
  let a := fiveScheduledMass B U U0 p m zero hpm L
  let b := fiveFineMass B U U0 p m zero hpm (2^L) n
  let good := fun x : RamseyScheduleRecord L =>
    |fiveScheduledEstimate L x-z.arg| ≤ Real.pi/(8*(2 : ℝ)^L)
  let finalGood := fun x : RamseyScheduleRecord L => fun y : FiveFineRecord n =>
    |fiveFineEstimate (2^L) (fiveScheduledEstimate L x) y-z.arg| ≤ tau
  let innerMass := fun x : RamseyScheduleRecord L =>
    ∑ y ∈ Finset.univ.filter (finalGood x), b y
  have ha (x) : 0 ≤ a x := five_fresh_mass_nonneg _ _ _ _ _ _ _ _ _ _
  have hb (y) : 0 ≤ b y := five_fresh_mass_nonneg _ _ _ _ _ _ _ _ _ _
  have hi (x) : 0 ≤ innerMass x := Finset.sum_nonneg (fun y _ => hb y)
  have hprior : 23/24 ≤ ∑ x ∈ Finset.univ.filter good, a x :=
    five_calibrated_phase_success B U U0 hB hU hU0 p m zero hpm delta hd hc L hw
  have hcond (x) (hx : good x) : 1-2*eta ≤ innerMass x := by
    have hw' : ((2^L : ℕ) : ℝ)*delta^2 ≤ 1/4 := by exact_mod_cast hw
    have hs' : ((2^L : ℕ) : ℝ)*tau ≤ Real.pi/8 := by exact_mod_cast hs
    have hx' : |fiveScheduledEstimate L x-z.arg| ≤ Real.pi/(8*((2^L : ℕ) : ℝ)) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hx
    exact (five_fine_precision_success_and_queries B U U0 hB hU hU0 p m zero hpm
      delta hc (2^L) (by positivity) (fiveScheduledEstimate L x) tau eta ht hη
      (by linarith) hw' hs' hx').1
  have he : (∑ omega ∈ Finset.univ.filter
      (fun omega : FiveCombinedRecord L n => |fiveCombinedEstimate L omega-z.arg| ≤ tau),
      fiveCombinedMass B U U0 p m zero hpm L n omega) = ∑ x, a x * innerMass x := by
    simp_rw [five_combined_mass_product B U U0 hB hU hU0 p m zero hpm]
    simp only [Finset.sum_filter, Fintype.sum_prod_type, fiveCombinedEstimate]
    simp only [a, b, innerMass, finalGood, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  change (23/24)*(1-2*eta) ≤ ∑ omega ∈ Finset.univ.filter
    (fun omega : FiveCombinedRecord L n => |fiveCombinedEstimate L omega-z.arg| ≤ tau),
    fiveCombinedMass B U U0 p m zero hpm L n omega
  rw [he]
  calc
    _ ≤ (∑ x ∈ Finset.univ.filter good, a x)*(1-2*eta) :=
      mul_le_mul_of_nonneg_right hprior (by linarith)
    _ = ∑ x ∈ Finset.univ.filter good, a x*(1-2*eta) := Finset.sum_mul _ _ _
    _ ≤ ∑ x ∈ Finset.univ.filter good, a x*innerMass x :=
      Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hcond x (Finset.mem_filter.mp hx).2) (ha x))
    _ ≤ ∑ x, a x*innerMass x := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun x _ _ => mul_nonneg (ha x) (hi x))

/-- The actual joint program pays both batches on every coin record. -/
theorem five_combined_query_bound {d : ℕ} (B U0 : Operator d) (p m zero : Fin d)
    (L : ℕ) (tau eta : ℝ) (ht : 0 < tau) (hη : 0 < eta) (hη1 : eta < 1)
    (r : FiveFreshCoins (fiveCombinedPower L (fiveFineShots (2^L) tau eta))) :
    (freshDataQueries (fiveCombinedProgram B U0 p m zero L (fiveFineShots (2^L) tau eta) r) : ℝ) ≤
      (2*(∑ j ∈ Finset.range (L+1), ramseyShotCount L j*2^j) : ℕ) +
        2*(2 : ℝ)^L + 4096*Real.log (2/eta)/((2 : ℝ)^L*tau^2) := by
  rw [five_combined_queries, Nat.cast_add]
  have hf := five_fine_shots_cost (2^L) tau eta (by positivity) ht hη hη1
  simpa only [Nat.cast_pow, Nat.cast_ofNat, add_assoc, add_comm, add_left_comm] using
    add_le_add_left hf ((2*(∑ j ∈ Finset.range (L+1), ramseyShotCount L j*2^j) : ℕ) : ℝ)

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
