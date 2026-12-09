import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseFineAngle
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.AmplitudeCore.InvFreeSampling.BernoulliTail
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.SketchArith.SketchBuild
open Qatlib.Concepts.AmplitudeCore.InvFreeSampling
open Qatlib.Concepts.HhlAlgorithms.Postselection

/-! # Actual fixed-depth fine readout

Both axes are executed on fresh registers against the same ordinary oracle.
A previous classical phase estimate is used only after these measurements.
No radius is supplied to the decoder, and all records have the same finite cap.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
variable {d : ℕ}

abbrev FiveFineRecord (n : ℕ) := Bool → Fin n → Bool
noncomputable def fiveFineSize (n : ℕ) : ℕ := Fintype.card (Bool × Fin n)
noncomputable def fiveFineIndex (n : ℕ) : (Bool × Fin n) ≃ Fin (fiveFineSize n) := Fintype.equivFin _
noncomputable def fiveFineAxis (n : ℕ) (i : Fin (fiveFineSize n)) : Bool :=
  ((fiveFineIndex n).symm i).1
noncomputable def fiveFineRecordsEquiv (n : ℕ) : FiveFineRecord n ≃ (Fin (fiveFineSize n) → Bool) where
  toFun omega i := omega ((fiveFineIndex n).symm i).1 ((fiveFineIndex n).symm i).2
  invFun omega b k := omega (fiveFineIndex n (b,k))
  left_inv omega := by funext b k; simp
  right_inv omega := by funext i; simp

noncomputable def fiveFineProgram (B U0 : Operator d) (p m zero : Fin d) (q n : ℕ)
    (r : FiveFreshCoins (fun _ : Fin (fiveFineSize n) => q)) :=
  fiveFreshProgram (fun _ => B) U0 p m zero (fun _ : Fin (fiveFineSize n) => q) r

/-- The mass comes from the whole fresh-register Born experiment before factorization. -/
noncomputable def fiveFineMass (B U U0 : Operator d) (p m zero : Fin d) (hpm : p ≠ m)
    (q n : ℕ) (omega : FiveFineRecord n) : ℝ :=
  fiveFreshMass (fun _ => B) U U0 p m zero hpm (fun _ : Fin (fiveFineSize n) => q)
    (fiveFineAxis n) (fiveFineRecordsEquiv n omega)

/-- All coin paths pay every highest-power shot, including every failed readout. -/
theorem five_fine_queries (B U0 : Operator d) (p m zero : Fin d) (q n : ℕ)
    (r : FiveFreshCoins (fun _ : Fin (fiveFineSize n) => q)) :
    freshDataQueries (fiveFineProgram B U0 p m zero q n r) = 2*n*q := by
  rw [fiveFineProgram, (five_fresh_program_counts _ _ _ _ _ _ _).1]
  simp [fiveFineSize, Fintype.card_prod]

theorem five_fine_mass_product (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (q n : ℕ) (omega : FiveFineRecord n) :
    fiveFineMass B U U0 p m zero hpm q n omega =
      ∏ b, (fiveBasisOutcomeLaw B U U0 hB hU hU0 p m zero hpm q b).probOf (omega b) := by
  rw [fiveFineMass, five_fresh_mass_law (fun _ => B) U U0 (fun _ => hB) hU hU0]
  change (∏ i, (fiveBasisOutcomeLaw B U U0 hB hU hU0 p m zero hpm q
    ((fiveFineIndex n).symm i).1).prob
    (omega ((fiveFineIndex n).symm i).1 ((fiveFineIndex n).symm i).2)) = _
  rw [(fiveFineIndex n).symm.prod_comp (fun t =>
    (fiveBasisOutcomeLaw B U U0 hB hU hU0 p m zero hpm q t.1).prob (omega t.1 t.2)),
    Fintype.prod_prod_type]
  rfl

theorem five_fine_mass_sum (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (q n : ℕ) :
    (∑ omega, fiveFineMass B U U0 p m zero hpm q n omega) = 1 := by
  simp_rw [five_fine_mass_product B U U0 hB hU hU0 p m zero hpm]
  rw [← Fintype.prod_sum]
  simp only [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.sum_probOf, Finset.prod_const_one]

theorem five_fine_forward (B U0 : Operator d) (p m zero : Fin d) (q n : ℕ)
    (r : FiveFreshCoins (fun _ : Fin (fiveFineSize n) => q)) :
    ∀ s ∈ fiveFineProgram B U0 p m zero q n r,
      s.source = .dataForward ∨ ∃ V, s.source = .gate V :=
  five_fresh_program_forward _ _ _ _ _ _ r

theorem five_fine_unitary (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (q n : ℕ)
    (r : FiveFreshCoins (fun _ : Fin (fiveFineSize n) => q)) :
    evaluateFresh U 1 (fiveFineProgram B U0 p m zero q n r) ∈
      Matrix.unitaryGroup (FreshRegister (Fin d) (fiveFineSize n)) ℂ :=
  five_fresh_program_unitary _ _ _ (fun _ => hB) hU hU0 p m zero hpm _ r

/-- Any prescribed finite shot count meeting Hoeffding's radius gives this event. -/
theorem five_binary_shots_success (p : FinDist Bool) (n : ℕ) (eta e : ℝ)
    (hn : 0 < n) (he : 0 < e) (hη : 0 < eta) (hη1 : eta < 1)
    (hrad : 2*Real.sqrt (Real.log (2/eta)/(2*(n:ℝ))) ≤ e) :
    1-eta ≤ p.probEvent (fun omega : Fin n → Bool =>
      |fiveEmpiricalMean omega-(2*p.prob true-1)| < e) := by
  let good := fun omega : Fin n → Bool => |fiveEmpiricalMean omega-(2*p.prob true-1)| < e
  have ht := finite_iid_bounded_average_tail p (fun b => if b then (1:ℝ) else 0)
    n 1 eta hn (by norm_num) hη hη1 (by intro b; cases b <;> norm_num)
  have hm : p.expect (fun b => if b then (1:ℝ) else 0) = p.prob true := by simp [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.expect]
  simp only [one_pow, one_mul, hm] at ht
  have hb : p.probEvent (fun omega => ¬good omega) ≤ eta := by
    apply le_trans ?_ ht
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro omega ho
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hh : e ≤ |fiveEmpiricalMean omega-(2*p.prob true-1)| :=
        le_of_not_gt (Finset.mem_filter.mp ho).2
      have heq : |fiveEmpiricalMean omega-(2*p.prob true-1)| =
          2*|Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg (fun b => if b then (1:ℝ) else 0) omega-p.prob true| := by
        change |2*Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg (fun b => if b then (1:ℝ) else 0) omega-1-
          (2*p.prob true-1)| = _
        rw [show 2*Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg (fun b => if b then (1:ℝ) else 0) omega-1-
          (2*p.prob true-1) = 2*(Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg (fun b => if b then (1:ℝ) else 0) omega-p.prob true) by ring,
          abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
      rw [heq] at hh
      linarith
    · intro omega _ _
      exact Finset.prod_nonneg (fun i _ => p.nonneg (omega i))
  have hcomp := Qatlib.Concepts.AmplitudeCore.InvFreeSampling.probEvent_compl p good
  change 1-eta ≤ p.probEvent good
  linarith

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- The two actual highest-power axes simultaneously attain the specified precision. -/
theorem five_fine_coordinates_success {d : ℕ} (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (q n : ℕ) (eta e : ℝ)
    (hn : 0 < n) (he : 0 < e) (hη : 0 < eta) (hη1 : eta < 1)
    (hrad : 2*Real.sqrt (Real.log (2/eta)/(2*(n:ℝ))) ≤ e) :
    let z := (B.conjTranspose*(U0.conjTranspose*U)*B) p p *
      star ((B.conjTranspose*(U0.conjTranspose*U)*B) m m)
    1-2*eta ≤ ∑ omega ∈ Finset.univ.filter (fun omega : FiveFineRecord n =>
      ∀ b, |fiveEmpiricalMean (omega b)-fivePhaseQuadrature b (z^q)| < e),
      fiveFineMass B U U0 p m zero hpm q n omega := by
  let laws := fun b => fiveBasisOutcomeLaw B U U0 hB hU hU0 p m zero hpm q b
  let good := fun b => fun omega : Fin n → Bool =>
    |fiveEmpiricalMean omega-(2*(laws b).prob true-1)| < e
  have hf : (∑ omega ∈ Finset.univ.filter (fun omega : FiveFineRecord n => ∀ b, good b (omega b)),
      fiveFineMass B U U0 p m zero hpm q n omega) = ∏ b, (laws b).probEvent (good b) := by
    simp_rw [five_fine_mass_product B U U0 hB hU hU0 p m zero hpm]
    simp only [Finset.sum_filter]
    change (∑ omega : FiveFineRecord n, if ∀ b, good b (omega b) then
      ∏ b, (laws b).probOf (omega b) else 0) = _
    rw [show (∑ omega : FiveFineRecord n, if ∀ b, good b (omega b) then
      ∏ b, (laws b).probOf (omega b) else 0) =
        ∑ omega : FiveFineRecord n, ∏ b, if good b (omega b) then (laws b).probOf (omega b) else 0 by
      apply Finset.sum_congr rfl
      intro omega _
      by_cases hg : ∀ b, good b (omega b)
      · simp [hg]
      · rw [if_neg hg]
        symm
        obtain ⟨b, hb⟩ := not_forall.mp hg
        exact Finset.prod_eq_zero (Finset.mem_univ b) (if_neg hb)]
    simp only [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.probEvent, Finset.sum_filter]
    exact (Fintype.prod_sum (fun (b : Bool) (omega : Fin n → Bool) =>
      if good b omega then (laws b).probOf omega else 0)).symm
  have hb (b : Bool) : 1-eta ≤ (laws b).probEvent (good b) :=
    five_binary_shots_success (laws b) n eta e hn he hη hη1 hrad
  have hp : (1-eta)^2 ≤ ∏ b, (laws b).probEvent (good b) := by
    calc
      _ = ∏ _b : Bool, (1-eta) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by linarith) (fun b _ => hb b)
  have ht : 1-2*eta ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : FiveFineRecord n => ∀ b, good b (omega b)),
      fiveFineMass B U U0 p m zero hpm q n omega := by
    rw [hf]
    nlinarith [sq_nonneg eta]
  simpa only [good, laws, five_basis_outcome_mean] using ht

/-- A total report computed from observed fine bits and a previous classical estimate. -/
noncomputable def fiveFineEstimate {n : ℕ} (q : ℕ) (prev : ℝ) (omega : FiveFineRecord n) : ℝ :=
  nearestPhaseLift (2*Real.pi) (q:ℝ) prev
    (ramseyAtan2 (fiveEmpiricalMean (omega false)) (fiveEmpiricalMean (omega true)))

/-- Conditional highest-power refinement: all hypotheses about prev are correctness
conditions, not data or oracle inputs. The same actual fine record pays 2*n*q queries. -/
theorem five_fine_phase_success_and_queries {d : ℕ} (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (δ : ℝ)
    (hc : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖U-ζ•U0‖ ≤ δ)
    (q n : ℕ) (hq : 0 < q) (hn : 0 < n) (prev tau eta : ℝ)
    (ht : 0 < tau) (hη : 0 < eta) (hη1 : eta < 1)
    (hw : (q:ℝ)*δ^2 ≤ 1/4) (hs : (q:ℝ)*tau ≤ Real.pi/8)
    (hprev : |prev-((B.conjTranspose*(U0.conjTranspose*U)*B) p p *
      star ((B.conjTranspose*(U0.conjTranspose*U)*B) m m)).arg| ≤ Real.pi/(8*(q:ℝ)))
    (hrad : 2*Real.sqrt (Real.log (2/eta)/(2*(n:ℝ))) ≤ (q:ℝ)*tau/32) :
    let z := (B.conjTranspose*(U0.conjTranspose*U)*B) p p *
      star ((B.conjTranspose*(U0.conjTranspose*U)*B) m m)
    (1-2*eta ≤ ∑ omega ∈ Finset.univ.filter (fun omega : FiveFineRecord n =>
      |fiveFineEstimate q prev omega-z.arg| ≤ tau), fiveFineMass B U U0 p m zero hpm q n omega) ∧
    (∀ r : FiveFreshCoins (fun _ : Fin (fiveFineSize n) => q),
      freshDataQueries (fiveFineProgram B U0 p m zero q n r) = 2*n*q) := by
  let z := (B.conjTranspose*(U0.conjTranspose*U)*B) p p *
    star ((B.conjTranspose*(U0.conjTranspose*U)*B) m m)
  have hqR : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hv := (five_basis_visibility_power B U U0 hB hU hU0 p m δ hc q).1
  have hnorm : 3/4 ≤ ‖z^q‖ := by change 1-(q:ℝ)*δ^2 ≤ ‖z^q‖ at hv; linarith
  have hp := five_signal_power_parts z q
  constructor
  · have hgood := five_fine_coordinates_success B U U0 hB hU hU0 p m zero hpm q n
      eta ((q:ℝ)*tau/32) hn (by positivity) hη hη1 hrad
    refine hgood.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
    · intro omega ho
      have hg := (Finset.mem_filter.mp ho).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change |nearestPhaseLift _ _ _ _-z.arg| ≤ tau
      apply five_final_lift_accuracy (q:ℝ) prev z.arg
        (fiveEmpiricalMean (omega false)) (fiveEmpiricalMean (omega true)) ‖z^q‖ tau
        hqR ht hs hnorm hprev
      · have hx : |fiveEmpiricalMean (omega false)-(z^q).re| ≤ (q:ℝ)*tau/32 := (hg false).le
        rwa [hp.1] at hx
      · have hy : |fiveEmpiricalMean (omega true)-(z^q).im| ≤ (q:ℝ)*tau/32 := (hg true).le
        rwa [hp.2] at hy
    · intro omega _ _
      exact five_fresh_mass_nonneg _ _ _ _ _ _ _ _ _ _
  · exact fun r => five_fine_queries B U0 p m zero q n r

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
