import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseFineReadout
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.HhlAlgorithms.Postselection

/-! # A fixed finite sample count for highest-power precision

Precision is obtained by more fresh shots at the same q, never by requesting a
longer coherent path. Counts and reports are defined on every bad record too.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

noncomputable def fiveFineShots (q : ℕ) (tau eta : ℝ) : ℕ :=
  Nat.ceil (2048*Real.log (2/eta)/((q:ℝ)^2*tau^2))

/-- The literal ceiling, not a supplied concentration certificate, meets the needed radius. -/
theorem five_fine_shots_radius (q : ℕ) (tau eta : ℝ) (hq : 0 < q)
    (ht : 0 < tau) (hη : 0 < eta) (hη1 : eta < 1) :
    0 < fiveFineShots q tau eta ∧
    2*Real.sqrt (Real.log (2/eta)/(2*(fiveFineShots q tau eta : ℝ))) ≤ (q:ℝ)*tau/32 := by
  have hqR : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hl : 0 < Real.log (2/eta) := Real.log_pos (by
    apply (lt_div_iff₀ hη).mpr
    linarith)
  have hd : 0 < (q:ℝ)^2*tau^2 := by positivity
  have ha : 0 < 2048*Real.log (2/eta)/((q:ℝ)^2*tau^2) := by positivity
  have hc := Nat.le_ceil (2048*Real.log (2/eta)/((q:ℝ)^2*tau^2))
  have hn : (0:ℝ) < fiveFineShots q tau eta := lt_of_lt_of_le ha hc
  have hb := (div_le_iff₀ hd).mp hc
  have hbound : Real.log (2/eta)/(2*(fiveFineShots q tau eta : ℝ)) ≤
      ((q:ℝ)*tau/64)^2 := by
    apply (div_le_iff₀ (show 0 < 2*(fiveFineShots q tau eta : ℝ) by positivity)).mpr
    change 2048*Real.log (2/eta) ≤ (fiveFineShots q tau eta : ℝ)*((q:ℝ)^2*tau^2) at hb
    nlinarith
  have hsqrt := Real.sqrt_le_sqrt hbound
  rw [Real.sqrt_sq (show 0 ≤ (q:ℝ)*tau/64 by positivity)] at hsqrt
  exact ⟨Nat.cast_pos.mp hn, by linarith⟩

/-- The sample cap yields O(q + 1/(q*tau²)) for fixed failure probability. -/
theorem five_fine_shots_cost (q : ℕ) (tau eta : ℝ) (hq : 0 < q)
    (ht : 0 < tau) (hη : 0 < eta) (hη1 : eta < 1) :
    ((2*(fiveFineShots q tau eta)*q : ℕ) : ℝ) ≤
      (2*(q:ℝ)+4096*Real.log (2/eta)/((q:ℝ)*tau^2)) := by
  have hqR : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hl : 0 < Real.log (2/eta) := Real.log_pos (by
    apply (lt_div_iff₀ hη).mpr
    linarith)
  have ha : 0 ≤ 2048*Real.log (2/eta)/((q:ℝ)^2*tau^2) := by positivity
  have hc := (Nat.ceil_lt_add_one ha).le
  have hm := mul_le_mul_of_nonneg_right hc (show 0 ≤ 2*(q:ℝ) by positivity)
  have he : (2048*Real.log (2/eta)/((q:ℝ)^2*tau^2)+1)*(2*(q:ℝ)) =
      2*(q:ℝ)+4096*Real.log (2/eta)/((q:ℝ)*tau^2) := by
    field_simp
    <;> ring
  rw [he] at hm
  simpa only [fiveFineShots, Nat.cast_mul, Nat.cast_ofNat, mul_comm, mul_left_comm, mul_assoc] using hm

/-- Fully specified fixed-depth fine sampling, conditional on the previously resolved alias.
No sample-size or radius certificate is supplied; the finite count is selected above. -/
theorem five_fine_precision_success_and_queries {d : ℕ} (B U U0 : Operator d)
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
        2*(q:ℝ)+4096*Real.log (2/eta)/((q:ℝ)*tau^2)) := by
  have hn := five_fine_shots_radius q tau eta hq ht hη hη1
  have h := five_fine_phase_success_and_queries B U U0 hB hU hU0 p m zero hpm δ hc
    q (fiveFineShots q tau eta) hq hn.1 prev tau eta ht hη hη1 hw hs hprev hn.2
  refine ⟨h.1, fun r => ?_⟩
  rw [h.2 r]
  exact five_fine_shots_cost q tau eta hq ht hη hη1

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
