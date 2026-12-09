import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseDecoding
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Foundations.OperatorErrors.OperatorError
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.HhlAlgorithms.Postselection
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Calibration supplies the phase decoder's initial branch

The phase is derived from the actual relative matrix in a known basis. No
unknown phase or visibility is a classical input to the decoder. The finite
coherence window remains explicit and is never inferred from desired accuracy.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
variable {d : ℕ}

private theorem entry_l2_bound (A : Operator d) (i j : Fin d) : ‖A i j‖ ≤ ‖A‖ := by
  have hn : ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (Qatlib.Foundations.PureStateMath.Ket j)‖ = 1 :=
    (normalized_iff_norm_toEuclidean_fromVec _).mp (normalized_ket j)
  have he := PiLp.norm_apply_le (Qatlib.Concepts.BlockEncoding.Postselection.stateVector (A *ᵥ Qatlib.Foundations.PureStateMath.Ket j)) i
  have hm := Qatlib.Concepts.BlockEncoding.Postselection.stateVector_mulVec_norm_le A (Qatlib.Foundations.PureStateMath.Ket j)
  rw [hn, mul_one] at hm
  have hv : (Qatlib.Concepts.BlockEncoding.Postselection.stateVector (A *ᵥ Qatlib.Foundations.PureStateMath.Ket j)) i = A i j := by
    simp [Qatlib.Concepts.BlockEncoding.Postselection.stateVector, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket]
  rw [hv] at he
  exact he.trans hm

/-- Changing a known basis does not spend additional calibration error. -/
theorem five_basis_residual_close (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (ζ : ℂ) (δ : ℝ) (hc : ‖U - ζ • U0‖ ≤ δ) :
    ‖B.conjTranspose * (U0.conjTranspose * U) * B - ζ • (1 : Operator d)‖ ≤ δ := by
  have hUleft : U0.conjTranspose * U0 = 1 := Matrix.mem_unitaryGroup_iff'.mp hU0
  have hBleft : B.conjTranspose * B = 1 := Matrix.mem_unitaryGroup_iff'.mp hB
  have he : B.conjTranspose * (U0.conjTranspose * U) * B - ζ • (1 : Operator d) =
      B.conjTranspose * (U0.conjTranspose * (U - ζ • U0)) * B := by
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul,
      hUleft, hBleft, Matrix.mul_one]
  rw [he]
  apply (l2_norm_sandwich_le _ _ _
    (l2_norm_unitary_le_one (Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary hB)) (l2_norm_unitary_le_one hB)).trans
  exact (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _)
      (l2_norm_unitary_le_one (Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary hU0))).trans hc)

/-- Global phase cancels from the actual two diagonal entries. -/
theorem five_basis_signal_close (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m : Fin d) (δ : ℝ)
    (hclose : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖U - ζ • U0‖ ≤ δ) :
    ‖(B.conjTranspose * (U0.conjTranspose * U) * B) p p *
      star ((B.conjTranspose * (U0.conjTranspose * U) * B) m m) - 1‖ ≤ 2*δ := by
  obtain ⟨ζ, hζ, hc⟩ := hclose
  let S := B.conjTranspose * (U0.conjTranspose * U) * B
  have hS := (Matrix.unitaryGroup (Fin d) ℂ).mul_mem
    ((Matrix.unitaryGroup (Fin d) ℂ).mul_mem (Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary hB)
      ((Matrix.unitaryGroup (Fin d) ℂ).mul_mem (Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary hU0) hU)) hB
  have he := five_basis_residual_close B U U0 hB hU0 ζ δ hc
  have hi (i : Fin d) : ‖S i i - ζ‖ ≤ δ := by
    have h := (entry_l2_bound (S - ζ • (1 : Operator d)) i i).trans he
    simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using h
  have hm : ‖S m m‖ ≤ 1 := (entry_l2_bound S m m).trans (l2_norm_unitary_le_one hS)
  have hζζ : ζ * star ζ = 1 := by
    simpa [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]
  have hid : S p p * star (S m m) - 1 =
      (S p p - ζ) * star (S m m) + ζ * star (S m m - ζ) := by
    rw [star_sub]
    linear_combination hζζ
  change ‖S p p * star (S m m) - 1‖ ≤ _
  rw [hid]
  calc
    _ ≤ ‖(S p p - ζ) * star (S m m)‖ + ‖ζ * star (S m m - ζ)‖ := norm_add_le _ _
    _ = ‖S p p - ζ‖ * ‖S m m‖ + ‖S m m - ζ‖ := by simp only [norm_mul, norm_star, hζ, one_mul]
    _ ≤ δ * 1 + δ := add_le_add
      (mul_le_mul (hi p) hm (norm_nonneg _) ((norm_nonneg _).trans (hi p))) (hi m)
    _ = 2*δ := by ring

private theorem signal_arg_bound (z : ℂ) (he : ‖z - 1‖ ≤ 1/4) : |z.arg| ≤ Real.pi/4 := by
  have hr : 3/4 ≤ z.re := by
    have h := (Complex.abs_re_le_norm (z-1)).trans he
    simp only [Complex.sub_re, Complex.one_re] at h
    linarith [(abs_le.mp h).1]
  have hi : |z.im| ≤ 1/4 := by
    simpa only [Complex.sub_im, Complex.one_im, sub_zero] using
      (Complex.abs_im_le_norm (z-1)).trans he
  have hn : 3/4 ≤ ‖z‖ := hr.trans (Complex.re_le_norm z)
  have ha : |z.arg| ≤ Real.pi/2 := Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith)
  have heq : ‖z‖ * |Real.sin z.arg| = |z.im| := by
    simpa only [abs_mul, abs_of_nonneg (norm_nonneg z)] using
      congrArg abs (Complex.norm_mul_sin_arg z)
  have hs : |Real.sin z.arg| ≤ 1/2 := by
    nlinarith [mul_le_mul_of_nonneg_right hn (abs_nonneg (Real.sin z.arg))]
  have hh := mul_le_mul_of_nonneg_left ((Real.mul_abs_le_abs_sin ha).trans hs) Real.pi_pos.le
  have hc : Real.pi * (2/Real.pi * |z.arg|) = 2*|z.arg| := by field_simp
  rw [hc] at hh
  linarith

/-- Small projective calibration supplies the initial branch, not a free phase promise. -/
theorem five_basis_phase_range (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m : Fin d) (δ : ℝ) (hd : δ ≤ 1/32)
    (hclose : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖U - ζ • U0‖ ≤ δ) :
    |((B.conjTranspose * (U0.conjTranspose * U) * B) p p *
      star ((B.conjTranspose * (U0.conjTranspose * U) * B) m m)).arg| ≤ Real.pi/4 := by
  apply signal_arg_bound
  exact (five_basis_signal_close B U U0 hB hU hU0 p m δ hclose).trans (by linarith)

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- Calibration, not an initial phase certificate, supplies the same-record guarantee. -/
theorem five_calibrated_phase_success {d : ℕ} (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (δ : ℝ) (hd : δ ≤ 1/32)
    (hclose : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖U - ζ • U0‖ ≤ δ)
    (L : ℕ) (hwindow : (2 : ℝ)^L * δ^2 ≤ 1/4) :
    let z := (B.conjTranspose * (U0.conjTranspose * U) * B) p p *
      star ((B.conjTranspose * (U0.conjTranspose * U) * B) m m)
    23/24 ≤ ∑ omega ∈ Finset.univ.filter (fun omega : RamseyScheduleRecord L =>
      |fiveScheduledEstimate L omega - z.arg| ≤ Real.pi/(8*(2 : ℝ)^L)),
      fiveScheduledMass B U U0 p m zero hpm L omega :=
  five_scheduled_phase_success B U U0 hB hU hU0 p m zero hpm δ hclose L hwindow
    (five_basis_phase_range B U U0 hB hU hU0 p m δ hd hclose)

/-- Phase accuracy and the worst coin-path budget refer to this single experiment.
The finite-coherence premise remains explicit; tau is a phase, not amplitude, accuracy. -/
theorem five_calibrated_phase_success_and_queries {d : ℕ} (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (δ : ℝ) (hd : δ ≤ 1/32)
    (hclose : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖U - ζ • U0‖ ≤ δ)
    (tau : ℝ) (ht0 : 0 < tau) (ht1 : tau < 1/4)
    (hwindow : (2 : ℝ)^(ramseyFinalLevel tau) * δ^2 ≤ 1/4) :
    let L := ramseyFinalLevel tau
    let z := (B.conjTranspose * (U0.conjTranspose * U) * B) p p *
      star ((B.conjTranspose * (U0.conjTranspose * U) * B) m m)
    (23/24 ≤ ∑ omega ∈ Finset.univ.filter (fun omega : RamseyScheduleRecord L =>
      |fiveScheduledEstimate L omega - z.arg| ≤ tau),
      fiveScheduledMass B U U0 p m zero hpm L omega) ∧
    (∀ r : FiveFreshCoins (ramseySchedulePower L),
      (freshDataQueries (fiveScheduledProgram B U0 p m zero L r) : ℝ) < 10000/tau) := by
  let L := ramseyFinalLevel tau
  have hprec : Real.pi/(8*(2 : ℝ)^L) ≤ tau := by
    have hp := ramsey_final_power_lower tau ht0
    have h := (div_le_iff₀ (show 0 < 8*tau by positivity)).mp hp
    apply (div_le_iff₀ (show 0 < 8*(2 : ℝ)^L by positivity)).mpr
    nlinarith
  constructor
  · have hs := five_calibrated_phase_success B U U0 hB hU hU0 p m zero hpm δ hd hclose L hwindow
    refine hs.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
    · intro omega ho
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ho).2.trans hprec⟩
    · intro omega _ _
      exact five_fresh_mass_nonneg _ _ _ _ _ _ _ _ _ _
  · exact fun r => five_scheduled_query_bound B U0 p m zero tau ht0 ht1 r

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
