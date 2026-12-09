import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseBasis
import Qatlib.Foundations.OperatorErrors.OperatorError
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Visibility of the executed five-phase experiment

Projective calibration and unitary column geometry supply the visibility of
G28's actual Born means. No ideal-signal or visibility certificate is input.
All vector norms are Hilbert norms, and matrix norms are L2 operator norms.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Matrix.Norms.L2Operator
variable {d : ℕ}

/-- A unit column close to a phased basis vector has quadratically small loss. -/
theorem projective_diagonal_norm_bounds (R : Operator d)
    (hR : R ∈ Matrix.unitaryGroup (Fin d) ℂ) (i : Fin d)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) (δ : ℝ)
    (hclose : ‖R - ζ • (1 : Operator d)‖ ≤ δ) :
    1 - δ^2 / 2 ≤ ‖R i i‖ ∧ ‖R i i‖ ≤ 1 := by
  let u := toEuclidean_fromVec (R *ᵥ Qatlib.Foundations.PureStateMath.Ket i)
  let v := toEuclidean_fromVec (ζ • Qatlib.Foundations.PureStateMath.Ket i)
  have hu : ‖u‖ = 1 := (normalized_iff_norm_toEuclidean_fromVec _).mp
    (normalized_applyGate hR (normalized_ket i))
  have hv : ‖v‖ = 1 := by
    change ‖ζ • toEuclidean_fromVec (Qatlib.Foundations.PureStateMath.Ket i)‖ = 1
    rw [norm_smul, hζ, (normalized_iff_norm_toEuclidean_fromVec _).mp (normalized_ket i)]
    norm_num
  have herr : ‖u - v‖ ≤ δ := by
    have he : u - v = Qatlib.Concepts.BlockEncoding.Postselection.stateVector
        ((R - ζ • (1 : Operator d)) *ᵥ Qatlib.Foundations.PureStateMath.Ket i) := by
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    rw [he]
    have hn : ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (Qatlib.Foundations.PureStateMath.Ket i)‖ = 1 :=
      (normalized_iff_norm_toEuclidean_fromVec _).mp (normalized_ket i)
    exact (Qatlib.Concepts.BlockEncoding.Postselection.stateVector_mulVec_norm_le _ _).trans (by simpa [hn] using hclose)
  have hi : inner ℂ v u = star ζ * R i i := by
    rw [inner_euclidean_fromVec]
    simp [Qatlib.Foundations.PureStateMath.Inner, dotProduct, Qatlib.Foundations.PureStateMath.Ket, Matrix.mulVec, mul_comm, apply_ite]
  have hsq : ‖v - u‖^2 ≤ δ^2 := by
    rw [norm_sub_rev]
    have hd : 0 ≤ δ := (norm_nonneg _).trans herr
    nlinarith [norm_nonneg (u - v)]
  have hgeom := _root_.norm_sub_sq (𝕜 := ℂ) v u
  rw [hu, hv, hi] at hgeom
  change ‖v - u‖^2 = 1^2 - 2 * (star ζ * R i i).re + 1^2 at hgeom
  have hre : (star ζ * R i i).re ≤ ‖R i i‖ := by
    simpa only [norm_mul, norm_star, hζ, one_mul] using Complex.re_le_norm (star ζ * R i i)
  have hn := norm_inner_le_norm (𝕜 := ℂ) v u
  rw [hi, norm_mul, norm_star, hζ, one_mul, hv, hu, mul_one] at hn
  exact ⟨by nlinarith, hn⟩

private theorem calibrated_residual_close (U U0 : Operator d)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (ζ : ℂ) (δ : ℝ)
    (hclose : ‖U - ζ • U0‖ ≤ δ) :
    ‖U0.conjTranspose * U - ζ • (1 : Operator d)‖ ≤ δ := by
  have hleft : U0.conjTranspose * U0 = 1 := Matrix.mem_unitaryGroup_iff'.mp hU0
  have he : U0.conjTranspose * U - ζ • (1 : Operator d) =
      U0.conjTranspose * (U - ζ • U0) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, hleft]
  rw [he]
  exact (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _)
      (l2_norm_unitary_le_one (Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary hU0))).trans hclose)

/-- Calibration supplies the actual diagonal-product visibility, including leakage. -/
theorem five_phase_visibility_bounds (U U0 : Operator d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m : Fin d) (δ : ℝ)
    (hclose : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖U - ζ • U0‖ ≤ δ) :
    let z := (U0.conjTranspose * U) p p * star ((U0.conjTranspose * U) m m)
    1 - δ^2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 := by
  obtain ⟨ζ, hζ, hc⟩ := hclose
  have hR := (Matrix.unitaryGroup (Fin d) ℂ).mul_mem (Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary hU0) hU
  have hp := projective_diagonal_norm_bounds _ hR p ζ hζ δ (calibrated_residual_close U U0 hU0 ζ δ hc)
  have hm := projective_diagonal_norm_bounds _ hR m ζ hζ δ (calibrated_residual_close U U0 hU0 ζ δ hc)
  dsimp only
  rw [norm_mul, norm_star]
  constructor
  · by_cases hd : δ^2 ≤ 1
    · have hnon : 0 ≤ 1 - δ^2 / 2 := by nlinarith [sq_nonneg δ]
      have h := mul_le_mul hp.1 hm.1 hnon (norm_nonneg _)
      nlinarith [sq_nonneg (δ^2)]
    · nlinarith [mul_nonneg (norm_nonneg ((U0.conjTranspose * U) p p))
        (norm_nonneg ((U0.conjTranspose * U) m m))]
  · simpa only [one_mul] using mul_le_mul hp.2 hm.2 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

private theorem visibility_pow_linear (r e : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (he : 0 ≤ e) (hl : 1 - e ≤ r) (q : ℕ) : 1 - (q : ℝ) * e ≤ r^q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hmul := mul_le_mul_of_nonneg_right ih hr0
    have hnon := mul_nonneg (mul_nonneg (Nat.cast_nonneg q) he) (sub_nonneg.mpr hr1)
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- No measured visibility is supplied to the schedule: calibration bounds every power. -/
theorem five_phase_visibility_power (U U0 : Operator d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m : Fin d) (δ : ℝ)
    (hclose : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖U - ζ • U0‖ ≤ δ) (q : ℕ) :
    let z := (U0.conjTranspose * U) p p * star ((U0.conjTranspose * U) m m)
    1 - (q : ℝ) * δ^2 ≤ ‖z^q‖ ∧ ‖z^q‖ ≤ 1 := by
  obtain ⟨hl, hu⟩ := five_phase_visibility_bounds U U0 hU hU0 p m δ hclose
  dsimp only at hl hu ⊢
  rw [norm_pow]
  exact ⟨visibility_pow_linear _ _ (norm_nonneg _) hu (sq_nonneg δ) hl q,
    pow_le_one₀ (norm_nonneg _) hu⟩

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Matrix.Norms.L2Operator
variable {d : ℕ}

private theorem quadrature_radius (z : ℂ) : z.re^2 + z.im^2 = ‖z‖^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The finite-coherence window is proved for the actual G28 Born means. -/
theorem five_phase_born_radius (U U0 : Operator d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (δ : ℝ)
    (hclose : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖U - ζ • U0‖ ≤ δ)
    (q : ℕ) (hwindow : (q : ℝ) * δ^2 ≤ 1/4) :
    let x := 2 * fivePhaseOutcomeMass U U0 p m zero hpm (fivePhaseInput p m) q false true - 1
    let y := 2 * fivePhaseOutcomeMass U U0 p m zero hpm (fivePhaseInput p m) q true true - 1
    9/16 ≤ x^2 + y^2 ∧ x^2 + y^2 ≤ 1 := by
  obtain ⟨hl, hu⟩ := five_phase_visibility_power U U0 hU hU0 p m δ hclose q
  dsimp only at hl hu ⊢
  simp only [five_phase_ramsey_mean U U0 hU hU0 p m zero hpm q]
  simp only [fivePhaseQuadrature, Bool.false_eq_true, if_false, if_true]
  rw [quadrature_radius]
  constructor <;> nlinarith [norm_nonneg
    (((U0.conjTranspose * U) p p * star ((U0.conjTranspose * U) m m))^q)]

/-- An arbitrary known unitary basis preserves the same calibrated power bound. -/
theorem five_basis_visibility_power (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m : Fin d) (δ : ℝ)
    (hclose : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖U - ζ • U0‖ ≤ δ) (q : ℕ) :
    let z := (B.conjTranspose * (U0.conjTranspose * U) * B) p p *
      star ((B.conjTranspose * (U0.conjTranspose * U) * B) m m)
    1 - (q : ℝ) * δ^2 ≤ ‖z^q‖ ∧ ‖z^q‖ ≤ 1 := by
  have hB' := Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary hB
  have hR := (Matrix.unitaryGroup (Fin d) ℂ).mul_mem (Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary hU0) hU
  have hS := (Matrix.unitaryGroup (Fin d) ℂ).mul_mem
    ((Matrix.unitaryGroup (Fin d) ℂ).mul_mem hB' hR) hB
  have hclose' : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      ‖B.conjTranspose * (U0.conjTranspose * U) * B - ζ • (1 : Operator d)‖ ≤ δ := by
    obtain ⟨ζ, hζ, hc⟩ := hclose
    refine ⟨ζ, hζ, ?_⟩
    have hBB : B.conjTranspose * B = 1 := Matrix.mem_unitaryGroup_iff'.mp hB
    have he : B.conjTranspose * (U0.conjTranspose * U) * B - ζ • (1 : Operator d) =
        B.conjTranspose * (U0.conjTranspose * U - ζ • (1 : Operator d)) * B := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hBB]
    rw [he]
    exact (l2_norm_sandwich_le _ _ _ (l2_norm_unitary_le_one hB') (l2_norm_unitary_le_one hB)).trans
      (calibrated_residual_close U U0 hU0 ζ δ hc)
  simpa only [Matrix.conjTranspose_one, Matrix.one_mul] using
    five_phase_visibility_power _ 1 hS (Matrix.unitaryGroup _ _).one_mem p m δ hclose' q

/-- The radius certificate is for original-U records after the known-basis compiler. -/
theorem five_basis_born_radius (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (δ : ℝ)
    (hclose : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖U - ζ • U0‖ ≤ δ)
    (q : ℕ) (hwindow : (q : ℝ) * δ^2 ≤ 1/4) :
    let x := 2 * (∑ r, fiveBasisJointMass B U U0 p m zero hpm (fivePhaseInput p m) q false r true) - 1
    let y := 2 * (∑ r, fiveBasisJointMass B U U0 p m zero hpm (fivePhaseInput p m) q true r true) - 1
    9/16 ≤ x^2 + y^2 ∧ x^2 + y^2 ≤ 1 := by
  obtain ⟨hl, hu⟩ := five_basis_visibility_power B U U0 hB hU hU0 p m δ hclose q
  dsimp only at hl hu ⊢
  simp only [five_basis_ramsey_mean B U U0 hB hU hU0 p m zero hpm q,
    fivePhaseQuadrature, Bool.false_eq_true, if_false, if_true]
  rw [quadrature_radius]
  constructor <;> nlinarith [norm_nonneg
    (((B.conjTranspose * (U0.conjTranspose * U) * B) p p *
      star ((B.conjTranspose * (U0.conjTranspose * U) * B) m m))^q)]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
