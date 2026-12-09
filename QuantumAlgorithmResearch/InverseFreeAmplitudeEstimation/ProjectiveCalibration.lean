import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.ProjectiveResidualLog
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RamseyPhysicalLaw
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.OperatorErrors.OperatorError
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.HhlAlgorithms.Postselection
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# Projective calibration to physical amplitude refinement

A projective operator-norm approximation supplies an analysis-only phase and
Hermitian logarithm, not an oracle instruction. Together with the original
amplitude promise it implies the precision hypotheses of the actual Ramsey
experiment. Producing the known estimate, gradient frame and preparation by
a paid finite coarse learner remains a separate obligation.
-/

set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Matrix.Norms.L2Operator

/-- Projective closeness supplies a genuine small Hermitian residual.
The phase and logarithm are analysis witnesses, not data read by the algorithm. -/
theorem projective_unitary_log (d : ℕ)
    (U U0 : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (delta : ℝ) (hd : delta < 2)
    (hclose : ∃ z : ℂ, ‖z‖ = 1 ∧ ‖U - z • U0‖ ≤ delta) :
    ∃ (z : ℂ) (H : Matrix (Fin d) (Fin d) ℂ),
      ‖z‖ = 1 ∧ H.IsHermitian ∧
      U0.conjTranspose * U = z • NormedSpace.exp (Complex.I • H) ∧
      ‖H‖ ≤ 2 * delta := by
  obtain ⟨z, hz, he⟩ := hclose
  have hzstar : z * star z = 1 := by
    change z * (starRingEnd ℂ) z = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hstarz : star z * z = 1 := by rw [mul_comm]; exact hzstar
  have hzu : star z ∈ unitary ℂ := by
    change star (star z) * star z = 1 ∧ star z * star (star z) = 1
    simpa only [star_star] using And.intro hzstar hstarz
  have hU0adj := Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary hU0
  have hleft : U0.conjTranspose * U0 = 1 := Matrix.mem_unitaryGroup_iff'.mp hU0
  let V := star z • (U0.conjTranspose * U)
  have hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    Unitary.smul_mem ⟨star z, hzu⟩ ((Matrix.unitaryGroup _ _).mul_mem hU0adj hU)
  have hdiff : V - 1 = star z • (U0.conjTranspose * (U - z • U0)) := by
    simp only [Matrix.mul_sub, Matrix.mul_smul, hleft, smul_sub, smul_smul,
      hstarz, one_smul, V]
  have hdist : ‖V - 1‖ ≤ delta := by
    rw [hdiff, norm_smul, norm_star, hz, one_mul]
    exact (norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (l2_norm_unitary_le_one hU0adj)).trans he)
  obtain ⟨H, hH, hexp, hnorm⟩ := phase_centered_unitary_log d V hV (hdist.trans_lt hd)
  refine ⟨z, H, hz, hH, ?_, hnorm.trans (by linarith)⟩
  rw [hexp]
  simp only [V, smul_smul, hzstar, one_smul]

/-- Projected Hilbert amplitude is 1-Lipschitz in projective operator error. -/
theorem local_amplitude_projective_lipschitz (d : ℕ)
    (Pi U U0 : Matrix (Fin d) (Fin d) ℂ) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (z : ℂ) (hz : ‖z‖ = 1) :
    |localBaseAmplitude Pi U v - localBaseAmplitude Pi U0 v| ≤ ‖U - z • U0‖ := by
  have hphase : localBaseAmplitude Pi (z • U0) v = localBaseAmplitude Pi U0 v := by
    unfold localBaseAmplitude
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul]
    change ‖z • Qatlib.Concepts.BlockEncoding.Postselection.stateVector (Pi *ᵥ (U0 *ᵥ v))‖ = _
    rw [norm_smul, hz, one_mul]
  rw [← hphase]
  unfold localBaseAmplitude
  apply (abs_norm_sub_norm_le _ _).trans
  have hsub : Qatlib.Concepts.BlockEncoding.Postselection.stateVector (Pi *ᵥ (U *ᵥ v)) -
      Qatlib.Concepts.BlockEncoding.Postselection.stateVector (Pi *ᵥ ((z • U0) *ᵥ v)) =
      Qatlib.Concepts.BlockEncoding.Postselection.stateVector (Pi *ᵥ ((U - z • U0) *ᵥ v)) := by
    simp only [Matrix.sub_mulVec, Matrix.mulVec_sub]
    rfl
  rw [hsub]
  have hp : ‖Pi‖ ≤ 1 := IsStarProjection.norm_le Pi ⟨hPi.1, hPi.2⟩
  have hn : ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector v‖ = 1 :=
    (normalized_iff_norm_toEuclidean_fromVec v).mp hv
  calc
    _ ≤ ‖Pi‖ * ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector ((U - z • U0) *ᵥ v)‖ :=
      Qatlib.Concepts.BlockEncoding.Postselection.stateVector_mulVec_norm_le _ _
    _ ≤ ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector ((U - z • U0) *ᵥ v)‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hp
    _ ≤ ‖U - z • U0‖ := by
      simpa only [hn, mul_one] using Qatlib.Concepts.BlockEncoding.Postselection.stateVector_mulVec_norm_le (U - z • U0) v

private theorem projective_precision_conditions (alpha epsilon h : ℝ)
    (ha0 : 0 < alpha) (ha1 : alpha ≤ 1) (he0 : 0 < epsilon) (he1 : epsilon < 1 / 4)
    (hh0 : 0 ≤ h) (hh : h ≤ 2 * (alpha * Real.sqrt epsilon / 64)) :
    alpha * Real.sqrt epsilon / 64 < 2 ∧
      alpha * Real.sqrt epsilon / 64 ≤ alpha / 2 ∧
      h ^ 2 ≤ alpha ^ 2 * epsilon / 768 := by
  have hs0 := Real.sqrt_nonneg epsilon
  have hs2 := Real.sq_sqrt he0.le
  have hs1 : Real.sqrt epsilon ≤ 1 := by nlinarith
  have has : alpha * Real.sqrt epsilon ≤ alpha :=
    mul_le_of_le_one_right ha0.le hs1
  have heq : (2 * (alpha * Real.sqrt epsilon / 64)) ^ 2 =
      alpha ^ 2 * epsilon / 1024 := by
    rw [mul_pow, div_pow, mul_pow, hs2]
    ring
  have hsquare : h ^ 2 ≤ (2 * (alpha * Real.sqrt epsilon / 64)) ^ 2 := by
    nlinarith
  rw [heq] at hsquare
  refine ⟨by linarith, by linarith, ?_⟩
  have hprod : 0 ≤ alpha ^ 2 * epsilon := mul_nonneg (sq_nonneg _) he0.le
  nlinarith


open scoped Classical in
/-- The actual fine experiment needs only a projective coarse good event,
not a supplied logarithm, gauge, residual-size or base-amplitude certificate.
The known estimate, gradient frame and preparation remain explicit inputs. -/
theorem ramsey_projective_amplitude_success_and_queries
    (d : ℕ) (Pi U U0 W : Matrix (Fin d) (Fin d) ℂ) (v ep em : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0)
    (zero : Fin d) (hprep : ApplyGate W (Qatlib.Foundations.PureStateMath.Ket zero) = ramseyPhaseState ep em 0)
    (g : ℝ) (hg : |g| ≤ 1)
    (hgrad : localAmplitudeGradient Pi U0 v = (g : ℂ) • (outerProduct ep - outerProduct em))
    (alpha epsilon : ℝ) (ha0 : 0 < alpha) (ha1 : alpha ≤ 1)
    (htarget : alpha ≤ localBaseAmplitude Pi U v)
    (he0 : 0 < epsilon) (he1 : epsilon < 1 / 4)
    (hclose : ∃ z : ℂ, ‖z‖ = 1 ∧
      ‖U - z • U0‖ ≤ alpha * Real.sqrt epsilon / 64) :
    let GP := (1 : Matrix (Fin d) (Fin d) ℂ) - (2 : ℂ) • outerProduct ep
    let GQ := (1 : Matrix (Fin d) (Fin d) ℂ) - (2 : ℂ) • outerProduct em
    (23 / 24 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : RamseyScheduleRecord (ramseyFinalLevel epsilon) =>
        |ramseyAmplitudeEstimate Pi U0 v g (ramseyFinalLevel epsilon) omega -
          localBaseAmplitude Pi U v| ≤ epsilon),
      ramseyScheduledMass U U0 GP GQ (GP * GQ) W zero ep em hp hm hpm
        (ramseyFinalLevel epsilon) omega) ∧
      (freshDataQueries (ramseyScheduledProgram U0 GP GQ (GP * GQ) W
        (ramseyFinalLevel epsilon)) : ℝ) < 40000 / epsilon := by
  obtain ⟨hd, hhalf, _⟩ := projective_precision_conditions alpha epsilon 0
    ha0 ha1 he0 he1 le_rfl (by positivity)
  obtain ⟨z, H, hz, hH, hres, hnorm⟩ := projective_unitary_log d U U0 hU hU0
    (alpha * Real.sqrt epsilon / 64) hd hclose
  have hbase : alpha / 2 ≤ localBaseAmplitude Pi U0 v := by
    obtain ⟨w, hw, herr⟩ := hclose
    have he := (local_amplitude_projective_lipschitz d Pi U U0 v hPi hv w hw).trans herr
    have hl := le_abs_self (localBaseAmplitude Pi U v - localBaseAmplitude Pi U0 v)
    linarith
  have hsmall := (projective_precision_conditions alpha epsilon ‖H‖
    ha0 ha1 he0 he1 (norm_nonneg _) hnorm).2.2
  exact ramsey_calibrated_amplitude_success_and_queries d Pi U U0 H W v ep em hPi hU
    hU0 hW hH hv hp hm hpm z hz hres zero hprep g hg hgrad alpha epsilon ha0 ha1 hbase
    he0 he1 hsmall

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
