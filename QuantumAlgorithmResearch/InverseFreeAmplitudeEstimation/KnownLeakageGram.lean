import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownPhaseLeakageProtocol
import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.HermitianFunctionStability
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.HhlAlgorithms.Postselection

/-! # Noisy Gram reconstruction from the same observed leakage record

The four reports use the actual complement probes, retaining the complex Y sign.
No positivity or target Gram identity is supplied for the noisy matrix.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

noncomputable def knownLeakageGram {N : ℕ} (omega : Fin 5 → Fin N → Bool) : Operator 2 :=
  polarLeakageReconstruct (fun k : Fin 4 => knownLeakageReport omega k.castSucc)

theorem polar_leakage_reconstruct_hermitian (p : Fin 4 → ℝ) :
    (polarLeakageReconstruct p).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [polarLeakageReconstruct, Matrix.conjTranspose_apply]
  ring

theorem polar_leakage_reconstruct_sub (p q : Fin 4 → ℝ) :
    polarLeakageReconstruct p-polarLeakageReconstruct q =
      polarLeakageReconstruct (p-q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [polarLeakageReconstruct, Pi.sub_apply] <;> ring

private noncomputable def gramOffDiagonal (z : ℂ) : Operator 2 := !![0,z;star z,0]

private theorem gramOffDiagonal_norm (z : ℂ) : ‖gramOffDiagonal z‖ = ‖z‖ := by
  have he : (gramOffDiagonal z).conjTranspose * gramOffDiagonal z =
      (Complex.normSq z : ℂ) • (1 : Operator 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gramOffDiagonal, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Complex.normSq_eq_conj_mul_self, mul_comm]
  have hn := CStarRing.norm_star_mul_self (x := gramOffDiagonal z)
  rw [Matrix.star_eq_conjTranspose, he, norm_smul, norm_one, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg z),
    Complex.normSq_eq_norm_sq] at hn
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [pow_two] using hn.symm

theorem polar_leakage_reconstruct_stability
    (p q : Fin 4 → ℝ) (kappa : ℝ) (hk : 0 ≤ kappa)
    (hpq : ∀ k, |p k-q k| ≤ kappa) :
    (polarLeakageReconstruct p).IsHermitian ∧
    spectralFrobenius (polarLeakageReconstruct p-polarLeakageReconstruct q)
      ≤ 3*Real.sqrt 2*kappa ∧
    ‖polarLeakageReconstruct p-polarLeakageReconstruct q‖ ≤ 4*kappa := by
  let r : Fin 4 → ℝ := p-q
  let av := (r 0+r 1)/2
  let x := r 2-av
  let y := av-r 3
  let z : ℂ := (x : ℂ)+Complex.I*y
  have hr (k : Fin 4) : |r k| ≤ kappa := hpq k
  have ha : |av| ≤ kappa := by
    dsimp [av]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      ((abs_add_le _ _).trans (by linarith [hr 0,hr 1]))
  have hx : |x| ≤ 2*kappa := by
    dsimp [x]
    exact (show |r 2-av| ≤ |r 2|+|av| by
      simpa using abs_sub_le (r 2) 0 av).trans (by linarith [hr 2])
  have hy : |y| ≤ 2*kappa := by
    dsimp [y]
    exact (show |av-r 3| ≤ |av|+|r 3| by
      simpa using abs_sub_le av 0 (r 3)).trans (by linarith [hr 3])
  have hx2 : x^2 ≤ (2*kappa)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg x) (by positivity)).mpr hx
  have hy2 : y^2 ≤ (2*kappa)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg y) (by positivity)).mpr hy
  have hz : ‖z‖ ≤ 2*Real.sqrt 2*kappa := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [← Complex.normSq_eq_norm_sq]
    have he : Complex.normSq z=x^2+y^2 := by
      simp [z,Complex.normSq_apply,pow_two]
    rw [he]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hF : spectralFrobenius (polarLeakageReconstruct r)^2=
      (r 0)^2+(r 1)^2+2*(x^2+y^2) := by
    rw [spectralFrobenius_sq]
    simp [polarLeakageReconstruct,Fin.sum_univ_two,Complex.normSq_apply,av,x,y,pow_two]
    ring
  have hf : spectralFrobenius (polarLeakageReconstruct r) ≤ 3*Real.sqrt 2*kappa := by
    apply (sq_le_sq₀ (spectralFrobenius_nonneg _) (by positivity)).mp
    rw [hF]
    have h0 : (r 0)^2 ≤ kappa^2 := by nlinarith [sq_abs (r 0),hr 0,abs_nonneg (r 0)]
    have h1 : (r 1)^2 ≤ kappa^2 := by nlinarith [sq_abs (r 1),hr 1,abs_nonneg (r 1)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hd : ‖(Matrix.diagonal ![(r 0 : ℂ),(r 1 : ℂ)])‖ ≤ kappa := by
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg hk).mpr
    intro k
    fin_cases k
    · change ‖(r 0 : ℂ)‖ ≤ kappa
      simpa only [Complex.norm_real,Real.norm_eq_abs] using hr 0
    · change ‖(r 1 : ℂ)‖ ≤ kappa
      simpa only [Complex.norm_real,Real.norm_eq_abs] using hr 1
  have hm : polarLeakageReconstruct r =
      Matrix.diagonal ![(r 0 : ℂ),(r 1 : ℂ)]+gramOffDiagonal z := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [polarLeakageReconstruct,gramOffDiagonal,z,av,x,y]
    ring
  have hop : ‖polarLeakageReconstruct r‖ ≤ 4*kappa := by
    rw [hm]
    have hle := (norm_add_le _ _).trans (add_le_add hd ((gramOffDiagonal_norm z).le.trans hz))
    have hs : Real.sqrt 2 ≤ 3/2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
    nlinarith
  rw [polar_leakage_reconstruct_sub]
  exact ⟨polar_leakage_reconstruct_hermitian p,hf,hop⟩

theorem known_leakage_probability_four {d : ℕ}
    (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d) (k : Fin 4) :
    knownLeakageProbability Pi U U0 v zero k.castSucc =
      polarLeakageProbability (knownTargetComplement Pi U0 v) U U0
        (knownTargetFrame Pi U0 v) zero k true := by
  fin_cases k <;> rfl

/-- Actual observed frequencies reconstruct the same residual map's Gram with explicit error. -/
theorem known_leakage_gram_accuracy
    {d N : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d)
    (omega : Fin 5 → Fin N → Bool) (kappa : ℝ) (hk : 0 ≤ kappa)
    (hreport : ∀ k : Fin 4,
      |knownLeakageReport omega k.castSucc-
        knownLeakageProbability Pi U U0 v zero k.castSucc| ≤ kappa) :
    let F := knownTargetComplement Pi U0 v * U0.conjTranspose * U * knownTargetFrame Pi U0 v
    (knownLeakageGram omega).IsHermitian ∧
    spectralFrobenius (knownLeakageGram omega-F.conjTranspose*F) ≤ 3*Real.sqrt 2*kappa ∧
    ‖knownLeakageGram omega-F.conjTranspose*F‖ ≤ 4*kappa := by
  have h := polar_leakage_reconstruct_stability
    (fun k : Fin 4 => knownLeakageReport omega k.castSucc)
    (fun k : Fin 4 => knownLeakageProbability Pi U U0 v zero k.castSucc) kappa hk hreport
  simp_rw [known_leakage_probability_four] at h
  rw [known_target_leakage_gram] at h
  exact h

/-- The same phase/leakage execution supplies a noisy Gram and the separate fifth statistic. -/
theorem known_phase_gram_success_and_queries
    {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (alpha beta : ℝ) (ha : 0 < alpha) (hb : beta < 1)
    (hl : alpha ≤ localBaseAmplitude Pi U v) (hu : localBaseAmplitude Pi U v ≤ beta)
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau kappa : ℝ)
    (hd : delta ≤ 1/32) (ht0 : 0 < tau) (ht1 : tau < 1/4) (hk : 0 < kappa)
    (hinterior : delta ≤ min alpha (1-beta)/2)
    (hc : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z•U0‖ ≤ delta) :
    let N := rareLeakageSamples delta kappa
    let F := knownTargetComplement Pi U0 v * U0.conjTranspose * U * knownTargetFrame Pi U0 v
    (239/256 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : KnownPhaseLeakageRecord delta tau N =>
        (∀ j, |fiveConfidentEstimate delta tau (omega.1 j)-
          (polarAxisProduct (knownResidualCompression Pi U U0 v) j).arg| ≤ tau) ∧
        spectralFrobenius (knownLeakageGram omega.2-F.conjTranspose*F) ≤ 3*Real.sqrt 2*kappa ∧
        ‖knownLeakageGram omega.2-F.conjTranspose*F‖ ≤ 4*kappa ∧
        |knownLeakageReport omega.2 4-knownLeakageProbability Pi U U0 v zero 4| ≤ kappa),
      knownPhaseLeakageMass Pi U U0 v p m zero hpm delta tau N omega) ∧
    (∀ r : KnownPhaseLeakageCoins delta tau,
      (freshDataQueries (knownPhaseLeakageProgram Pi U0 v p m zero delta tau N r) : ℝ)
        ≤ 1800000*(1/tau+delta^2/tau^2)+5+800*delta^2/kappa^2) := by
  obtain ⟨hs,hq⟩ := known_phase_leakage_success_and_queries Pi U U0 v hPi hU hU0 hv
    alpha beta ha hb hl hu p m zero hpm delta tau kappa hd ht0 ht1 hk hinterior hc
  dsimp only
  constructor
  · apply hs.trans
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro omega hw
      obtain ⟨hphase,hrare⟩ := (Finset.mem_filter.mp hw).2
      have hg := known_leakage_gram_accuracy Pi U U0 v zero omega.2 kappa hk.le
        (fun k => hrare k.castSucc)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hphase,hg.2.1,hg.2.2,hrare 4⟩
    · intro omega _ _
      exact known_phase_leakage_mass_nonneg _ _ _ _ _ _ _ _ _ _ _ _
  · exact hq

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
