import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeSegmented
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ActualPauliTensorLowerBound
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath

/-! The actual near-opposite word has a paired principal phase on the original
order-only windows. No additional restriction on time or perturbation is made. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNearOppositeResearch
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Matrix TrotterPauliResearch Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- A coefficient is bounded by the L1 mass of the same matrix polynomial. -/
theorem polynomial_coefficient_norm_le_mass (p : Polynomial LocalMatrix) (j : ℕ) :
    ‖p.coeff j‖ ≤ polynomialMass p := by
  by_cases hj : j ∈ p.support
  · exact Finset.single_le_sum (fun i _ => norm_nonneg (p.coeff i)) hj
  · have hz : p.coeff j=0 := by simpa only [Polynomial.mem_support_iff,not_not] using! hj
    rw [hz,norm_zero]
    exact polynomialMass_nonneg p

/-- The exact tangent coefficient cannot exceed the mass of its actual
nonlinear error polynomial. This preserves, rather than shrinks, P6's window. -/
theorem leadingConstant_le_envelope (k : ℕ) :
    leadingConstant k ≤ coefficientEnvelope k (2*k+3) := by
  have hc := polynomial_coefficient_norm_le_mass (polynomialErrorCoefficient k (2*k+3)) 1
  rw [polynomialErrorCoefficient_linear,leading_derivative_norm] at hc
  exact hc.trans (polynomialErrorCoefficient_mass k _)

theorem perturbationWindow_le_half (k : ℕ) : perturbationWindow k ≤ 1/2 := by
  apply (min_le_right _ _).trans
  have hL := coefficientEnvelope_pos k (2*k+3)
  apply (div_le_iff₀ (by positivity : 0 < 2*coefficientEnvelope k (2*k+3))).mpr
  nlinarith only [leadingConstant_le_envelope k]

theorem near_segmented_chord_small (k r : ℕ) (ε t : ℝ) (hr : 0 < r)
    (hε : |ε| ≤ perturbationWindow k) (ht : |t| ≤ totalTimeWindow k) :
    ‖(recursiveSuzukiWord [nearA ε,nearB ε] k t r).prod -
      NormedSpace.exp (t • (nearA ε+nearB ε))‖ ≤ 1/16 := by
  have he := hε.trans (perturbationWindow_le_half k)
  have ht1 : |t| ≤ 1 := ht.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htV : |t| ≤ 1/(8*simulationMassBound k) :=
    ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hV := simulationMassBound_pos k
  have hs := stepScale_le_abs k r t hr ht1
  have hs0 := stepScale_nonneg k t r
  have hv : simulationMassBound k*|t| ≤ 1/8 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8*simulationMassBound k)).mp htV
    nlinarith only [h]
  exact (original_near_segmented_two_sided k r ε t hr hε ht).2.trans (by
    calc
      _ ≤ (1/2 : ℝ)*simulationMassBound k*|t| := by gcongr
      _ ≤ 1/16 := by nlinarith only [hv])

def nearRelativeWord (k r : ℕ) (ε t : ℝ) : LocalMatrix :=
  (NormedSpace.exp (t • (nearA ε+nearB ε)))ᴴ *
    (recursiveSuzukiWord [nearA ε,nearB ε] k t r).prod

theorem near_execution_unitaries (k r : ℕ) (ε t : ℝ) :
    NormedSpace.exp (t • (nearA ε+nearB ε)) ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    (recursiveSuzukiWord [nearA ε,nearB ε] k t r).prod ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hH : (nearA ε+nearB ε)ᴴ=-(nearA ε+nearB ε) := by
    rw [Matrix.conjTranspose_add,(near_antiHermitian ε).1,(near_antiHermitian ε).2]
    abel
  have hxs : ∀ X ∈ recursiveSuzukiGenerators [nearA ε,nearB ε] k,Xᴴ = -X := by
    apply recursiveSuzukiGenerators_antiHermitian
    intro X hX
    simp at hX
    rcases hX with rfl | rfl
    · exact (near_antiHermitian ε).1
    · exact (near_antiHermitian ε).2
  refine ⟨general_trotter_exp_unitary _ t hH,?_⟩
  have hp := (Matrix.unitaryGroup (Fin 2) ℂ).pow_mem
    (pf_word_unitary (recursiveSuzukiGenerators [nearA ε,nearB ε] k) (t/r) hxs) r
  simpa only [recursiveSuzukiWord,pf_segment_word_prod] using! hp

theorem near_relative_unitary (k r : ℕ) (ε t : ℝ) :
    nearRelativeWord k r ε t ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  (Matrix.unitaryGroup (Fin 2) ℂ).mul_mem
    (Unitary.star_mem (near_execution_unitaries k r ε t).1)
    (near_execution_unitaries k r ε t).2

theorem near_relative_distance (k r : ℕ) (ε t : ℝ) :
    ‖nearRelativeWord k r ε t-1‖ =
      ‖(recursiveSuzukiWord [nearA ε,nearB ε] k t r).prod -
        NormedSpace.exp (t • (nearA ε+nearB ε))‖ := by
  have hU := (near_execution_unitaries k r ε t).1
  have hh : (NormedSpace.exp (t • (nearA ε+nearB ε)))ᴴ *
      NormedSpace.exp (t • (nearA ε+nearB ε))=1 := by
    simpa only [Matrix.star_eq_conjTranspose] using! Matrix.mem_unitaryGroup_iff'.mp hU
  have hn := CStarRing.norm_mem_unitary_mul
    ((recursiveSuzukiWord [nearA ε,nearB ε] k t r).prod -
      NormedSpace.exp (t • (nearA ε+nearB ε))) (Unitary.star_mem hU)
  simpa only [Matrix.mul_sub,hh,Matrix.star_eq_conjTranspose,nearRelativeWord] using! hn

theorem near_sign_conjugation (ε : ℝ) :
    pauliFlip*nearA ε*pauliFlip = -nearA ε ∧
      pauliFlip*nearB ε*pauliFlip = -nearB ε := by
  have hX : pauliFlip*axisX*pauliFlip = -axisX := pauliFlip_generators.2
  have hY : pauliFlip*axisY*pauliFlip = -axisY := pauliFlip_generators.1
  rw [nearA_eq,nearB_eq]
  constructor <;>
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_neg,Matrix.neg_mul,hX,hY] <;> module

theorem near_execution_determinants (k r : ℕ) (ε t : ℝ) :
    Matrix.det (NormedSpace.exp (t • (nearA ε+nearB ε)))=1 ∧
    Matrix.det ((recursiveSuzukiWord [nearA ε,nearB ε] k t r).prod)=1 := by
  have hsign : ∀ X ∈ [nearA ε,nearB ε],pauliFlip*X*pauliFlip = -X := by
    intro X hX
    simp at hX
    rcases hX with rfl | rfl
    · exact (near_sign_conjugation ε).1
    · exact (near_sign_conjugation ε).2
  constructor
  · apply pauli_scaled_exp_det
    rw [Matrix.mul_add,Matrix.add_mul,(near_sign_conjugation ε).1,
      (near_sign_conjugation ε).2,neg_add]
  · have hs := recursiveSuzukiGenerators_sign_conjugation pauliFlip _ k hsign
    rw [recursiveSuzukiWord,pf_segment_word_prod,Matrix.det_pow,
      suzuki_word_det_of_sign_conjugation pauliFlip pauliFlip_sq _ hs,one_pow]

theorem near_relative_det (k r : ℕ) (ε t : ℝ) :
    Matrix.det (nearRelativeWord k r ε t)=1 := by
  rw [nearRelativeWord,Matrix.det_mul,Matrix.det_conjTranspose,
    (near_execution_determinants k r ε t).1,(near_execution_determinants k r ε t).2]
  simp

/-- The paired spectrum is derived from the same relative word, not an extra
input promise. Zero times, zero perturbations and zero repetitions are allowed. -/
theorem near_relative_paired_phase (k r : ℕ) (ε t : ℝ) :
    ∃ (θ : ℝ) (vplus vminus : QState (Fin 2)),
      0 ≤ θ ∧ θ ≤ Real.pi ∧ Normalized vplus ∧ Normalized vminus ∧
      nearRelativeWord k r ε t *ᵥ vplus = Complex.exp (Complex.I*θ) • vplus ∧
      nearRelativeWord k r ε t *ᵥ vminus = Complex.exp (Complex.I*(-θ)) • vminus ∧
      ‖nearRelativeWord k r ε t-1‖=2*Real.sin (θ/2) := by
  obtain ⟨Q,z,hQ,hQ',hz,hE⟩ :=
    exists_unitary_phase_diagonalization _ (near_relative_unitary k r ε t)
  obtain ⟨θ,h0,hπ,hpair⟩ := paired_unit_circle_values z hz
    (unitary_diagonal_det_product _ Q z hQ hE (near_relative_det k r ε t))
  have hc := paired_diagonal_distance _ Q z θ hQ hE h0 hπ hpair
  have hn := unitary_column_normalized Q hQ
  have he := diagonalization_column_eigen _ Q z hQ' hE
  rcases hpair with ⟨hz0,hz1⟩ | ⟨hz1,hz0⟩
  · refine ⟨θ,(fun i => Q i 0),(fun i => Q i 1),h0,hπ,hn 0,hn 1,?_,?_,hc⟩
    · simpa only [hz0] using! he 0
    · simpa only [hz1] using! he 1
  · refine ⟨θ,(fun i => Q i 1),(fun i => Q i 0),h0,hπ,hn 1,hn 0,?_,?_,hc⟩
    · simpa only [hz1] using! he 1
    · simpa only [hz0] using! he 0

theorem near_relative_small_paired_phase (k r : ℕ) (ε t : ℝ) (hr : 0 < r)
    (hε : |ε| ≤ perturbationWindow k) (ht : |t| ≤ totalTimeWindow k) :
    ∃ (θ : ℝ) (vplus vminus : QState (Fin 2)),
      0 ≤ θ ∧ θ ≤ 1/8 ∧ Normalized vplus ∧ Normalized vminus ∧
      nearRelativeWord k r ε t *ᵥ vplus = Complex.exp (Complex.I*θ) • vplus ∧
      nearRelativeWord k r ε t *ᵥ vminus = Complex.exp (Complex.I*(-θ)) • vminus ∧
      ‖nearRelativeWord k r ε t-1‖=2*Real.sin (θ/2) := by
  obtain ⟨θ,vp,vm,h0,hπ,hp,hm,hep,hem,hc⟩ := near_relative_paired_phase k r ε t
  refine ⟨θ,vp,vm,h0,?_,hp,hm,hep,hem,hc⟩
  apply principal_phase_small_of_chord θ h0 hπ
  rw [← hc,near_relative_distance]
  exact near_segmented_chord_small k r ε t hr hε ht

#print axioms polynomial_coefficient_norm_le_mass
#print axioms leadingConstant_le_envelope
#print axioms perturbationWindow_le_half
#print axioms near_segmented_chord_small
#print axioms near_execution_unitaries
#print axioms near_relative_unitary
#print axioms near_relative_distance
#print axioms near_sign_conjugation
#print axioms near_execution_determinants
#print axioms near_relative_det
#print axioms near_relative_paired_phase
#print axioms near_relative_small_paired_phase
end TrotterNearOppositeResearch
