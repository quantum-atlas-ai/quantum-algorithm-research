module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialScalarPlanes
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialNumericalGate

@[expose] public section

open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing

/-! # The finite scalar producer constructs an approximate original numerical gate -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

private theorem norm_square_le (c : ℚ × ℚ) (hc : ‖rationalBinomialComplex c‖ ≤ 1) :
    rationalBinomialComplexSquare c ≤ 1 := by
  have hs : ‖rationalBinomialComplex c‖^2 ≤ 1 := by nlinarith [norm_nonneg (rationalBinomialComplex c)]
  rw [rational_binomial_complex_norm_sq] at hs
  exact_mod_cast hs

/-- Exact rational division is interpreted before approximate scalar completion. -/
theorem binomial_rational_coupling_eq (t : ℚ) (d : ℚ × ℚ) :
    rationalBinomialComplex (binomialRationalCoupling t d) = binomialCoupling t (rationalBinomialComplex d) := by
  unfold binomialRationalCoupling rationalBinomialComplex binomialCoupling
  push_cast
  ring

private theorem plane_accuracy (right : Bool) (t η : ℚ) (ht : t^2 ≤ 1) (hη : 0 < η) :
    let N := binomialScalarPrecisionGrid η
    let V := if right then binomialPairRight (t : ℝ) else binomialPairLeft (t : ℝ)
    binomialApproxPlane right t N ∈ Matrix.unitaryGroup (Fin 4) ℂ ∧
    V ∈ Matrix.unitaryGroup (Fin 4) ℂ ∧ ‖binomialApproxPlane right t N-V‖ ≤ (η : ℝ) := by
  obtain ⟨hU,he⟩ := binomial_rotation_accuracy t η ht hη
  have htr : (t : ℝ)^2 ≤ 1 := by exact_mod_cast ht
  have hs := Real.sq_sqrt (by linarith : 0 ≤ 1-(t : ℝ)^2)
  have hv : binomialScalarMatrix (binomialResidual (t : ℝ)) 0 t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    apply binomial_scalar_matrix_unitary
    simpa [binomialResidual] using (by linarith : (Real.sqrt (1-(t : ℝ)^2))^2+0^2+(t : ℝ)^2=1)
  refine ⟨binomial_extension_unitary _ _ (binomial_plane_isometry right) hU,?_,?_⟩
  · rw [← binomial_plane_model right]
    exact binomial_extension_unitary _ _ (binomial_plane_isometry right) hv
  · rw [← binomial_plane_model right]
    exact (binomial_extension_error _ (binomial_plane_isometry right) _ _).trans he

private theorem middle_accuracy (t : ℚ) (d : ℚ × ℚ) (η : ℚ) (hη : 0 < η)
    (hd : (t : ℝ)^2+‖rationalBinomialComplex d‖ ≤ 1) :
    let N := binomialScalarPrecisionGrid η
    let V := binomialApproxMiddle (binomialRationalCoupling t d) N
    V ∈ Matrix.unitaryGroup (Fin 4) ℂ ∧
    binomialPairMiddle t (rationalBinomialComplex d) ∈ Matrix.unitaryGroup (Fin 4) ℂ ∧
    ‖V-binomialPairMiddle t (rationalBinomialComplex d)‖ ≤ (η : ℝ) := by
  have hc : ‖rationalBinomialComplex (binomialRationalCoupling t d)‖ ≤ 1 := by
    rw [binomial_rational_coupling_eq]
    exact (binomial_coupling t (rationalBinomialComplex d) hd).1
  obtain ⟨hU,he,_,_⟩ := binomial_scalar_precision (binomialRationalCoupling t d) η (norm_square_le _ hc) hη
  have hp := binomial_middle_permutation_unitary
  refine ⟨(Matrix.unitaryGroup (Fin 4) ℂ).mul_mem hp
    (binomial_extension_unitary _ _ (binomial_plane_isometry false) hU),?_,?_⟩
  · rw [← binomial_middle_model, ← binomial_rational_coupling_eq]
    exact (Matrix.unitaryGroup (Fin 4) ℂ).mul_mem hp
      (binomial_extension_unitary _ _ (binomial_plane_isometry false)
        (binomial_scalar_dilation_unitary _ hc))
  · rw [← binomial_middle_model, ← binomial_rational_coupling_eq]
    dsimp only [binomialApproxMiddle]
    rw [← Matrix.mul_sub]
    have hE := binomial_extension_error (binomialPlaneFrame false) (binomial_plane_isometry false)
      (binomialScalarGate (binomialRationalCoupling t d) (binomialScalarPrecisionGrid η))
      (binomialScalarDilation (rationalBinomialComplex (binomialRationalCoupling t d)))
    exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_right
      (unitary_norm_le_one hp) (norm_nonneg _)).trans (by simpa only [one_mul] using hE.trans he.le))

/-- Three legitimate approximate plane factors give a legitimate approximate pair. -/
theorem binomial_approx_pair_accuracy (t : ℚ) (d : ℚ × ℚ) (η : ℚ) (hη : 0 < η)
    (hd : (t : ℝ)^2+‖rationalBinomialComplex d‖ ≤ 1) :
    binomialApproxPair t d (binomialScalarPrecisionGrid η) ∈ Matrix.unitaryGroup (Fin 4) ℂ ∧
    ‖binomialApproxPair t d (binomialScalarPrecisionGrid η)-
      binomialPairDilation t (rationalBinomialComplex d)‖ ≤ 3*(η : ℝ) := by
  have htr : (t : ℝ)^2 ≤ 1 := by nlinarith [norm_nonneg (rationalBinomialComplex d)]
  have ht : t^2 ≤ 1 := by exact_mod_cast htr
  obtain ⟨hL,_,heL⟩ := plane_accuracy false t η ht hη
  obtain ⟨hR,hR0,heR⟩ := plane_accuracy true t η ht hη
  obtain ⟨hM,hM0,heM⟩ := middle_accuracy t d η hη hd
  have hLM := (Matrix.unitaryGroup (Fin 4) ℂ).mul_mem hL hM
  refine ⟨(Matrix.unitaryGroup (Fin 4) ℂ).mul_mem hLM hR,?_⟩
  let N := binomialScalarPrecisionGrid η
  have h1 := contractive_product_error (binomialApproxPlane false t N)
    (binomialApproxMiddle (binomialRationalCoupling t d) N)
    (binomialPairLeft (t : ℝ)) (binomialPairMiddle t (rationalBinomialComplex d))
    (unitary_norm_le_one hL) (unitary_norm_le_one hM0)
  have h2 := contractive_product_error
    (binomialApproxPlane false t N * binomialApproxMiddle (binomialRationalCoupling t d) N)
    (binomialApproxPlane true t N)
    (binomialPairLeft (t : ℝ) * binomialPairMiddle t (rationalBinomialComplex d))
    (binomialPairRight (t : ℝ)) (unitary_norm_le_one hLM) (unitary_norm_le_one hR0)
  change ‖binomialApproxPair t d N-binomialPairDilation t (rationalBinomialComplex d)‖ ≤ _ at h2
  change ‖binomialApproxPlane false t (binomialScalarPrecisionGrid η)-binomialPairLeft (t : ℝ)‖ ≤ (η : ℝ) at heL
  change ‖binomialApproxPlane true t (binomialScalarPrecisionGrid η)-binomialPairRight (t : ℝ)‖ ≤ (η : ℝ) at heR
  dsimp only [N] at h1 h2
  linarith

/-- G80: actual scalar packets, not assumed approximate gates, determine the auxiliary unitary. -/
theorem binomial_approx_numerical_gate (t : ℚ) (d u : ℚ × ℚ) (η : ℚ) (_ht : 0 ≤ t)
    (hη : 0 < η) (hu : ‖rationalBinomialComplex u‖ ≤ 1)
    (hd : (t : ℝ)^2+‖rationalBinomialComplex d‖ ≤ 1) :
    binomialApproxNumericalGate t d u η ∈ Matrix.unitaryGroup QuadraticWorkspace ℂ ∧
    ‖binomialApproxNumericalGate t d u η-
      binomialNumericalGate (t : ℝ) (rationalBinomialComplex d) (rationalBinomialComplex u)‖ ≤ 4*(η : ℝ) := by
  let N := binomialScalarPrecisionGrid η
  obtain ⟨hU,heU,_,_⟩ := binomial_scalar_precision u η (norm_square_le u hu) hη
  obtain ⟨hP,heP⟩ := binomial_approx_pair_accuracy t d η hη hd
  have hZ := binomial_scalar_dilation_unitary 0 (by simp)
  have hV : binomialApproxSmall t d u N ∈ Matrix.unitaryGroup (QuadraticPort ⊕ QuadraticPort) ℂ := by
    apply Qatlib.Concepts.BlockEncoding.EncodingCore.relabelGate_mem_unitary
    exact binomial_blocks_unitary _ _ hU (binomial_blocks_unitary _ _ hP hZ)
  have hE : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry binomialDoubleFrame := by
    have hj : binomialWorkFrameᴴ*binomialWorkFrame=1 := binomial_work_isometry
    simp [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry,binomialDoubleFrame,Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply,hj,Matrix.fromBlocks_one]
  have herr : ‖binomialApproxSmall t d u N-
      binomialSmallDilation (t : ℝ) (rationalBinomialComplex d) (rationalBinomialComplex u)‖ ≤ 4*(η : ℝ) := by
    unfold binomialApproxSmall binomialSmallDilation
    rw [Qatlib.Foundations.PureStateMath.BornBridge.l2_norm_relabelGate_sub]
    have hb := binomial_blocks_error (binomialApproxPair t d N)
      (binomialPairDilation (t : ℝ) (rationalBinomialComplex d))
      (binomialScalarDilation 0) (binomialScalarDilation 0)
    simp only [sub_self,norm_zero,add_zero] at hb
    have hh := binomial_blocks_error (binomialScalarGate u N)
      (binomialScalarDilation (rationalBinomialComplex u))
      (Matrix.fromBlocks (binomialApproxPair t d N) 0 0 (binomialScalarDilation 0))
      (Matrix.fromBlocks (binomialPairDilation t (rationalBinomialComplex d)) 0 0 (binomialScalarDilation 0))
    linarith
  refine ⟨binomial_extension_unitary _ _ hE hV,?_⟩
  exact (binomial_extension_error binomialDoubleFrame hE _ _).trans herr

end QuantumAlgorithmResearch.MultivarNorm
