import Qatlib.Concepts.TrotterFormula.LieStrang.CommutatorProductFormula
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FourSignPinching
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.LocalPinchingWord
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RamseyReadout
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.OperatorErrors.OperatorError
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.TrotterFormula.LieStrang

/-!
# Exponential error of the actual four-sign pinching word

The exponential is an analysis object for the residual, while the implemented
operator remains `localPinchingBlock`. The four Hamiltonian terms are ordered
in reverse label order to match the product-formula interpreter's left
multiplication. Orthogonal known projectors give physical sign gates and the
exact pinched generator. The estimates use the L2 operator norm and include
the empty register and zero repetitions. Calibrated residuals retain their
arbitrary scalar global phase. The relative-phase action is derived from the
matrix exponential series and the generator's actual spectral action; a
rank-one frame projector supplies that action from a real expectation value.

This bridge does not construct the projectors from paid coarse data, identify
the residual logarithm with a physical access operation, or supply the final
statistical success guarantee of amplitude estimation.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open Qatlib Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

private theorem positive_exponential_eq_evolution
    {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) :
    NormedSpace.exp (Complex.I • H) = HamiltonianEvolution H (-1) := by
  simp [HamiltonianEvolution]

private theorem selfAdjoint_unitary_exponential_conjugate
    {d : ℕ} (G H : Matrix (Fin d) (Fin d) ℂ)
    (hG : G ∈ Matrix.unitaryGroup (Fin d) ℂ) (hGh : G.conjTranspose = G) :
    NormedSpace.exp (Complex.I • (G * H * G)) =
      G * NormedSpace.exp (Complex.I • H) * G := by
  have hGG : G * G = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, hGh] using
      (Matrix.mem_unitaryGroup_iff.mp hG)
  have hinv : G⁻¹ = G := by
    calc
      G⁻¹ = G⁻¹ * (G * G) := by rw [hGG, mul_one]
      _ = G := by
        rw [← mul_assoc, Matrix.nonsing_inv_mul _
          (Matrix.isUnit_det_of_right_inverse hGG), one_mul]
  have hunit : IsUnit G := Unitary.isUnit_coe (U := ⟨G, hG⟩)
  have hexp := Matrix.exp_conj G (Complex.I • H) hunit
  simpa only [hinv, Matrix.mul_smul, Matrix.smul_mul] using hexp

private theorem orthogonal_sign_product_selfAdjoint
    {d : ℕ} (P Q : Matrix (Fin d) (Fin d) ℂ)
    (hPh : P.conjTranspose = P) (hQh : Q.conjTranspose = Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) :
    ((1 - (2 : ℂ) • P) * (1 - (2 : ℂ) • Q)).conjTranspose =
      (1 - (2 : ℂ) • P) * (1 - (2 : ℂ) • Q) := by
  have hcomm : (1 - (2 : ℂ) • P) * (1 - (2 : ℂ) • Q) =
      (1 - (2 : ℂ) • Q) * (1 - (2 : ℂ) • P) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, hPQ, hQP, smul_zero]
    module
  simpa [Matrix.conjTranspose_mul, hPh, hQh] using hcomm.symm

private theorem pinching_commutator_bound
    {d : ℕ} (A B H : Matrix (Fin d) (Fin d) ℂ)
    (hA : ‖A‖ ≤ ‖H‖) (hB : ‖B‖ ≤ ‖H‖) :
    ‖pfComm A B‖ ≤ 2 * ‖H‖ ^ 2 := by
  calc
    ‖pfComm A B‖ ≤ ‖A * B‖ + ‖B * A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ ‖H‖ * ‖H‖ + ‖H‖ * ‖H‖ := by gcongr
    _ = 2 * ‖H‖ ^ 2 := by ring

/-- The actual four forward pulses approximate the exponential of the exact
pinching of an arbitrary Hermitian residual; all constants are dimension
independent and all sign gates arise from the supplied known projectors. -/
theorem local_pinching_exponential_error
    (d : ℕ) (P Q H : Matrix (Fin d) (Fin d) ℂ)
    (hPid : P * P = P) (hQid : Q * Q = Q)
    (hPh : P.conjTranspose = P) (hQh : Q.conjTranspose = Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) (hH : H.IsHermitian) :
    let GP := (1 : Matrix (Fin d) (Fin d) ℂ) - (2 : ℂ) • P
    let GQ := (1 : Matrix (Fin d) (Fin d) ℂ) - (2 : ℂ) • Q
    let K := P * H * P + Q * H * Q + (1 - P - Q) * H * (1 - P - Q)
    ‖localPinchingBlock (NormedSpace.exp (Complex.I • H)) 1 GP GQ (GP * GQ) -
      NormedSpace.exp (Complex.I • ((4 : ℂ) • K))‖ ≤ 12 * ‖H‖ ^ 2 := by
  let GP : Matrix (Fin d) (Fin d) ℂ := 1 - (2 : ℂ) • P
  let GQ : Matrix (Fin d) (Fin d) ℂ := 1 - (2 : ℂ) • Q
  let G3 := GP * GQ
  let K := P * H * P + Q * H * Q + (1 - P - Q) * H * (1 - P - Q)
  change ‖localPinchingBlock (NormedSpace.exp (Complex.I • H)) 1 GP GQ G3 -
    NormedSpace.exp (Complex.I • ((4 : ℂ) • K))‖ ≤ 12 * ‖H‖ ^ 2
  have hGP : GP ∈ Matrix.unitaryGroup (Fin d) ℂ := sign_gate_unitary P hPid hPh
  have hGQ : GQ ∈ Matrix.unitaryGroup (Fin d) ℂ := sign_gate_unitary Q hQid hQh
  have hG3 : G3 ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    (Matrix.unitaryGroup _ _).mul_mem hGP hGQ
  have hGPh : GP.conjTranspose = GP := by simp [GP, hPh]
  have hGQh : GQ.conjTranspose = GQ := by simp [GQ, hQh]
  have hG3h : G3.conjTranspose = G3 :=
    orthogonal_sign_product_selfAdjoint P Q hPh hQh hPQ hQP
  let F : Fin 4 → Operator d := ![G3 * H * G3, GQ * H * GQ, GP * H * GP, H]
  have hF : ∀ j : Fin 4, (F j).IsHermitian := by
    intro j
    fin_cases j
    · change (G3 * H * G3).IsHermitian
      simpa only [hG3h] using
        Matrix.isHermitian_mul_mul_conjTranspose G3 hH
    · change (GQ * H * GQ).IsHermitian
      simpa only [hGQh] using
        Matrix.isHermitian_mul_mul_conjTranspose GQ hH
    · change (GP * H * GP).IsHermitian
      simpa only [hGPh] using
        Matrix.isHermitian_mul_mul_conjTranspose GP hH
    · simpa [F] using hH
  have hFnorm : ∀ j : Fin 4, ‖F j‖ ≤ ‖H‖ := by
    intro j
    fin_cases j
    · simpa [F] using l2_norm_sandwich_le G3 H G3
        (l2_norm_unitary_le_one hG3) (l2_norm_unitary_le_one hG3)
    · simpa [F] using l2_norm_sandwich_le GQ H GQ
        (l2_norm_unitary_le_one hGQ) (l2_norm_unitary_le_one hGQ)
    · simpa [F] using l2_norm_sandwich_le GP H GP
        (l2_norm_unitary_le_one hGP) (l2_norm_unitary_le_one hGP)
    · simp [F]
  have hsum : (∑ j : Fin 4, F j) = (4 : ℂ) • K := by
    have hp := four_sign_pinching P Q H hPid hQid hPh hQh hPQ hQP
    have hreverse : GQ * GP = G3 := by
      simpa only [G3, Matrix.conjTranspose_mul, hGPh, hGQh] using hG3h
    change H + GP * H * GP + GQ * H * GQ + G3 * H * (GQ * GP) = _ at hp
    rw [hreverse] at hp
    calc
      (∑ j : Fin 4, F j) = H + GP * H * GP + GQ * H * GQ + G3 * H * G3 := by
        simp [F, Fin.sum_univ_succ]
        abel
      _ = (4 : ℂ) • K := hp
  have hword : pfFamily F (-1) 1 =
      localPinchingBlock (NormedSpace.exp (Complex.I • H)) 1 GP GQ G3 := by
    simp [pfFamily, pfFamilyWord, pfInterpret, List.ofFn_succ, F,
      ← positive_exponential_eq_evolution]
    rw [
      selfAdjoint_unitary_exponential_conjugate G3 H hG3 hG3h,
      selfAdjoint_unitary_exponential_conjugate GQ H hGQ hGQh,
      selfAdjoint_unitary_exponential_conjugate GP H hGP hGPh]
    simp [localPinchingBlock, Matrix.mul_assoc]
  have hcomm : pfCommutatorSum F ≤ 12 * ‖H‖ ^ 2 := by
    calc
      pfCommutatorSum F ≤
          ∑ j : Fin 4, ∑ k : Fin 4, if j < k then 2 * ‖H‖ ^ 2 else 0 := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro k _
        split_ifs with hjk
        · exact pinching_commutator_bound (F j) (F k) H (hFnorm j) (hFnorm k)
        · exact le_rfl
      _ = 12 * ‖H‖ ^ 2 := by simp [Fin.sum_univ_succ] <;> ring
  have h := product_formula_finite_family_segmented d 4 1 F (-1) (by omega) hF
  rw [hword, hsum, ← positive_exponential_eq_evolution] at h
  norm_num at h
  calc
    _ ≤ (1 / 2 : ℝ) * pfCommutatorSum F := h
    _ ≤ (1 / 2 : ℝ) * (12 * ‖H‖ ^ 2) := by gcongr
    _ ≤ 12 * ‖H‖ ^ 2 := by nlinarith [sq_nonneg ‖H‖]

/-- Repeating the same actual four-pulse block accumulates its error linearly,
and its ideal comparison is one genuine exponential with the elapsed time. -/
theorem local_pinching_exponential_power_error
    (d : ℕ) (P Q H : Matrix (Fin d) (Fin d) ℂ)
    (hPid : P * P = P) (hQid : Q * Q = Q)
    (hPh : P.conjTranspose = P) (hQh : Q.conjTranspose = Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) (hH : H.IsHermitian) (q : ℕ) :
    let GP := (1 : Matrix (Fin d) (Fin d) ℂ) - (2 : ℂ) • P
    let GQ := (1 : Matrix (Fin d) (Fin d) ℂ) - (2 : ℂ) • Q
    let K := P * H * P + Q * H * Q + (1 - P - Q) * H * (1 - P - Q)
    ‖(localPinchingBlock (NormedSpace.exp (Complex.I • H)) 1 GP GQ (GP * GQ)) ^ q -
      NormedSpace.exp (Complex.I • ((4 * (q : ℂ)) • K))‖ ≤
      12 * (q : ℝ) * ‖H‖ ^ 2 := by
  let GP : Matrix (Fin d) (Fin d) ℂ := 1 - (2 : ℂ) • P
  let GQ : Matrix (Fin d) (Fin d) ℂ := 1 - (2 : ℂ) • Q
  let K := P * H * P + Q * H * Q + (1 - P - Q) * H * (1 - P - Q)
  let U := localPinchingBlock (NormedSpace.exp (Complex.I • H)) 1 GP GQ (GP * GQ)
  let V := NormedSpace.exp (Complex.I • ((4 : ℂ) • K))
  change ‖U ^ q - NormedSpace.exp (Complex.I • ((4 * (q : ℂ)) • K))‖ ≤
    12 * (q : ℝ) * ‖H‖ ^ 2
  have hGP : GP ∈ Matrix.unitaryGroup (Fin d) ℂ := sign_gate_unitary P hPid hPh
  have hGQ : GQ ∈ Matrix.unitaryGroup (Fin d) ℂ := sign_gate_unitary Q hQid hQh
  have hG3 : GP * GQ ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    (Matrix.unitaryGroup _ _).mul_mem hGP hGQ
  have hE : NormedSpace.exp (Complex.I • H) ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [positive_exponential_eq_evolution]
    exact hamiltonianEvolution_unitary hH (-1)
  have hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    have hu := localPinchingWord_repeat_unitary (NormedSpace.exp (Complex.I • H))
      1 GP GQ (GP * GQ) hE (Matrix.unitaryGroup _ _).one_mem hGP hGQ hG3 1
    rw [(localPinchingWord_repeat_semantics_cost (NormedSpace.exp (Complex.I • H))
      1 GP GQ (GP * GQ) 1).1, pow_one] at hu
    exact hu
  have hR : (1 - P - Q).conjTranspose = 1 - P - Q := by simp [hPh, hQh]
  have hK : K.IsHermitian := by
    simp only [K, Matrix.IsHermitian, Matrix.conjTranspose_add,
      Matrix.conjTranspose_mul, hPh, hQh, hH.eq, hR, Matrix.mul_assoc]
  have h4K : ((4 : ℂ) • K).IsHermitian := by
    simp [Matrix.IsHermitian, hK.eq]
  have hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    change NormedSpace.exp (Complex.I • ((4 : ℂ) • K)) ∈
      Matrix.unitaryGroup (Fin d) ℂ
    rw [positive_exponential_eq_evolution]
    exact hamiltonianEvolution_unitary h4K (-1)
  have hpow : V ^ q = NormedSpace.exp (Complex.I • ((4 * (q : ℂ)) • K)) := by
    change (NormedSpace.exp (Complex.I • ((4 : ℂ) • K))) ^ q = _
    rw [positive_exponential_eq_evolution, pf_evolution_pow]
    simp only [HamiltonianEvolution, smul_smul]
    congr 1
    congr 1
    push_cast
    ring
  rw [← hpow]
  calc
    ‖U ^ q - V ^ q‖ ≤ (q : ℝ) * ‖U - V‖ := pf_unitary_power_error U V hU hV q
    _ ≤ (q : ℝ) * (12 * ‖H‖ ^ 2) := mul_le_mul_of_nonneg_left
      (local_pinching_exponential_error d P Q H hPid hQid hPh hQh hPQ hQP hH)
      (Nat.cast_nonneg q)
    _ = 12 * (q : ℝ) * ‖H‖ ^ 2 := by ring

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 800000 in
private theorem pinching_exp_mulVec_of_eigen (d : ℕ)
    (A : Matrix (Fin d) (Fin d) ℂ) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (z : ℂ)
    (hv : A *ᵥ v = z • v) : NormedSpace.exp A *ᵥ v = Complex.exp z • v := by
  let f : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Qatlib.Foundations.PureStateMath.QState (Fin d) :=
    { toFun := fun M => M *ᵥ v
      map_add' := fun M N => Matrix.add_mulVec M N v
      map_smul' := fun c M => Matrix.smul_mulVec c M v }
  have hpow (n : ℕ) : A ^ n *ᵥ v = z ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, pow_succ]
  have ha := f.toContinuousLinearMap.hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A)
  have ht (n : ℕ) : f.toContinuousLinearMap ((n.factorial : ℂ)⁻¹ • A ^ n) =
      ((n.factorial : ℂ)⁻¹ * z ^ n) • v := by
    change ((n.factorial : ℂ)⁻¹ • A ^ n) *ᵥ v = _
    rw [Matrix.smul_mulVec, hpow, smul_smul]
  rw [show (fun n : ℕ => f.toContinuousLinearMap ((n.factorial : ℂ)⁻¹ • A ^ n)) =
    (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * z ^ n) • v) from funext ht] at ha
  have hz : HasSum (fun n => ((n.factorial : ℂ)⁻¹ * z ^ n) • v)
      (Complex.exp z • v) := by
    simpa only [smul_eq_mul, ← Complex.exp_eq_exp_ℂ] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const v
  exact ha.unique hz

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Matrix.Norms.L2Operator

/-- Actual exponential action on the two frame vectors determines their relative phase.
No exponential-output or Born-signal equality is assumed. -/
theorem pinching_exponential_phase_state (d : ℕ) (K : Matrix (Fin d) (Fin d) ℂ)
    (ep em : Qatlib.Foundations.PureStateMath.QState (Fin d)) (lp lm t : ℝ)
    (hp : K *ᵥ ep = (lp : ℂ) • ep) (hm : K *ᵥ em = (lm : ℂ) • em) :
    NormedSpace.exp (Complex.I • ((t : ℂ) • K)) *ᵥ ramseyPhaseState ep em 0 =
      Complex.exp (((t * lm : ℝ) : ℂ) * Complex.I) •
        ramseyPhaseState ep em (t * (lp - lm)) := by
  have he (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (l : ℝ) (hv : K *ᵥ v = (l : ℂ) • v) :
      NormedSpace.exp (Complex.I • ((t : ℂ) • K)) *ᵥ v =
        Complex.exp (((t * l : ℝ) : ℂ) * Complex.I) • v := by
    apply pinching_exp_mulVec_of_eigen
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, hv, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  have hx : Complex.exp (((t * lm : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((t * (lp - lm) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((t * lp : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [ramseyPhaseState, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    Matrix.mulVec_add, Matrix.mulVec_smul, smul_add]
  rw [he ep lp hp, he em lm hm]
  simp only [smul_smul]
  congr 1
  · congr 1
    rw [← hx]
    ring
  · congr 1
    ring

/-- G15 for a physically calibrated residual, retaining its arbitrary global phase. -/
theorem local_pinching_calibrated_power_error
    (d : ℕ) (U U0 P Q H : Matrix (Fin d) (Fin d) ℂ) (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (hres : U0.conjTranspose * U = ζ • NormedSpace.exp (Complex.I • H))
    (hPid : P * P = P) (hQid : Q * Q = Q)
    (hPh : P.conjTranspose = P) (hQh : Q.conjTranspose = Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) (hH : H.IsHermitian) (q : ℕ) :
    let GP := (1 : Matrix (Fin d) (Fin d) ℂ) - (2 : ℂ) • P
    let GQ := (1 : Matrix (Fin d) (Fin d) ℂ) - (2 : ℂ) • Q
    let K := P * H * P + Q * H * Q + (1 - P - Q) * H * (1 - P - Q)
    ‖(localPinchingBlock U U0 GP GQ (GP * GQ)) ^ q -
      (ζ ^ 4) ^ q • NormedSpace.exp (Complex.I • ((4 * (q : ℂ)) • K))‖ ≤
      12 * (q : ℝ) * ‖H‖ ^ 2 := by
  dsimp only
  rw [localPinchingBlock_of_projective_residual U U0 _ _ _ _ ζ hres, smul_pow,
    ← smul_sub, norm_smul, norm_pow, norm_pow, hζ, one_pow, one_pow, one_mul]
  exact local_pinching_exponential_power_error d P Q H hPid hQid hPh hQh hPQ hQP hH q

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix

/-- The frame's own rank-one projector makes the pinched eigenvalue a real expectation.
The unknown unpinched H need not preserve this vector or its two-dimensional frame. -/
theorem pinching_rank_one_action (d : ℕ) (H Q : Matrix (Fin d) (Fin d) ℂ)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (hQv : Q *ᵥ v = 0) (hH : H.IsHermitian) :
    let P := outerProduct v
    (P * H * P + Q * H * Q + (1 - P - Q) * H * (1 - P - Q)) *ᵥ v =
      ((Qatlib.Foundations.PureStateMath.Inner v (H *ᵥ v)).re : ℂ) • v := by
  let P := outerProduct v
  have hPv : P *ᵥ v = v := by
    rw [outerProduct_mulVec, inner_self_eq_one hv, one_smul]
  have hRv : (1 - P - Q) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hPv, hQv, sub_self, sub_zero]
  have him : (Qatlib.Foundations.PureStateMath.Inner v (H *ᵥ v)).im = 0 := hH.im_star_dotProduct_mulVec_self v
  have hre : Qatlib.Foundations.PureStateMath.Inner v (H *ᵥ v) = ((Qatlib.Foundations.PureStateMath.Inner v (H *ᵥ v)).re : ℂ) := by
    apply Complex.ext
    · rfl
    · exact him
  change (P * H * P + Q * H * Q + (1 - P - Q) * H * (1 - P - Q)) *ᵥ v = _
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hPv, hQv, hRv,
    Matrix.mulVec_zero, add_zero]
  rw [outerProduct_mulVec]
  exact congrArg (fun z : ℂ => z • v) hre

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
