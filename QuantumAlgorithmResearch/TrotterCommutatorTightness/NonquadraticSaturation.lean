import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticCutTensor
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.NonquadraticSpectralTensorLower
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticSaturationWindow
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath.BornBridge

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace TrotterNonquadraticResearch
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization TrotterNearOppositeResearch
open scoped Classical BigOperators Matrix.Norms.L2Operator Kronecker

private theorem saturation_leading_abs (k r : ℕ) (t : ℝ) (hr : 0 < r) :
    |(r : ℝ)*(t/r)^(2*k+3)| = |t|^(2*k+3)/(r : ℝ)^(2*k+2) := by
  have hp : (0 : ℝ) < r := by exact_mod_cast hr
  rw [abs_mul,abs_of_pos hp,abs_pow,abs_div,abs_of_pos hp,div_pow,
    show 2*k+3=(2*k+2)+1 by omega,pow_succ]
  field_simp [ne_of_gt hp]
  rw [pow_succ]
  ring

private theorem block_saturation_lower (M K : ℕ) (hM : 0 < M) (hK : 0 < K)
    (k r : ℕ) (ε g t : ℝ) (hr : 0 < r)
    (hε : |ε| ≤ perturbationWindow k) (hg : |g| ≤ couplingLeadingWindow k)
    (ht : |t| ≤ saturationTimeWindow k)
    (hmlo : noncancellationSizeWindow k/2 ≤ noncancellationScale M k r ε t)
    (hmhi : noncancellationScale M k r ε t ≤ noncancellationSizeWindow k) :
    noncancellationSizeWindow k*leadingConstant k/(16*Real.pi) ≤
      ‖(recursiveSuzukiWord (input (M+K) ε g) k t r).prod-
        NormedSpace.exp (t • hamiltonian (M+K) ε g)‖ := by
  let x := noncancellationScale M k r ε t
  let L := noncancellationLeadingRate k
  let ρ := noncancellationSizeWindow k
  let c := leadingConstant k
  let T := originalFullCenterConstant k
  let β := |t|^(2*k+3)/(r : ℝ)^(2*k+2)
  let a := (r : ℝ)*(t/r)^(2*k+3)
  let D := originalLeading M k ε g
  let Q := NormedSpace.exp (a • D)
  have hx0 : 0 ≤ x := by dsimp [x,noncancellationScale]; positivity
  have hβ0 : 0 ≤ β := by dsimp [β]; positivity
  have hc : 0 < c := leadingConstant_pos k
  have hL : 0 ≤ L := noncancellationLeadingRate_nonneg k
  have hε1 := hε.trans (perturbationWindow_le_one k)
  have hg1 := hg.trans (couplingLeadingWindow_le_one k)
  have ha : |a| = β := saturation_leading_abs k r t hr
  have hupper : β*‖D‖ ≤ x*L := by
    have h := mul_le_mul_of_nonneg_left (originalLeading_upper M k ε g hε1 hg1) hβ0
    exact h.trans_eq (by dsimp [x,L,β,D,noncancellationScale,noncancellationLeadingRate]; ring)
  have hxL1 : x*(L+1) ≤ 1 := by
    apply (le_div_iff₀ (by linarith : (0 : ℝ)<L+1)).mp
    exact hmhi.trans (min_le_left _ _)
  have hnorm : |a| * ‖D‖ ≤ 1 := by rw [ha]; nlinarith
  have hleading : ρ*c/8 ≤ β*‖D‖ := by
    calc
      _ = (ρ/2)*(c/4) := by ring
      _ ≤ x*(c/4) := mul_le_mul_of_nonneg_right hmlo (by positivity)
      _ = β*((M : ℝ)*|ε| *leadingConstant k/4) := by
        dsimp [x,ρ,c,β,noncancellationScale]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (coupled_leading_lower M k ε g hε hg) hβ0
  have htensor : ρ*c/(8*Real.pi) ≤
      ‖Q ⊗ₖ originalRelativeExecution K k r ε g t-1‖ := by
    have h := traceless_skew_exp_tensor_lower D
      (originalLeading_antiHermitian M k ε g) (originalLeading_trace_zero M k ε g) a hnorm
      (originalRelativeExecution K k r ε g t)
      (originalRelativeExecution_unitary K k r ε g t hr)
    have hl := div_le_div_of_nonneg_right hleading Real.pi_pos.le
    rw [← ha] at hl
    apply (show ρ*c/(8*Real.pi) ≤ |a| * ‖D‖/Real.pi from ?_).trans h
    calc
      _ = (ρ*c/8)/Real.pi := by ring
      _ ≤ _ := hl
  have htold := ht.trans (saturationTimeWindow_le_noncancellation k)
  have hfull := originalWord_full_exponential_center M k r ε g t hr hε1 hg1
    (htold.trans (min_le_left _ _))
  have hlocal : ‖Q-originalRelativeExecution M k r ε g t‖ ≤ ρ*T*|t| := by
    rw [norm_sub_rev]
    have he : ‖originalRelativeExecution M k r ε g t-Q‖ ≤ x*T*|t| :=
      hfull.trans_eq (by
        dsimp [x,T,noncancellationScale]
        rw [show 2*k+4=(2*k+3)+1 by omega,pow_succ]
        ring)
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmhi (originalFullCenterConstant_pos k).le) (abs_nonneg t))
  have hlocal' : ‖Q-originalRelativeExecution M k r ε g t‖ ≤ ρ*c/(32*Real.pi) :=
    hlocal.trans (saturation_center_error_le k t ht)
  have hcut := cut_tensor_reference_bound M K hM hK k r ε g t hr Q
  have hcutloss := saturation_cut_error_le k g t hg1 ht
  change (rho k+1)*|t| *|g| ≤ ρ*c/(32*Real.pi) at hcutloss
  have hsum : ρ*c/(8*Real.pi) ≤
      ρ*c/(32*Real.pi) +
        ‖(recursiveSuzukiWord (input (M+K) ε g) k t r).prod-
          NormedSpace.exp (t • hamiltonian (M+K) ε g)‖ + ρ*c/(32*Real.pi) := by
    exact htensor.trans (hcut.trans (add_le_add (add_le_add hlocal' le_rfl) hcutloss))
  change ρ*c/(16*Real.pi) ≤ _
  calc
    _ = ρ*c/(8*Real.pi)-ρ*c/(32*Real.pi)-ρ*c/(32*Real.pi) := by ring
    _ ≤ _ := by linarith

/-- A single order-dependent time window gives the genuine saturated
lower bound for every physical register and every positive repetition
count. The scalar scale is an output of the actual repeated word. -/
theorem originalWord_saturation_lower (N k r : ℕ) (ε g t : ℝ)
    (hr : 0 < r) (hε : |ε| ≤ perturbationWindow k)
    (hg : |g| ≤ couplingLeadingWindow k) (ht : |t| ≤ saturationTimeWindow k) :
    saturationLowerConstant k * min 1 (noncancellationScale N k r ε t) ≤
      ‖(recursiveSuzukiWord (input N ε g) k t r).prod-
        NormedSpace.exp (t • hamiltonian N ε g)‖ := by
  let x := noncancellationScale N k r ε t
  let ρ := noncancellationSizeWindow k
  let c := leadingConstant k
  let S := saturationLowerConstant k
  have hS : 0 ≤ S := (saturationLowerConstant_pos k).le
  have hx0 : 0 ≤ x := by dsimp [x,noncancellationScale]; positivity
  by_cases hx : x ≤ ρ
  · have hl := originalWord_noncancellation_lower N k r ε g t hr hε hg
      (ht.trans (saturationTimeWindow_le_noncancellation k)) hx
    calc
      _ ≤ S*x := mul_le_mul_of_nonneg_left (min_le_right 1 x) hS
      _ ≤ (c/8)*x := mul_le_mul_of_nonneg_right (min_le_left _ _) hx0
      _ = x*c/8 := by ring
      _ ≤ _ := hl
  · let y := |ε| * (|t|^(2*k+3)/(r : ℝ)^(2*k+2))
    have hy0 : 0 ≤ y := by dsimp [y]; positivity
    have hxy : x = (N : ℝ)*y := by dsimp [x,y,noncancellationScale]; ring
    have hρ : 0 < ρ := noncancellationSizeWindow_pos k
    have hy : 0 < y := by
      by_contra h
      have hyz : y=0 := le_antisymm (le_of_not_gt h) hy0
      rw [hxy,hyz,mul_zero] at hx
      exact hx hρ.le
    have hysmall : y ≤ ρ/2 := by
      simpa only [y,div_eq_mul_inv,mul_assoc] using
        saturation_step_scale_le k r ε t hr (hε.trans (perturbationWindow_le_one k)) ht
    obtain ⟨M,hM,hMN,hmlo,hmhi⟩ := exists_saturation_block N ρ y hρ hy hysmall
      (by rw [← hxy]; exact (lt_of_not_ge hx).le)
    let K := N-M
    have hK : 0 < K := by dsimp [K]; omega
    have hMK : M+K=N := by dsimp [K]; omega
    have hm (m : ℕ) : noncancellationScale m k r ε t = (m : ℝ)*y := by
      dsimp [noncancellationScale,y]
      ring
    have hb := block_saturation_lower M K hM hK k r ε g t hr hε hg ht
      (by rw [hm]; exact hmlo) (by rw [hm]; exact hmhi)
    rw [hMK] at hb
    calc
      _ ≤ S*1 := mul_le_mul_of_nonneg_left (min_le_left 1 x) hS
      _ = S := mul_one _
      _ ≤ ρ*c/(16*Real.pi) := min_le_right _ _
      _ ≤ _ := hb

/-- The saturated lower bound and a capped budget upper bound apply to
one unchanged unitary execution, with its exact original visit count. -/
theorem originalWord_saturation_two_sided (N k r : ℕ) (ε g t : ℝ)
    (hr : 0 < r) (hε : |ε| ≤ perturbationWindow k)
    (hg : |g| ≤ couplingLeadingWindow k) (ht : |t| ≤ saturationTimeWindow k) :
    let w := recursiveSuzukiWord (input N ε g) k t r
    w.prod ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ ∧
      w.length = r*(2*(3*N-1)*5^k) ∧
      saturationLowerConstant k * min 1 (noncancellationScale N k r ε t) ≤
        ‖w.prod-NormedSpace.exp (t • hamiltonian N ε g)‖ ∧
      ‖w.prod-NormedSpace.exp (t • hamiltonian N ε g)‖ ≤
        min 2 (noncancellationScale N k r ε t*noncancellationLeadingRate k) := by
  obtain ⟨hu,hl,he⟩ := nonquadratic_budget_envelope_execution N k r ε g t hr
    (hε.trans (perturbationWindow_le_one k)) (hg.trans (couplingLeadingWindow_le_one k))
  refine ⟨hu,hl,originalWord_saturation_lower N k r ε g t hr hε hg ht,?_⟩
  apply le_min
  · exact (norm_sub_le _ _).trans ((add_le_add (l2_norm_unitary_le_one hu)
      (l2_norm_unitary_le_one
        (general_trotter_exp_unitary _ t (hamiltonian_antiHermitian N ε g)))).trans_eq (by norm_num))
  · apply he.trans_eq
    dsimp [noncancellationScale,noncancellationLeadingRate]
    rw [show 2*(k+1)=2*k+2 by omega]
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]
    ring

#print axioms originalWord_saturation_lower
#print axioms originalWord_saturation_two_sided

end TrotterNonquadraticResearch
