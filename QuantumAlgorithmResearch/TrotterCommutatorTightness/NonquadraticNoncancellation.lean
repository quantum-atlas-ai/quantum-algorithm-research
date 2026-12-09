import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticFullCenter
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.NonquadraticCenterLower
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticCoupledLeading
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! A lower bound for the actual original repeated word in an explicit
unsaturated window. All time and size constants depend only on the order. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticResearch
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization TrotterNearOppositeResearch
open scoped Classical BigOperators Matrix.Norms.L2Operator

def noncancellationLeadingRate (k : ℕ) : ℝ :=
  nonquadraticBudgetConstant k / (2*k+3)

theorem noncancellationLeadingRate_nonneg (k : ℕ) :
    0 ≤ noncancellationLeadingRate k :=
  div_nonneg (nonquadraticBudgetConstant_nonneg k) (by positivity)

def noncancellationTimeWindow (k : ℕ) : ℝ :=
  min (prefixConeRate k)⁻¹
    (leadingConstant k / (16*(originalFullCenterConstant k+1)))

def noncancellationSizeWindow (k : ℕ) : ℝ :=
  min (1/(noncancellationLeadingRate k+1))
    (leadingConstant k / (24*(noncancellationLeadingRate k+1)^2))

theorem noncancellationTimeWindow_pos (k : ℕ) :
    0 < noncancellationTimeWindow k := by
  unfold noncancellationTimeWindow
  apply lt_min (inv_pos.mpr (prefixConeRate_pos k))
  exact div_pos (leadingConstant_pos k) (by linarith [originalFullCenterConstant_pos k])

theorem noncancellationSizeWindow_pos (k : ℕ) :
    0 < noncancellationSizeWindow k := by
  have hL : 0 < noncancellationLeadingRate k+1 := by
    linarith [noncancellationLeadingRate_nonneg k]
  unfold noncancellationSizeWindow
  exact lt_min (div_pos (by norm_num) hL)
    (div_pos (leadingConstant_pos k) (by positivity))

def noncancellationScale (N k r : ℕ) (ε t : ℝ) : ℝ :=
  (N : ℝ) * |ε| * (|t|^(2*k+3)/(r : ℝ)^(2*k+2))

private theorem repetition_leading_abs (k r : ℕ) (t : ℝ) (hr : 0 < r) :
    |(r : ℝ)*(t/r)^(2*k+3)| = |t|^(2*k+3)/(r : ℝ)^(2*k+2) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  rw [abs_mul, abs_of_pos hrpos, abs_pow, abs_div, abs_of_pos hrpos, div_pow,
    show 2*k+3=(2*k+2)+1 by omega, pow_succ]
  field_simp [ne_of_gt hrpos]
  rw [pow_succ]
  ring

private theorem relative_error_le_actual (N k r : ℕ) (ε g t : ℝ) :
    ‖NormedSpace.exp ((-t) • hamiltonian N ε g)*
      (recursiveSuzukiWord (input N ε g) k t r).prod-1‖ ≤
    ‖(recursiveSuzukiWord (input N ε g) k t r).prod-
      NormedSpace.exp (t • hamiltonian N ε g)‖ := by
  let H := hamiltonian N ε g
  let W := (recursiveSuzukiWord (input N ε g) k t r).prod
  letI : NormedAlgebra ℚ (RegisterMatrix N) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hi : NormedSpace.exp ((-t) • H)*NormedSpace.exp (t • H)=1 := by
    rw [neg_smul, ← NormedSpace.exp_add_of_commute ((Commute.refl (t • H)).neg_left),
      neg_add_cancel, NormedSpace.exp_zero]
  have he : NormedSpace.exp ((-t) • H)*W-1 =
      NormedSpace.exp ((-t) • H)*(W-NormedSpace.exp (t • H)) := by
    rw [mul_sub,hi]
  have hU : ‖NormedSpace.exp ((-t) • H)‖ ≤ 1 :=
    l2_norm_unitary_le_one
      (general_trotter_exp_unitary H (-t) (hamiltonian_antiHermitian N ε g))
  change ‖NormedSpace.exp ((-t) • H)*W-1‖ ≤ ‖W-NormedSpace.exp (t • H)‖
  rw [he]
  calc
    _ ≤ ‖NormedSpace.exp ((-t) • H)‖*‖W-NormedSpace.exp (t • H)‖ := norm_mul_le _ _
    _ ≤ 1*‖W-NormedSpace.exp (t • H)‖ :=
      mul_le_mul_of_nonneg_right hU (norm_nonneg _)
    _ = _ := one_mul _

/-- The smallness condition is on N times the perturbation times the true
repeated leading scale. It is explicit and does not assert saturation. -/
theorem originalWord_noncancellation_lower (N k r : ℕ) (ε g t : ℝ)
    (hr : 0 < r) (hε : |ε| ≤ perturbationWindow k)
    (hg : |g| ≤ couplingLeadingWindow k)
    (ht : |t| ≤ noncancellationTimeWindow k)
    (hx : noncancellationScale N k r ε t ≤ noncancellationSizeWindow k) :
    noncancellationScale N k r ε t*leadingConstant k/8 ≤
      ‖(recursiveSuzukiWord (input N ε g) k t r).prod-
        NormedSpace.exp (t • hamiltonian N ε g)‖ := by
  let x := noncancellationScale N k r ε t
  let L := noncancellationLeadingRate k
  let T := originalFullCenterConstant k
  let c := leadingConstant k
  let β := |t|^(2*k+3)/(r : ℝ)^(2*k+2)
  let a := (r : ℝ)*(t/r)^(2*k+3)
  let D := originalLeading N k ε g
  let E := NormedSpace.exp ((-t) • hamiltonian N ε g)*
    (recursiveSuzukiWord (input N ε g) k t r).prod
  have hx0 : 0 ≤ x := by dsimp [x,noncancellationScale]; positivity
  have hL0 : 0 ≤ L := noncancellationLeadingRate_nonneg k
  have hT0 : 0 ≤ T := (originalFullCenterConstant_pos k).le
  have hc0 : 0 < c := leadingConstant_pos k
  have hβ0 : 0 ≤ β := by dsimp [β]; positivity
  have ha : |a|=β := repetition_leading_abs k r t hr
  have hx1 : x*(L+1) ≤ 1 :=
    (le_div_iff₀ (by linarith : (0 : ℝ)<L+1)).mp (hx.trans (min_le_left _ _))
  have hx2 : x*(24*(L+1)^2) ≤ c :=
    (le_div_iff₀ (by positivity : (0 : ℝ)<24*(L+1)^2)).mp
      (hx.trans (min_le_right _ _))
  have hxL : x*L ≤ 1 := by nlinarith
  have hquad : (3/2 : ℝ)*(x*L)^2 ≤ x*c/16 := by
    have hsq : L^2 ≤ (L+1)^2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hsq (sq_nonneg x)
    have hq := mul_le_mul_of_nonneg_left hx2 hx0
    nlinarith
  have ht1 : |t| ≤ (prefixConeRate k)⁻¹ := ht.trans (min_le_left _ _)
  have ht2 : |t| * (16*(T+1)) ≤ c :=
    (le_div_iff₀ (by linarith : (0 : ℝ)<16*(T+1))).mp
      (ht.trans (min_le_right _ _))
  have htime : T*|t| ≤ c/16 := by nlinarith [abs_nonneg t]
  have hε1 := hε.trans (perturbationWindow_le_one k)
  have hg1 := hg.trans (couplingLeadingWindow_le_one k)
  have hu : β*‖D‖ ≤ x*L := by
    have h := mul_le_mul_of_nonneg_left (originalLeading_upper N k ε g hε1 hg1) hβ0
    exact h.trans_eq (by dsimp [x,β,L,D,noncancellationScale,noncancellationLeadingRate]; ring)
  have hl : x*c/4 ≤ β*‖D‖ := by
    have h := mul_le_mul_of_nonneg_left (coupled_leading_lower N k ε g hε hg) hβ0
    calc
      _ = β*((N : ℝ)*|ε| * leadingConstant k/4) := by
        dsimp [x,β,c,noncancellationScale]; ring
      _ ≤ _ := h
  have hnorm : |a| * ‖D‖ ≤ 1 := by rw [ha]; exact hu.trans hxL
  have hsquare : (β*‖D‖)^2 ≤ (x*L)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ x*L+β*‖D‖ by positivity)]
  have hcenter := center_exp_lower D a hnorm
  rw [ha] at hcenter
  have hcenterLower : x*c/4-x*c/16 ≤ ‖NormedSpace.exp (a • D)-1‖ := by
    nlinarith
  have hfull := originalWord_full_exponential_center N k r ε g t hr hε1 hg1 ht1
  have hfull' : ‖E-NormedSpace.exp (a • D)‖ ≤ x*T*|t| :=
    hfull.trans_eq (by dsimp [x,T,noncancellationScale]; rw [show 2*k+4=(2*k+3)+1 by omega,pow_succ]; ring)
  have hsmall : ‖E-NormedSpace.exp (a • D)‖ ≤ x*c/16 := by
    apply hfull'.trans
    have h := mul_le_mul_of_nonneg_left htime hx0
    nlinarith
  have htriangle : ‖NormedSpace.exp (a • D)-1‖ ≤
      ‖E-NormedSpace.exp (a • D)‖+‖E-1‖ := by
    have h := norm_sub_le (NormedSpace.exp (a • D)-E) (1-E)
    have hid : (NormedSpace.exp (a • D)-E)-(1-E)=NormedSpace.exp (a • D)-1 := by abel
    rw [hid,norm_sub_rev (NormedSpace.exp (a • D)) E,norm_sub_rev (1 : RegisterMatrix N) E] at h
    exact h
  have hrelative := relative_error_le_actual N k r ε g t
  change x*c/8 ≤ _
  change ‖E-1‖ ≤ _ at hrelative
  linarith

/-- The lower bound and the prior budget upper bound concern the same actual
word, with its exact original length and unitary execution. -/
theorem originalWord_noncancellation_two_sided (N k r : ℕ) (ε g t : ℝ)
    (hr : 0 < r) (hε : |ε| ≤ perturbationWindow k)
    (hg : |g| ≤ couplingLeadingWindow k)
    (ht : |t| ≤ noncancellationTimeWindow k)
    (hx : noncancellationScale N k r ε t ≤ noncancellationSizeWindow k) :
    let w := recursiveSuzukiWord (input N ε g) k t r
    w.prod ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ ∧
      w.length = r*(2*(3*N-1)*5^k) ∧
      noncancellationScale N k r ε t*leadingConstant k/8 ≤
        ‖w.prod-NormedSpace.exp (t • hamiltonian N ε g)‖ ∧
      ‖w.prod-NormedSpace.exp (t • hamiltonian N ε g)‖ ≤
        noncancellationScale N k r ε t*noncancellationLeadingRate k := by
  obtain ⟨hu,hl,he⟩ := nonquadratic_budget_envelope_execution N k r ε g t hr
    (hε.trans (perturbationWindow_le_one k)) (hg.trans (couplingLeadingWindow_le_one k))
  refine ⟨hu,hl,originalWord_noncancellation_lower N k r ε g t hr hε hg ht hx,?_⟩
  apply he.trans_eq
  dsimp [noncancellationScale,noncancellationLeadingRate]
  rw [show 2*(k+1)=2*k+2 by omega]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

#print axioms noncancellationLeadingRate
#print axioms noncancellationLeadingRate_nonneg
#print axioms noncancellationTimeWindow
#print axioms noncancellationSizeWindow
#print axioms noncancellationTimeWindow_pos
#print axioms noncancellationSizeWindow_pos
#print axioms noncancellationScale
#print axioms originalWord_noncancellation_lower
#print axioms originalWord_noncancellation_two_sided
end TrotterNonquadraticResearch
