import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticLocalCenter
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.NonquadraticSegmentedCenter
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Exponential centering of the actual original repeated Suzuki word. The
comparison retains all positions and uses only the linear [H,D] estimate. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticResearch
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators Matrix.Norms.L2Operator

def originalFullCenterConstant (k : ℕ) : ℝ :=
  originalLocalCenterConstant k+leadingCommutatorConstant k

theorem originalFullCenterConstant_pos (k : ℕ) : 0 < originalFullCenterConstant k :=
  add_pos_of_pos_of_nonneg (originalLocalCenterConstant_pos k)
    (leadingCommutatorConstant_nonneg k)

/-- The repeated execution list has exactly the power of the actual
one-segment matrix word, including r=0. No positions are compressed. -/
theorem originalWord_execution_product (N k r : ℕ) (ε g t : ℝ) :
    (recursiveSuzukiWord (input N ε g) k t r).prod =
      suzukiExponentialWord (recursiveSuzukiGenerators (input N ε g) k) (t/r)^r := by
  simp [recursiveSuzukiWord,List.prod_flatten,suzukiExponentialWord]

private theorem repetition_scaled_power (t : ℝ) (r p : ℕ) (hr : 0 < r) :
    (r : ℝ)^2*|t/(r : ℝ)|^(p+2) = |t|^(p+2)/(r : ℝ)^p := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  rw [abs_div,abs_of_pos hrpos,div_pow,pow_add]
  field_simp [ne_of_gt hrpos]
  rw [pow_add]
  ring

/-- All positive repetition counts use the original execution list and the
actual inverse ideal evolution. The centre is an exponential, with a
dimension-linear comparison loss on a k-only total-time window. -/
theorem originalWord_full_exponential_center (N k r : ℕ) (ε g t : ℝ)
    (hr : 0 < r) (hε : |ε| ≤ 1) (hg : |g| ≤ 1)
    (ht : |t| ≤ (prefixConeRate k)⁻¹) :
    ‖NormedSpace.exp ((-t) • hamiltonian N ε g)*
        (recursiveSuzukiWord (input N ε g) k t r).prod -
      NormedSpace.exp ((((r : ℝ)*(t/r)^(2*k+3))) • originalLeading N k ε g)‖ ≤
      (N : ℝ)*|ε| *originalFullCenterConstant k*|t|^(2*k+4)/(r : ℝ)^(2*k+2) := by
  let h : ℝ := t/r
  let d : ℕ := 2*k+3
  let S : ℝ := (N : ℝ)*|ε|
  let L : ℝ := originalLocalCenterConstant k
  let V : ℝ := leadingCommutatorConstant k
  let U := suzukiExponentialWord (recursiveSuzukiGenerators (input N ε g) k) h
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hrone : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hstep : |h| ≤ (prefixConeRate k)⁻¹ := by
    dsimp [h]
    rw [abs_div,abs_of_pos hrpos]
    exact (div_le_self (abs_nonneg t) hrone).trans ht
  have hu : U ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ :=
    pf_word_unitary _ h (recursiveSuzukiGenerators_antiHermitian
      (input N ε g) k (input_antiHermitian N ε g))
  have hlocal := originalWord_product_center N k ε g h hε hg hstep
  have hb := skew_segmented_center_bound
    (hamiltonian N ε g) (originalLeading N k ε g) U h (h^d)
    (S*L*|h|^(d+1)) r (hamiltonian_antiHermitian N ε g)
    (originalLeading_antiHermitian N k ε g) hu
    (by simpa only [U,S,L,d,show 2*k+3+1=2*k+4 by omega] using hlocal)
  have hc := originalLeading_hamiltonian_commutator N k ε g hε hg
  have hS : 0 ≤ S := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg ε)
  have hL : 0 ≤ L := (originalLocalCenterConstant_pos k).le
  have hV : 0 ≤ V := leadingCommutatorConstant_nonneg k
  have hrquad : (r : ℝ) ≤ (r : ℝ)^2 := by nlinarith
  have htri : (r : ℝ)*((r : ℝ)-1)/2 ≤ (r : ℝ)^2 := by nlinarith
  have htri0 : 0 ≤ (r : ℝ)*((r : ℝ)-1)/2 :=
    div_nonneg (mul_nonneg hrpos.le (sub_nonneg.mpr hrone)) (by norm_num)
  have hfirst : (r : ℝ)*(S*L*|h|^(d+1)) ≤ S*L*(r : ℝ)^2*|h|^(d+1) := by
    nlinarith [mul_le_mul_of_nonneg_right hrquad
      (mul_nonneg (mul_nonneg hS hL) (by positivity : 0 ≤ |h|^(d+1)))]
  have hsecond : ((r : ℝ)*((r : ℝ)-1)/2)*|h| *|h^d| *
      ‖hamiltonian N ε g*originalLeading N k ε g-
        originalLeading N k ε g*hamiltonian N ε g‖ ≤
      S*V*(r : ℝ)^2*|h|^(d+1) := by
    calc
      _ ≤ ((r : ℝ)*((r : ℝ)-1)/2)*|h| *|h^d| *(S*V) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      _ = (S*V*|h|^(d+1))*((r : ℝ)*((r : ℝ)-1)/2) := by rw [abs_pow,pow_succ]; ring
      _ ≤ (S*V*|h|^(d+1))*(r : ℝ)^2 :=
        mul_le_mul_of_nonneg_left htri (by positivity)
      _ = _ := by ring
  have hsum := hb.trans (add_le_add hfirst hsecond)
  have htime : (r : ℝ)*h=t := by dsimp [h]; field_simp [ne_of_gt hrpos]
  rw [htime] at hsum
  rw [originalWord_execution_product]
  apply hsum.trans_eq
  calc
    S*L*(r : ℝ)^2*|h|^(d+1)+S*V*(r : ℝ)^2*|h|^(d+1) =
        S*(L+V)*((r : ℝ)^2*|h|^(d+1)) := by ring
    _ = S*(L+V)*(|t|^(2*k+4)/(r : ℝ)^(2*k+2)) := by
      rw [show d+1=(2*k+2)+2 by rfl]
      exact congrArg (fun x : ℝ => S*(L+V)*x) (repetition_scaled_power t r (2*k+2) hr)
    _ = _ := by dsimp [S,L,V,originalFullCenterConstant]; ring

#print axioms originalFullCenterConstant
#print axioms originalFullCenterConstant_pos
#print axioms originalWord_execution_product
#print axioms originalWord_full_exponential_center
end TrotterNonquadraticResearch
