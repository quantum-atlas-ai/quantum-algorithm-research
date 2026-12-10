import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.IntegerFourthRootSelector
import QuantumAlgorithmResearch.TrotterCommutatorTightness.PauliBudgetExact
set_option autoImplicit false
namespace TrotterPauliIntegerResearch
open Matrix Qatlib.Concepts.FinitePrecision.ComputableInput.IntegerFourthRootSelector Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Foundations.OperatorErrors.OperatorError
open TrotterIntegralResearch TrotterPauliResearch TrotterOrderedBlockResearch
open TrotterPauliBudgetExactResearch Qatlib.Concepts.FinitePrecision.ComputableInput.IntegerFourthRootSelector
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- Cleared numerator for (74/5) N (u/v)^5 / (e/f). -/
def numerator (N u f : ℕ) : ℕ := 74*N*u^5*f

def denominator (v e : ℕ) : ℕ := 5*v^5*e

def rationalPlan (N u v e f : ℕ) : Selection :=
  fastSelect (numerator N u f) (denominator v e)

@[simp] theorem rationalPlan_eq_select (N u v e f : ℕ) :
    rationalPlan N u v e f = select (numerator N u f) (denominator v e) :=
  fastSelect_eq_select _ _

theorem denominator_pos (v e : ℕ) (hv : 0 < v) (he : 0 < e) :
    0 < denominator v e := by unfold denominator; positivity

theorem rationalPlan_certificate (N u v e f : ℕ) (hv : 0 < v) (he : 0 < e) :
    numerator N u f ≤ denominator v e * (rationalPlan N u v e f).segments^4 :=
  by simpa only [rationalPlan_eq_select] using!
    select_success (numerator N u f) (denominator v e) (denominator_pos v e hv he)

/-- Natural arithmetic certificate transported to the rational real envelope. -/
theorem integer_certificate_scalar (N u v e f r : ℕ)
    (hv : 0 < v) (he : 0 < e) (hf : 0 < f) (hr : 0 < r)
    (hcert : numerator N u f ≤ denominator v e * r^4) :
    (74/5 : ℝ)*N*((u : ℝ)/v)^5/(r : ℝ)^4 ≤ (e : ℝ)/f := by
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hfR : (0 : ℝ) < f := by exact_mod_cast hf
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hdR : (0 : ℝ) < denominator v e := by
    exact_mod_cast denominator_pos v e hv he
  have hc : (numerator N u f : ℝ) ≤ (denominator v e : ℝ)*(r : ℝ)^4 := by
    exact_mod_cast hcert
  have ratio : (numerator N u f : ℝ)/(denominator v e : ℝ) =
      ((74/5 : ℝ)*N*((u : ℝ)/v)^5)/((e : ℝ)/f) := by
    simp only [numerator, denominator, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    field_simp [ne_of_gt hvR, ne_of_gt heR, ne_of_gt hfR]
  have hc' : (numerator N u f : ℝ)/(denominator v e : ℝ) ≤ (r : ℝ)^4 :=
    (div_le_iff₀ hdR).mpr (by simpa [mul_comm] using! hc)
  rw [ratio] at hc'
  have hm := (div_le_iff₀ (div_pos heR hfR)).mp hc'
  exact (div_le_iff₀ (pow_pos hrR 4)).mpr (by simpa [mul_comm] using! hm)

/-- The supplied rational bound may enclose any real signed strength and time. -/
theorem actual_enclosed_upper (N u v r : ℕ) (a t : ℝ)
    (hr : 0 < r) (henv : |a*t| ≤ (u : ℝ)/v) :
    ‖(recursiveSuzukiWord (interleaved N (a • iX) (a • iZ)) 1 t r).prod -
      NormedSpace.exp (t • (interleaved N (a • iX) (a • iZ)).sum)‖ ≤
        (74/5 : ℝ)*N*((u : ℝ)/v)^5/(r : ℝ)^4 := by
  calc
    _ ≤ pauliOrderedMajorant N a t r := actual_pauli_ordered_upper N a t r hr
    _ ≤ (74/5 : ℝ)*N*|a|^5*|t|^5/(r : ℝ)^4 :=
      pauli_ordered_majorant_upper_exact N a t r
    _ = (74/5 : ℝ)*N*|a*t|^5/(r : ℝ)^4 := by rw [abs_mul, mul_pow]; ring
    _ ≤ _ := by gcongr

/-- Accuracy, exact original-list visits and selector comparisons for one run. -/
theorem actual_rational_selected (N u v e f : ℕ) (a t : ℝ)
    (hv : 0 < v) (he : 0 < e) (hf : 0 < f)
    (henv : |a*t| ≤ (u : ℝ)/v) :
    let out := rationalPlan N u v e f
    0 < out.segments ∧
    ‖(recursiveSuzukiWord (interleaved N (a • iX) (a • iZ)) 1 t out.segments).prod -
      NormedSpace.exp (t • (interleaved N (a • iX) (a • iZ)).sum)‖ ≤ (e : ℝ)/f ∧
    (recursiveSuzukiWord (interleaved N (a • iX) (a • iZ)) 1 t out.segments).length =
      20*N*out.segments ∧ out.comparisons ≤ (numerator N u f).size := by
  try dsimp only
  have hr : 0 < (rationalPlan N u v e f).segments := by
    simpa only [rationalPlan_eq_select] using!
      select_pos (numerator N u f) (denominator v e)
  refine ⟨hr, ?_, interleaved_fourth_order_visits N (a • iX) (a • iZ) t _,
    by simpa only [rationalPlan_eq_select] using!
      select_comparisons (numerator N u f) (denominator v e)⟩
  exact (actual_enclosed_upper N u v _ a t hr henv).trans
    (integer_certificate_scalar N u v e f _ hv he hf hr
      (rationalPlan_certificate N u v e f hv he))

/-- This comparison is with the sufficient rational criterion, not actual error. -/
theorem rationalPlan_lt_twice (N u v e f s : ℕ) (hs : 0 < s)
    (hcert : numerator N u f ≤ denominator v e*s^4) :
    (rationalPlan N u v e f).segments < 2*s := by
  simpa only [rationalPlan_eq_select] using!
    select_lt_twice (numerator N u f) (denominator v e) s hs hcert

theorem rationalPlan_zero_signal (N u v e f : ℕ) (hz : N = 0 ∨ u = 0) :
    rationalPlan N u v e f = ⟨1, 0⟩ := by
  rcases hz with h | h <;> simp [rationalPlan, numerator, h, fastSelect_eq_select, select_zero]

theorem numerator_size (N u f : ℕ) :
    (numerator N u f).size ≤ 7+N.size+5*u.size+f.size := by
  have h1 := size_mul_le 74 N
  have h2 := size_mul_le (74*N) (u^5)
  have h3 := size_mul_le (74*N*u^5) f
  have hp := size_fifth_le u
  have h74 : Nat.size 74 = 7 := by decide
  simp only [h74] at h1
  unfold numerator
  omega

theorem denominator_size (v e : ℕ) :
    (denominator v e).size ≤ 3+5*v.size+e.size := by
  have h1 := size_mul_le 5 (v^5)
  have h2 := size_mul_le (5*v^5) e
  have hp := size_fifth_le v
  have h5 : Nat.size 5 = 3 := by decide
  simp only [h5] at h1
  unfold denominator
  omega

theorem rationalPlan_bit_resources (N u v e f : ℕ) :
    (rationalPlan N u v e f).comparisons ≤ 7+N.size+5*u.size+f.size ∧
    (rationalPlan N u v e f).segments.size ≤ 8+N.size+5*u.size+f.size ∧
    ∀ r ≤ 2^(numerator N u f).size,
      (denominator v e*r^4).size ≤
        31+4*N.size+20*u.size+5*v.size+e.size+4*f.size := by
  simp only [rationalPlan_eq_select]
  have hn := numerator_size N u f
  have hd := denominator_size v e
  have hc := select_comparisons (numerator N u f) (denominator v e)
  have ho := select_output_size (numerator N u f) (denominator v e)
  refine ⟨hc.trans hn, ?_, ?_⟩
  · change (select (numerator N u f) (denominator v e)).segments.size ≤ _
    omega
  · intro r hr
    have hm := comparison_operand_size (denominator v e) (numerator N u f).size r hr
    omega

#print axioms numerator_size
#print axioms denominator_size
#print axioms rationalPlan_bit_resources

#print axioms rationalPlan_certificate
#print axioms integer_certificate_scalar
#print axioms actual_enclosed_upper
#print axioms actual_rational_selected
#print axioms rationalPlan_lt_twice
#print axioms rationalPlan_zero_signal
end TrotterPauliIntegerResearch
